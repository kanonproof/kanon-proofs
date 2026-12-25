import Mathlib.Tactic

/-!
# Trading accounts paid into straight from a wallet (#70)

A trading account (Aster, Lighter, edgeX) trades in its own books, which no chain shows; the chain shows what is paid in and what is paid back
(`kanon-app/src/lib/chains/accounts.ts`, `tradingAccounts`). KANON counts the difference as still there. More paid back than it counts there arrives as
money the person is asked about. The person can say what the account was left with on a day: the difference from what was counted is the trading's
result that day. Amounts here are dollars, one dollar coin worth another inside the account, as the code takes them; other coins there aren't
modelled. Steps come in the order the code puts them: by time, a day's balance after everything paid on that day of the person's. Which payments are the account's,
what a dollar was worth in another currency, and what the law makes of a result aren't proved here.

* **Nothing made up, nothing lost (`even`):** what is counted there is always what was paid in, plus what was asked about, plus the results the person's own
  figures gave, less what was paid back.
* **Never below nothing (`sound`):** the count is never below 0, and neither is what is asked about.
* **No gain by itself (`quiet`):** as long as the person says nothing of a balance, no result is counted, whatever was paid in and back; and
  money is asked about only when more came back than was counted there (`asked`).
* **What the person says holds (`said`):** right after it, the count is exactly the balance they gave, and the result added is exactly the difference.
* **A round trip (`round`):** once the person says the account is empty, the results and what was asked about come to what was paid back less what was paid in,
  whatever the days in between. That is the account's whole profit or loss only if every dollar went in from the wallets read: money put in another way isn't in `paidIn`, and
  counts here as asked about or as a result.
-/

namespace Kanon.Accounts

inductive Step
  /-- `a` dollars paid into the account. -/ | pay (a : ℚ)
  /-- `a` dollars paid back by it. -/ | back (a : ℚ)
  /-- The person says it was left with `b` dollars. -/ | left (b : ℚ)

structure St where
  held : ℚ := 0
  paidIn : ℚ := 0
  paidOut : ℚ := 0
  asked : ℚ := 0
  result : ℚ := 0

/-- `tradingAccounts`, one payment or one balance the person gave. -/
def step (s : St) : Step → St
  | .pay a => { s with held := s.held + a, paidIn := s.paidIn + a }
  | .back a => { s with
      held := s.held + max (a - s.held) 0 - a, asked := s.asked + max (a - s.held) 0, paidOut := s.paidOut + a }
  | .left b => { s with held := b, result := s.result + (b - s.held) }

def run (l : List Step) (s : St := {}) : St := l.foldl step s

/-- Payments and balances are never negative numbers. -/
def Fair : Step → Prop
  | .pay a => 0 ≤ a
  | .back a => 0 ≤ a
  | .left b => 0 ≤ b

private def Even (s : St) : Prop := s.held = s.paidIn + s.asked + s.result - s.paidOut

private theorem step_even (s : St) (x : Step) (h : Even s) : Even (step s x) := by
  unfold Even at *
  cases x <;> simp only [step] <;> linarith

private theorem run_even (l : List Step) (s : St) (h : Even s) : Even (run l s) := by
  induction l generalizing s with
  | nil => exact h
  | cons x t ih => exact ih _ (step_even s x h)

theorem even (l : List Step) :
    (run l).held = (run l).paidIn + (run l).asked + (run l).result - (run l).paidOut :=
  run_even l {} (by unfold Even; norm_num)

private theorem step_sound (s : St) (x : Step) (hx : Fair x) (h : 0 ≤ s.held ∧ 0 ≤ s.asked) :
    0 ≤ (step s x).held ∧ 0 ≤ (step s x).asked := by
  obtain ⟨h1, h2⟩ := h
  cases x with
  | pay a => exact ⟨add_nonneg h1 hx, h2⟩
  | back a =>
    refine ⟨?_, add_nonneg h2 (le_max_right _ _)⟩
    have := le_max_left (a - s.held) 0
    simp only [step]; linarith
  | left b => exact ⟨hx, h2⟩

private theorem run_sound (l : List Step) (s : St) (hl : ∀ x ∈ l, Fair x) (h : 0 ≤ s.held ∧ 0 ≤ s.asked) :
    0 ≤ (run l s).held ∧ 0 ≤ (run l s).asked := by
  induction l generalizing s with
  | nil => exact h
  | cons x t ih =>
    exact ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (step_sound s x (hl x (List.mem_cons_self ..)) h)

theorem sound (l : List Step) (hl : ∀ x ∈ l, Fair x) : 0 ≤ (run l).held ∧ 0 ≤ (run l).asked :=
  run_sound l {} hl ⟨le_refl _, le_refl _⟩

private theorem run_quiet (l : List Step) (s : St) (hl : ∀ b, Step.left b ∉ l) : (run l s).result = s.result := by
  induction l generalizing s with
  | nil => rfl
  | cons x t ih =>
    have ht : ∀ b, Step.left b ∉ t := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have := ih (step s x) ht
    cases x with
    | pay a => exact this
    | back a => exact this
    | left b => exact absurd (List.mem_cons_self ..) (hl b)

theorem quiet (l : List Step) (hl : ∀ b, Step.left b ∉ l) : (run l).result = 0 := run_quiet l {} hl

theorem asked (s : St) (a : ℚ) : (step s (.back a)).asked = s.asked + max (a - s.held) 0 ∧ (a ≤ s.held → (step s (.back a)).asked = s.asked) := by
  refine ⟨rfl, fun h => ?_⟩
  simp only [step, max_eq_right (sub_nonpos.mpr h), add_zero]

theorem said (l : List Step) (b : ℚ) :
    (run (l ++ [.left b])).held = b ∧ (run (l ++ [.left b])).result = (run l).result + (b - (run l).held) := by
  simp [run, List.foldl_append, step]

theorem round (l : List Step) : (run (l ++ [.left 0])).result + (run (l ++ [.left 0])).asked = (run (l ++ [.left 0])).paidOut - (run (l ++ [.left 0])).paidIn := by
  have h := even (l ++ [.left 0]); have h0 := (said l 0).1
  linarith

end Kanon.Accounts
