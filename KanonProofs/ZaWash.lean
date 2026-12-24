import Mathlib.Tactic

/-!
# South Africa: coins sold at a loss and bought again within 45 days (#66)

Eighth Schedule to the Income Tax Act, paragraph 42: a loss on a financial instrument (a crypto asset is one, section 1) doesn't count when
the same kind is bought within 45 days before or after the sale. The coins count as sold for what they cost, and the loss goes onto the cost of
the ones bought. SARS's Comprehensive Guide to Capital Gains Tax, 9.6, takes it share by share (its example 2: 300 of 500 bought back, so
three fifths of the loss is put off), its draft guide to crypto assets (1 July 2026), 3.2.7, says it of crypto.

The model is `kanon-app/src/lib/engine/za.ts`, `baseCost` with `wash`: one coin, sold oldest first. Here every coin is one unit (the app
splits a lot where only part of it takes a loss, each part keeping its share of the cost, so any amounts are as many equal units). Days
are numbers. The law itself, and that a day's sales are taken together, are read in `kanon-app/data/official/za-45-days.md`, not proved.

* **Counted once (`always`, `in_the_end`):** what the sales count for and what is still in the coins held always add up to what was got less
  what was paid; once every coin is sold, exactly got less paid. A loss is put off, never lost and never counted twice.
* **A gain is never touched (`gain_counts`), and only losses are put off (`put_off_only_losses`).**
* **Only within 45 days (`near_before`, `near_after`), and each coin bought takes one loss (`takes_one`, `bought_after_takes_one`).**
* **How much (`how_much`):** at the end of a day, the first losses are put off, as many as there are coins bought in the last 45 days and still held.
* **SARS's own examples (`mark`, `mark_later`, `partly`, `craig`).**
-/

namespace Kanon.ZaWash

/-- A coin held: what it cost, the day it was bought, and whether it may still take the place of one sold at a loss. -/
structure Coin where
  cost : ℚ
  day : ℕ
  fresh : Bool
deriving DecidableEq

/-- A coin sold at a loss that nothing has taken the place of: the day, and what was lost on it (more than 0). -/
structure Lost where
  day : ℕ
  loss : ℚ
deriving DecidableEq

/-- Oldest first. `today`: the losses of the day not over yet; `waiting`: those of the days before; `counted`: what all sales count for so far. -/
structure State where
  book : List Coin
  today : List Lost
  waiting : List Lost
  counted : ℚ
  paid : ℚ
  got : ℚ

def start : State := ⟨[], [], [], 0, 0, 0⟩

/-- Within 45 days of each other. -/
def near (a b : ℕ) : Bool := decide (a ≤ b + 45) && decide (b ≤ a + 45)

/-- Puts a loss onto the first coin that can take it: bought at most 45 days before, and none on it yet. -/
def onto (l : Lost) : List Coin → Option (List Coin)
  | [] => none
  | c :: cs => if c.fresh && near c.day l.day then some (⟨c.cost + l.loss, c.day, false⟩ :: cs) else (onto l cs).map (c :: ·)

/-- The first loss still waiting that a coin bought on `day` takes the place of, and the others. -/
def takes (day : ℕ) : List Lost → Option (Lost × List Lost)
  | [] => none
  | l :: ls => if near day l.day then some (l, ls) else (takes day ls).map fun (x, rest) => (x, l :: rest)

inductive Step
  | buy (cost : ℚ) (day : ℕ)
  | sell (price : ℚ) (day : ℕ)
  | endOfDay

/-- One loss at the end of its day: onto a coin held, or left waiting. -/
def settle (s : State) (l : Lost) : State :=
  match onto l s.book with
  | some b => { s with book := b, counted := s.counted + l.loss }
  | none => { s with waiting := s.waiting ++ [l] }

def step (s : State) : Step → State
  | .buy c d =>
    match takes d s.waiting with
    | some (l, rest) => { s with book := s.book ++ [⟨c + l.loss, d, false⟩], waiting := rest, counted := s.counted + l.loss, paid := s.paid + c }
    | none => { s with book := s.book ++ [⟨c, d, true⟩], paid := s.paid + c }
  | .sell p d =>
    match s.book with
    -- Never seen bought: it cost nothing, so there is no loss.
    | [] => { s with counted := s.counted + p, got := s.got + p }
    | c :: cs => { s with book := cs, counted := s.counted + (p - c.cost), got := s.got + p, today := if p < c.cost then s.today ++ [⟨d, c.cost - p⟩] else s.today }
  | .endOfDay => s.today.foldl settle { s with today := [] }

def run (s : State) (xs : List Step) : State := xs.foldl step s
def held (b : List Coin) : ℚ := (b.map Coin.cost).sum

theorem onto_cost (l : Lost) (b b' : List Coin) (h : onto l b = some b') : held b' = held b + l.loss := by
  induction b generalizing b' with
  | nil => simp [onto] at h
  | cons c cs ih =>
    unfold onto at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp [held]; ring
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      have := ih x hx
      simp only [held, List.map_cons, List.sum_cons] at this ⊢
      rw [this]; ring

/-- What always holds: what counts so far, and what the coins held cost, are what was got less what was paid. -/
def Even (s : State) : Prop := s.counted + s.paid = s.got + held s.book

theorem settle_even (s : State) (l : Lost) (h : Even s) : Even (settle s l) := by
  unfold settle
  split
  · rename_i b hb
    have := onto_cost l _ _ hb
    unfold Even at h ⊢
    simp only [this]; linarith
  · exact h

theorem settle_all (ls : List Lost) (s : State) (h : Even s) : Even (ls.foldl settle s) := by
  induction ls generalizing s with
  | nil => exact h
  | cons l ls ih => exact ih _ (settle_even s l h)

theorem step_even (s : State) (x : Step) (h : Even s) : Even (step s x) := by
  cases x with
  | buy c d =>
    simp only [step]
    split
    · unfold Even at h ⊢
      simp only [held, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at h ⊢
      linarith
    · unfold Even at h ⊢
      simp only [held, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at h ⊢
      linarith
  | sell p d =>
    simp only [step]
    split
    · rename_i hb
      unfold Even at h ⊢
      simp only [hb, held, List.map_nil, List.sum_nil] at h ⊢
      linarith
    · rename_i c cs hb
      unfold Even at h ⊢
      simp only [hb, held, List.map_cons, List.sum_cons] at h ⊢
      linarith
  | endOfDay => exact settle_all _ _ h

/-- **#66, counted once:** after any purchases and sales, in any order, what the sales count for and what the coins still held cost add up
to what was got less what was paid: a loss put off is in the coins that took its place, no more and no less. -/
theorem always (xs : List Step) : (run start xs).counted + (run start xs).paid = (run start xs).got + held (run start xs).book := by
  have : ∀ (ys : List Step) (s : State), Even s → Even (run s ys) := by
    intro ys
    induction ys with
    | nil => intro s h; exact h
    | cons y ys ih => intro s h; exact ih _ (step_even s y h)
  exact this xs start (by simp [Even, start, held])

/-- **#66** Once every coin is sold, all sales together count for exactly what was got less what was paid. -/
theorem in_the_end (xs : List Step) (h : (run start xs).book = []) : (run start xs).counted = (run start xs).got - (run start xs).paid := by
  have := always xs
  rw [h] at this
  simp only [held, List.map_nil, List.sum_nil] at this
  linarith

/-- Every loss on the lists is more than 0. -/
def Losses (s : State) : Prop := (∀ l ∈ s.today, 0 < l.loss) ∧ ∀ l ∈ s.waiting, 0 < l.loss

theorem takes_mem (d : ℕ) (ls : List Lost) (l : Lost) (rest : List Lost) (h : takes d ls = some (l, rest)) :
    l ∈ ls ∧ near d l.day = true ∧ ∀ x ∈ rest, x ∈ ls := by
  induction ls generalizing rest with
  | nil => simp [takes] at h
  | cons a as ih =>
    unfold takes at h
    split at h
    · rename_i hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp, hn, fun x hx => by simp [hx]⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨y, r⟩, hy, rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := ih r hy
      refine ⟨by simp [h1], h2, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · simp [h3 x hx]

theorem settle_losses (s : State) (l : Lost) (hl : 0 < l.loss) (h : Losses s) : Losses (settle s l) := by
  unfold settle
  split
  · exact h
  · refine ⟨h.1, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact h.2 x hx
    · simp at hx; subst hx; exact hl

theorem settle_all_losses (ls : List Lost) (s : State) (hl : ∀ l ∈ ls, 0 < l.loss) (h : Losses s) : Losses (ls.foldl settle s) := by
  induction ls generalizing s with
  | nil => exact h
  | cons l ls ih => exact ih _ (fun x hx => hl x (by simp [hx])) (settle_losses s l (hl l (by simp)) h)

/-- **#66** Only a loss is ever put off: every coin on the two lists was sold for less than it cost, in any history. -/
theorem put_off_only_losses (xs : List Step) : Losses (run start xs) := by
  have : ∀ (ys : List Step) (s : State), Losses s → Losses (run s ys) := by
    intro ys
    induction ys with
    | nil => intro s h; exact h
    | cons y ys ih =>
      intro s h
      refine ih _ ?_
      cases y with
      | buy c d =>
        simp only [step]
        split
        · rename_i l rest hl
          exact ⟨h.1, fun x hx => h.2 x ((takes_mem d _ l rest hl).2.2 x hx)⟩
        · exact h
      | sell p d =>
        simp only [step]
        split
        · exact h
        · refine ⟨fun x hx => ?_, h.2⟩
          split at hx
          · rename_i hp
            rcases List.mem_append.mp hx with hx | hx
            · exact h.1 x hx
            · simp at hx; subst hx; simpa using hp
          · exact h.1 x hx
      | endOfDay => exact settle_all_losses _ _ h.1 ⟨by simp, h.2⟩
  exact this xs start ⟨by simp [start], by simp [start]⟩

/-- **#66** A loss goes only onto a coin bought at most 45 days from the sale that had none yet, which then takes no other; the other coins stay as they are. -/
theorem near_before (l : Lost) (b b' : List Coin) (h : onto l b = some b') :
    ∃ front c back, b = front ++ c :: back ∧ c.fresh = true ∧ near c.day l.day = true ∧ b' = front ++ ⟨c.cost + l.loss, c.day, false⟩ :: back := by
  induction b generalizing b' with
  | nil => simp [onto] at h
  | cons c cs ih =>
    unfold onto at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [Option.some.injEq] at h
      exact ⟨[], c, cs, rfl, hc.1, hc.2, h.symm⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨front, k, back, h1, h2, h3, h4⟩ := ih x hx
      exact ⟨c :: front, k, back, by simp [h1], h2, h3, by simp [h4]⟩

/-- **#66** A coin bought after takes on only a loss of the 45 days before it (or, the days being the same, of that day). -/
theorem near_after (d : ℕ) (ls : List Lost) (l : Lost) (rest : List Lost) (h : takes d ls = some (l, rest)) : l ∈ ls ∧ near d l.day = true :=
  ⟨(takes_mem d ls l rest h).1, (takes_mem d ls l rest h).2.1⟩

/-- **#66** A coin sold for what it cost or more counts as it is, at once: nothing of it is put off or waits. -/
theorem gain_counts (s : State) (c : Coin) (cs : List Coin) (p : ℚ) (d : ℕ) (hb : s.book = c :: cs) (hp : c.cost ≤ p) :
    (step s (.sell p d)).counted = s.counted + (p - c.cost) ∧ (step s (.sell p d)).today = s.today ∧ (step s (.sell p d)).waiting = s.waiting := by
  simp [step, hb, not_lt.mpr hp]

/-- **#66** A coin bought after a sale at a loss, within the 45 days, takes that one loss onto its cost and can take no other. -/
theorem bought_after_takes_one (s : State) (l : Lost) (rest : List Lost) (c : ℚ) (d : ℕ) (h : takes d s.waiting = some (l, rest)) :
    (step s (.buy c d)).book = s.book ++ [⟨c + l.loss, d, false⟩] ∧ (step s (.buy c d)).waiting = rest := by
  simp [step, h]

/-- **#66** A coin that took a loss never takes another. -/
theorem takes_one (l : Lost) (b : List Coin) (h : ∀ c ∈ b, c.fresh = false) : onto l b = none := by
  induction b with
  | nil => rfl
  | cons c cs ih => unfold onto; rw [if_neg (by simp [h c (by simp)]), ih (fun x hx => h x (by simp [hx]))]; rfl

/-- With no coin bought within the 45 days, before or after, the loss counts. -/
theorem none_near (l : Lost) (b : List Coin) (h : ∀ c ∈ b, near c.day l.day = false) : onto l b = none := by
  induction b with
  | nil => rfl
  | cons c cs ih => unfold onto; rw [if_neg (by simp [h c (by simp)]), ih (fun x hx => h x (by simp [hx]))]; rfl

/-- How many coins held can still take a loss of `day`. -/
def able (day : ℕ) (b : List Coin) : ℕ := (b.filter fun c => c.fresh && near c.day day).length

theorem onto_able (l : Lost) (b : List Coin) : (onto l b = none ↔ able l.day b = 0) ∧ ∀ b', onto l b = some b' → able l.day b' + 1 = able l.day b := by
  induction b with
  | nil => simp [onto, able]
  | cons c cs ih =>
    unfold onto
    by_cases hc : (c.fresh && near c.day l.day) = true
    · simp only [hc, if_true]
      refine ⟨by simp [able, hc], fun b' hb => ?_⟩
      simp only [Option.some.injEq] at hb; subst hb
      simp [able, hc]
    · simp only [hc]
      refine ⟨?_, fun b' hb => ?_⟩
      · have := ih.1
        simp only [able, List.filter_cons, hc] at this ⊢
        simpa using this
      · simp only [Bool.false_eq_true, if_false, Option.map_eq_some_iff] at hb
        obtain ⟨x, hx, rfl⟩ := hb
        have := ih.2 x hx
        simp only [able, List.filter_cons, hc] at this ⊢
        simpa using this

/-- **#66, how much:** at the end of a day, of that day's losses in the order the coins went, the first are put off, as many as there are
coins held that were bought in the 45 days and took none yet; the rest count. (What the planner works out before a sale: `zaPutOff`.) -/
theorem how_much (day : ℕ) (ls : List Lost) (hd : ∀ l ∈ ls, l.day = day) (s : State) :
    (ls.foldl settle s).counted = s.counted + ((ls.take (able day s.book)).map Lost.loss).sum := by
  induction ls generalizing s with
  | nil => simp
  | cons l ls ih =>
    have hl : l.day = day := hd l (by simp)
    have rest : ∀ x ∈ ls, x.day = day := fun x hx => hd x (by simp [hx])
    simp only [List.foldl_cons]
    rw [ih rest]
    obtain ⟨h0, h1⟩ := onto_able l s.book
    rw [hl] at h0 h1
    unfold settle
    split
    · rename_i b hb
      have := h1 b hb
      simp only
      rw [← this, List.take_succ_cons, List.map_cons, List.sum_cons]; ring
    · rename_i hb
      have := h0.mp hb
      simp only
      rw [this]; simp

/-! ## SARS's own examples (Comprehensive Guide, 9.6), a hundred shares as one unit -/

/-- `n` times the same step. -/
def many (n : ℕ) (x : Step) : List Step := List.replicate n x
def after (xs : List Step) : ℚ × ℚ := ((run start xs).counted, held (run start xs).book)

/-- **#66, example 1:** 500 shares for R10,000, sold for R3,000, 500 bought for R3,200 forty-one days later: no loss, and the new ones cost R10,200. The
same when they were bought twenty-seven days before instead. -/
theorem mark : after (many 5 (.buy 2000 0) ++ many 5 (.sell 600 1000) ++ [.endOfDay] ++ many 5 (.buy 640 1041)) = (0, 10200) ∧
    after (many 5 (.buy 2000 0) ++ many 5 (.buy 640 973) ++ many 5 (.sell 600 1000) ++ [.endOfDay]) = (0, 10200) := by
  decide +kernel

/-- **#66, example 1, bought back on the 46th day:** the loss of R7,000 counts; on the 45th it doesn't. -/
theorem mark_later : after (many 5 (.buy 2000 0) ++ many 5 (.sell 600 1000) ++ [.endOfDay] ++ many 5 (.buy 640 1046)) = (-7000, 3200) ∧
    after (many 5 (.buy 2000 0) ++ many 5 (.sell 600 1000) ++ [.endOfDay] ++ many 5 (.buy 640 1045)) = (0, 10200) := by
  decide +kernel

/-- **#66, example 2:** only 300 of the 500 bought back, for R1,920: R2,800 of the loss counts, and the new ones cost R6,120. -/
theorem partly : after (many 5 (.buy 2000 0) ++ many 5 (.sell 600 1000) ++ [.endOfDay] ++ many 3 (.buy 640 1041)) = (-2800, 6120) := by
  decide +kernel

/-- **#66, example 3, first in first out:** three parcels of 500 for R5,000, R4,500 and R3,250, the last bought 40 days before 500 are sold for R3,000: the
first goes, its loss of R2,000 onto the last, which then costs R5,250 (and the second still R4,500). -/
theorem craig : after (many 5 (.buy 1000 0) ++ many 5 (.buy 900 1000) ++ many 5 (.buy 650 1960) ++ many 5 (.sell 600 2000) ++ [.endOfDay]) = (0, 4500 + 5250) := by
  decide +kernel

end Kanon.ZaWash
