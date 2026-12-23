import Mathlib.Tactic
import KanonProofs.CashOut

/-!
# Get money out: a plan over one or two days (#60)

`kanon-app/src/lib/exit/getout.ts`. A person asks for an amount; a plan sells coins today, or part today and the rest on
one later day in this tax year or the next. #10 covers one day's plan and #11 the choice between plans; this adds the
second day and the second tax year.

* **Two days:** the second day only sells what the first left, so over both days no lot is sold for more than it held, and
  what is left at the end is what was held less everything sold. A plan that is valid for #10 is such a first day.
* **The amount:** the two days' money adds up to the amount asked, and the rest left for the second is never below zero.
* **The tax shown:** what the plan adds is the two years' tax with it less the two years' tax without it, a loss left over
  from the first year carried into the second in both. Two sales in the same tax year are taxed on their results together.
* **Rounding:** each year's figure is rounded up to the cent, so the total shown is never below the exact one, and is less
  than two cents above it.
* **What is offered:** the choice starts from the plain plan, and a plan is shown beside it only when it costs at least a
  given amount less than the one shown before it: along the cards, the tax only goes down.

What isn't proved: that no cheaper plan exists (the page says "compared n ways", not "the cheapest"), the rules of each
country (their own rows), or tomorrow's prices (every plan is worked out at today's).
-/

namespace Kanon.GetOut
open Kanon.Lots Kanon.CashOut

/-- How much a plan sells of lot `i`. -/
def soldOf (p : Plan) (i : ℕ) : ℕ := ((p.filter fun s => s.1 = i).map Prod.snd).sum

/-- What a plan leaves of each lot. -/
def after (held : ℕ → ℕ) (p : Plan) : ℕ → ℕ := fun i => held i - soldOf p i

/-- A day's plan sells no lot for more than there is of it. -/
def Fits (held : ℕ → ℕ) (p : Plan) : Prop := ∀ i, soldOf p i ≤ held i

/-- **#60** Two days, the second from what the first left: over both, no lot is sold for more than it held. -/
theorem two_days_within (held : ℕ → ℕ) (p₁ p₂ : Plan) (h₁ : Fits held p₁) (h₂ : Fits (after held p₁) p₂) (i : ℕ) :
    soldOf p₁ i + soldOf p₂ i ≤ held i := by
  have a := h₁ i; have b := h₂ i; unfold after at b; omega

/-- **#60** What is left after both days and what both days sold add up to what was held. -/
theorem nothing_lost (held : ℕ → ℕ) (p₁ p₂ : Plan) (h₁ : Fits held p₁) (h₂ : Fits (after held p₁) p₂) (i : ℕ) :
    after (after held p₁) p₂ i + (soldOf p₁ i + soldOf p₂ i) = held i := by
  have a := h₁ i; have b := h₂ i; unfold after at *; omega

/-- The coins in lot `i` of a list (none past its end). -/
def inLot (lots : List Lot) (i : ℕ) : ℕ := (lots[i]?.map Lot.qty).getD 0

/-- **#60** A plan that is valid for #10 (existing lots, none twice, none oversold) is a day's plan here. -/
theorem valid_fits (lots : List Lot) (p : Plan) (h : Valid lots p) : Fits (inLot lots) p := by
  intro i
  obtain ⟨hn, hs⟩ := h
  unfold soldOf
  induction p with
  | nil => simp
  | cons s p ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    have rest := ih hn.2 (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    by_cases hi : s.1 = i
    · -- the lot is this step's: no later step names it
      have none : p.filter (fun x => x.1 = i) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hxi
        exact hn.1 (List.mem_map.mpr ⟨x, hx, by simp at hxi; rw [hxi, hi]⟩)
      obtain ⟨l, hl, hq⟩ := hs s (List.mem_cons_self ..)
      simp [hi, none, inLot]
      rw [hi] at hl
      simp [hl, hq]
    · simpa [List.filter_cons, hi] using rest

/-- **#60** The money: the first part, never more than the amount, and the rest add up to it, and the rest is never below zero. -/
theorem days_add_up (amount first : ℚ) (h : first ≤ amount) :
    0 ≤ amount - first ∧ first + (amount - first) = amount := ⟨by linarith, by ring⟩

section Tax
-- `R`: a year's results (short term, long term). `tax₀`, `tax₁`: each year's tax. `carry`: what the first year hands on to
-- the next (a loss left over).
variable {R : Type*} [AddCommGroup R] (tax₀ tax₁ : R → ℚ) (carry : R → R)

/-- Both years' tax, with `so` the first year's result before the plan, `a` what the plan adds to it and `b` to the next. -/
def both (so a b : R) : ℚ := tax₀ (so + a) + tax₁ (carry (so + a) + b)

/-- What the plan adds to each year (`added` in getout.ts). -/
def added (so a b : R) : ℚ × ℚ := (tax₀ (so + a) - tax₀ so, tax₁ (carry (so + a) + b) - tax₁ (carry so))

/-- **#60** The tax shown for a plan is exactly what the two years cost with it, less what they cost without it. -/
theorem added_is_the_difference (so a b : R) :
    (added tax₀ tax₁ carry so a b).1 + (added tax₀ tax₁ carry so a b).2 = both tax₀ tax₁ carry so a b - both tax₀ tax₁ carry so 0 0 := by
  simp only [added, both, add_zero]; ring

/-- **#60** Two sales in one tax year are taxed on their results together: the order they come in changes nothing. -/
theorem same_year_together (so a b : R) : added tax₀ tax₁ carry so (a + b) 0 = added tax₀ tax₁ carry so (b + a) 0 := by
  rw [add_comm a b]

/-- **#60** A plan that adds no result adds no tax. -/
theorem no_sale_no_tax (so : R) : added tax₀ tax₁ carry so 0 0 = (0, 0) := by simp [added]
end Tax

/-- Rounded up to the cent, in cents. -/
def up (x : ℚ) : ℤ := ⌈x⌉

/-- **#60** Two years each rounded up: the total shown is never below the exact tax, and less than two cents above it. -/
theorem rounded_up (a b : ℚ) : a + b ≤ (up a + up b : ℤ) ∧ ((up a + up b : ℤ) : ℚ) < a + b + 2 := by
  unfold up
  have := Int.le_ceil a; have := Int.le_ceil b
  have := Int.ceil_lt_add_one a; have := Int.ceil_lt_add_one b
  push_cast; constructor <;> linarith

/-- The cards: the plain plan, then each next one only when it costs at least its own gap less than the last card shown. -/
def cards (last : ℚ) : List (ℚ × ℚ) → List ℚ
  | [] => [last]
  | (gap, t) :: rest => if t + gap ≤ last then last :: cards t rest else cards last rest

theorem cards_head (last : ℚ) (l : List (ℚ × ℚ)) (hg : ∀ x ∈ l, 0 < x.1) : ∀ t ∈ cards last l, t ≤ last := by
  induction l generalizing last with
  | nil => simp [cards]
  | cons x l ih =>
    obtain ⟨gap, t⟩ := x
    have hg' : ∀ x ∈ l, 0 < x.1 := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have pos : 0 < gap := hg (gap, t) (List.mem_cons_self ..)
    intro u hu
    simp only [cards] at hu
    split_ifs at hu with c
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact le_refl _
      · linarith [ih t hg' u hu]
    · exact ih last hg' u hu

/-- **#60** Along the cards the tax only goes down: every card after another costs less than it. -/
theorem cards_go_down (last : ℚ) (l : List (ℚ × ℚ)) (hg : ∀ x ∈ l, 0 < x.1) : (cards last l).Pairwise (· > ·) := by
  induction l generalizing last with
  | nil => simp [cards]
  | cons x l ih =>
    obtain ⟨gap, t⟩ := x
    have hg' : ∀ x ∈ l, 0 < x.1 := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have pos : 0 < gap := hg (gap, t) (List.mem_cons_self ..)
    simp only [cards]
    split_ifs with c
    · refine List.pairwise_cons.mpr ⟨fun u hu => ?_, ih t hg'⟩
      have := cards_head t l hg' u hu
      show u < last
      linarith
    · exact ih last hg'

/-- **#60** The plain plan is always shown, and nothing shown costs more than it. -/
theorem plain_first (last : ℚ) (l : List (ℚ × ℚ)) (hg : ∀ x ∈ l, 0 < x.1) :
    (cards last l).head? = some last ∧ ∀ t ∈ cards last l, t ≤ last := by
  refine ⟨?_, cards_head last l hg⟩
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [cards]
    split_ifs
    · rfl
    · exact ih fun x hx => hg x (List.mem_cons_of_mem _ hx)

end Kanon.GetOut
