import Mathlib.Tactic
import KanonProofs.CashOut

/-!
# Get money out: a plan over one or two days (#60)

`kanon-app/src/lib/exit/getout.ts`. A person asks for an amount; a plan sells coins today, or part today and the rest on
one later day in this tax year or the next. This models the two days' sales, the money, the tax shown and which plans are
shown. Lots are named by who they are (`i`), not by their place in a list, so each day can take them in an order of its
own (oldest first, newest first, dearest first), and in whole smallest units; money is in exact fractions (the app uses
decimals of 40 digits).

* **Two days (`two_days_sell`, `two_days_left`):** each coin a day sells goes from the front of that day's order, the
  second day's from what the first left. Over both days no lot is sold for more than it held, with no assumption about the plans but that a day names
  no lot twice; and what is left plus what was sold is what was held.
* **The amount:** when a coin's lots are enough, its sale is exactly what was wanted (`sellDay_sells`); whole lots and then
  the rest of the amount from one coin add up to the amount (`last_part`); so does the same share of every coin
  (`same_share`). Put together, in fractions: a day's sale raises exactly what was still missing (`last_raises`,
  `same_share_raises`).
* **The tax shown:** the two years' tax with the plan less the two years' tax without it, a loss left over from the first
  carried into the second in both (in Germany the first year's tax also holds last year's, which a loss this year can go
  back to: `tax₀` is any function of the year's results). Two things are left out on purpose, and both make the tax shown the
  higher: a German loss next year going back to this one, and Italy's older losses next year. Then sales in one tax year have their results added before the tax; each year's part is
  rounded up to the cent, so the total is never below the exact figure and less than two cents above it (`shown_tax`).
* **What is shown:** the plain plan (the same share of every coin, today) always comes first, and each plan after it costs
  less than the one before it (`cards_go_down`). That, and not #11's choice, is what keeps every plan at or below the plain
  one: between two plans of nearly the same tax (one unit of money) the app may take the one with fewer sales.

Brazil's page of the same name goes month by month with other code (#32), and isn't covered here.

What isn't proved: that no cheaper plan exists (the page says how many ways it compared; the search only picks which plans
to work out, and every figure shown is worked out again for the plan itself), the rules of each country (their own rows),
that income stays the same every year, or tomorrow's prices (every plan is worked out at today's).
-/

namespace Kanon.GetOut
open Kanon.Lots Kanon.CashOut

/-- How much a plan sells of lot `i`. -/
def soldOf (p : Plan) (i : ℕ) : ℕ := ((p.filter fun s => s.1 = i).map Prod.snd).sum

/-- What a plan leaves of each lot. -/
def after (held : ℕ → ℕ) (p : Plan) : ℕ → ℕ := fun i => held i - soldOf p i

/-- A day's plan sells no lot for more than there is of it. -/
def Fits (held : ℕ → ℕ) (p : Plan) : Prop := ∀ i, soldOf p i ≤ held i

/-- If the second day's plan fits what the first left, over both days no lot is sold for more than it held. -/
theorem two_days_within (held : ℕ → ℕ) (p₁ p₂ : Plan) (h₁ : Fits held p₁) (h₂ : Fits (after held p₁) p₂) (i : ℕ) :
    soldOf p₁ i + soldOf p₂ i ≤ held i := by
  have a := h₁ i; have b := h₂ i; unfold after at b; omega

/-- **#60** If each day's plan fits what there was that day, what is left after both and what both sold add up to what was held.
(`i` names a lot, so this holds whatever order the second day takes them in.) -/
theorem nothing_lost (held : ℕ → ℕ) (p₁ p₂ : Plan) (h₁ : Fits held p₁) (h₂ : Fits (after held p₁) p₂) (i : ℕ) :
    after (after held p₁) p₂ i + (soldOf p₁ i + soldOf p₂ i) = held i := by
  have a := h₁ i; have b := h₂ i; unfold after at *; omega

/-- The coins in lot `i` of a list (none past its end). -/
def inLot (lots : List Lot) (i : ℕ) : ℕ := (lots[i]?.map Lot.qty).getD 0

/-- **#60** A plan that is valid for #10 (existing lots, none twice, none oversold) is a first day's plan here. -/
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

/-- A day's sale of one coin (`take`): from the front of that day's order, each lot giving what is still wanted, or all it has. -/
def sellDay (held : ℕ → ℕ) : List ℕ → ℕ → Plan
  | [], _ => []
  | i :: is, q => (i, min q (held i)) :: sellDay held is (q - min q (held i))

/-- A day's sale of many coins: each with its own order and amount. -/
def sellCoins (held : ℕ → ℕ) (coins : List (List ℕ × ℕ)) : Plan := coins.flatMap fun c => sellDay held c.1 c.2

theorem soldOf_append (p q : Plan) (i : ℕ) : soldOf (p ++ q) i = soldOf p i + soldOf q i := by simp [soldOf]

theorem sellDay_other (held : ℕ → ℕ) (o : List ℕ) (q i : ℕ) (h : i ∉ o) : soldOf (sellDay held o q) i = 0 := by
  induction o generalizing q with
  | nil => simp [sellDay, soldOf]
  | cons j o ih =>
    simp only [List.mem_cons, not_or] at h
    have := ih (q - min q (held j)) h.2
    unfold soldOf at *
    simp [sellDay, Ne.symm h.1] at *
    exact this

theorem sellDay_fits (held : ℕ → ℕ) (o : List ℕ) (q : ℕ) (hn : o.Nodup) : Fits held (sellDay held o q) := by
  intro i
  induction o generalizing q with
  | nil => simp [sellDay, soldOf]
  | cons j o ih =>
    rw [List.nodup_cons] at hn
    by_cases h : j = i
    · subst h
      have := sellDay_other held o (q - min q (held j)) j hn.1
      unfold soldOf at *
      simp [sellDay] at *
      omega
    · have := ih (q - min q (held j)) hn.2
      unfold soldOf at *
      simpa [sellDay, List.filter_cons, h] using this

theorem sellCoins_other (held : ℕ → ℕ) (cs : List (List ℕ × ℕ)) (i : ℕ) (h : i ∉ cs.flatMap Prod.fst) :
    soldOf (sellCoins held cs) i = 0 := by
  induction cs with
  | nil => simp [sellCoins, soldOf]
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at h
    have := ih h.2
    simp only [sellCoins, List.flatMap_cons] at this ⊢
    rw [soldOf_append, sellDay_other _ _ _ _ h.1, this]

/-- **#60** A day's sale of any coins, each in its own order, never sells more of a lot than there is of it. -/
theorem sellCoins_fits (held : ℕ → ℕ) (coins : List (List ℕ × ℕ)) (hn : (coins.flatMap Prod.fst).Nodup) :
    Fits held (sellCoins held coins) := by
  intro i
  induction coins with
  | nil => simp [sellCoins, soldOf]
  | cons c cs ih =>
    simp only [List.flatMap_cons] at hn
    obtain ⟨h1, h2, h3⟩ := List.nodup_append'.mp hn
    have ih := ih h2
    have e : sellCoins held (c :: cs) = sellDay held c.1 c.2 ++ sellCoins held cs := by simp [sellCoins]
    rw [e, soldOf_append]
    by_cases hi : i ∈ c.1
    · rw [sellCoins_other held cs i fun h => h3 hi h]; simpa using sellDay_fits held c.1 c.2 h1 i
    · rw [sellDay_other _ _ _ _ hi]; simpa using ih

/-- **#60** Two days, the second selling from what the first left, in any order of its own: over both, no lot is sold for more than
it held. Nothing is assumed of the plans but that a day names no lot twice. -/
theorem two_days_sell (held : ℕ → ℕ) (d₁ d₂ : List (List ℕ × ℕ)) (h₁ : (d₁.flatMap Prod.fst).Nodup) (h₂ : (d₂.flatMap Prod.fst).Nodup) (i : ℕ) :
    soldOf (sellCoins held d₁) i + soldOf (sellCoins (after held (sellCoins held d₁)) d₂) i ≤ held i :=
  two_days_within held _ _ (sellCoins_fits held d₁ h₁) (sellCoins_fits _ d₂ h₂) i

/-- **#60** When a coin's lots are enough, its sale is exactly what was wanted. -/
theorem sellDay_sells (held : ℕ → ℕ) (o : List ℕ) (q : ℕ) (h : q ≤ (o.map held).sum) : planQty (sellDay held o q) = q := by
  induction o generalizing q with
  | nil => simp at h; simp [sellDay, planQty, h]
  | cons j o ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have := ih (q - min q (held j)) (by omega)
    simp [sellDay, planQty] at *; omega

/-- **#60** The money: what whole lots raised, and the rest of the amount from one coin at its price, add up to the amount. -/
theorem last_part (raised amount price : ℚ) (hp : price ≠ 0) : raised + price * ((amount - raised) / price) = amount := by
  field_simp; ring

/-- **#60** The money: the same share of every coin (each given as what it is worth and its price) adds up to the amount. -/
theorem same_share (amount : ℚ) (cs : List (ℚ × ℚ)) (hp : ∀ c ∈ cs, c.2 ≠ 0) (ht : (cs.map Prod.fst).sum ≠ 0) :
    (cs.map fun c => c.2 * (amount * c.1 / (cs.map Prod.fst).sum / c.2)).sum = amount := by
  generalize hT : (cs.map Prod.fst).sum = T at ht
  have key : ∀ l : List (ℚ × ℚ), (∀ c ∈ l, c.2 ≠ 0) → (l.map fun c => c.2 * (amount * c.1 / T / c.2)).sum = amount * (l.map Prod.fst).sum / T := by
    intro l hl; induction l with
    | nil => simp
    | cons c l ih =>
      have hc := hl c (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
      field_simp
  rw [key cs hp, hT]; field_simp

/-- **#60** What is left after both days and what both days sold add up to what was held. -/
theorem two_days_left (held : ℕ → ℕ) (d₁ d₂ : List (List ℕ × ℕ)) (h₁ : (d₁.flatMap Prod.fst).Nodup) (h₂ : (d₂.flatMap Prod.fst).Nodup) (i : ℕ) :
    let p₁ := sellCoins held d₁
    let p₂ := sellCoins (after held p₁) d₂
    after (after held p₁) p₂ i + (soldOf p₁ i + soldOf p₂ i) = held i :=
  nothing_lost held _ _ (sellCoins_fits held d₁ h₁) (sellCoins_fits _ d₂ h₂) i

/-- How many coins a day's sale takes from one coin's lots (`take`), in fractions: what is still wanted, or all a lot has. -/
def takes (held : ℕ → ℚ) : List ℕ → ℚ → ℚ
  | [], _ => 0
  | i :: is, q => min q (held i) + takes held is (q - min q (held i))

/-- **#60** When a coin's lots are enough, a day's sale takes exactly what was wanted. -/
theorem takes_all (held : ℕ → ℚ) (hh : ∀ i, 0 ≤ held i) (o : List ℕ) (q : ℚ) (h0 : 0 ≤ q) (h : q ≤ (o.map held).sum) :
    takes held o q = q := by
  induction o generalizing q with
  | nil => simp at h; simp [takes, le_antisymm h h0]
  | cons i o ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have a := min_le_left q (held i)
    have b : q - min q (held i) ≤ (o.map held).sum := by
      rcases le_total q (held i) with c | c
      · rw [min_eq_left c, sub_self]
        exact List.sum_nonneg (by simpa using fun x _ => hh x)
      · rw [min_eq_right c]; linarith
    simp only [takes]; rw [ih _ (by linarith) b]; ring

/-- What a coin (its lots in the day's order, its price) is worth. -/
def worth (held : ℕ → ℚ) (c : List ℕ × ℚ) : ℚ := c.2 * (c.1.map held).sum

/-- **#60** Whole lots raised `raised`; the rest comes from one coin that has enough left: together, exactly the amount. -/
theorem last_raises (held : ℕ → ℚ) (hh : ∀ i, 0 ≤ held i) (c : List ℕ × ℚ) (raised amount : ℚ) (hp : 0 < c.2) (h : raised ≤ amount)
    (enough : amount - raised ≤ worth held c) : raised + c.2 * takes held c.1 ((amount - raised) / c.2) = amount := by
  rw [takes_all held hh c.1 _ (div_nonneg (by linarith) hp.le) (by rw [div_le_iff₀ hp]; unfold worth at enough; linarith)]
  field_simp; ring

/-- **#60** The same share of every coin, when all of them together are worth the amount, raises exactly the amount. -/
theorem same_share_raises (held : ℕ → ℚ) (hh : ∀ i, 0 ≤ held i) (cs : List (List ℕ × ℚ)) (amount : ℚ) (hp : ∀ c ∈ cs, 0 < c.2)
    (h0 : 0 < amount) (enough : amount ≤ (cs.map (worth held)).sum) :
    (cs.map fun c => c.2 * takes held c.1 (amount * worth held c / (cs.map (worth held)).sum / c.2)).sum = amount := by
  generalize hT : (cs.map (worth held)).sum = T at enough ⊢
  have pT : 0 < T := by linarith
  have key : ∀ l : List (List ℕ × ℚ), (∀ c ∈ l, 0 < c.2) →
      (l.map fun c => c.2 * takes held c.1 (amount * worth held c / T / c.2)).sum = amount * (l.map (worth held)).sum / T := by
    intro l hl; induction l with
    | nil => simp
    | cons c l ih =>
      have hc := hl c (List.mem_cons_self ..)
      have s0 : 0 ≤ (c.1.map held).sum := List.sum_nonneg (by simpa using fun x _ => hh x)
      have w0 : 0 ≤ worth held c := mul_nonneg hc.le s0
      have t : takes held c.1 (amount * worth held c / T / c.2) = amount * worth held c / T / c.2 := by
        apply takes_all held hh
        · positivity
        · rw [div_le_iff₀ hc, div_le_iff₀ pT]
          have : amount * worth held c ≤ T * worth held c := mul_le_mul_of_nonneg_right enough w0
          unfold worth at *; linarith
      simp only [List.map_cons, List.sum_cons, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
      rw [t]; field_simp
  rw [key cs hp, hT]; field_simp

section Tax
-- `R`: a year's results (short and long term, losses waiting, France's sales, Spain's balances). `tax₀`, `tax₁`: each year's tax. `carry`: what the first year hands on to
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

/-- A tax year's results: those of its days, added (`exact`). -/
def ofYear {R : Type*} [AddCommGroup R] (y : ℕ) (days : List (ℕ × R)) : R := ((days.filter (·.1 = y)).map Prod.snd).sum

/-- **#60** Two days in one tax year: their results are added together before the tax, and the next year gets no sale. -/
theorem same_year_added (so a b : R) (y : ℕ) :
    added tax₀ tax₁ carry so (ofYear y [(y, a), (y, b)]) (ofYear (y + 1) [(y, a), (y, b)]) =
      (tax₀ (so + (a + b)) - tax₀ so, tax₁ (carry (so + (a + b))) - tax₁ (carry so)) := by
  simp [ofYear, added]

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

/-- **#60** The tax shown (`exact`): each year's part rounded up to the cent. It is never below what the plan adds, by the tax functions
given, and less than two cents above it. (Tax in cents.) -/
theorem shown_tax {R : Type*} [AddCommGroup R] (tax₀ tax₁ : R → ℚ) (carry : R → R) (so a b : R) :
    let d := added tax₀ tax₁ carry so a b
    let really := both tax₀ tax₁ carry so a b - both tax₀ tax₁ carry so 0 0
    really ≤ (up d.1 + up d.2 : ℤ) ∧ ((up d.1 + up d.2 : ℤ) : ℚ) < really + 2 := by
  intro d t
  have h := added_is_the_difference tax₀ tax₁ carry so a b
  have r := rounded_up d.1 d.2
  simp only [t, ← h]; exact r

/-- The cards: the plain plan, then each next one only when it costs at least its own gap less than the last card shown. (In the
app: 0.1% of the amount for other coins today, 0.5% for waiting, neither more than about 100 dollars' worth; both above
zero.) -/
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
