import Mathlib.Tactic

/-!
# Canada: average cost, superficial losses, half of the gain, tax by province (#63)

`kanon-app/src/lib/engine/ca.ts` (`caRun`), `ca-tax.ts` and `src/lib/report/report.ts` (`caReport`). The law itself (Income Tax
Act s. 47, 54, 40(2)(g)(i), 53(1)(f); the CRA's Guide T4037 and technical interpretation 2004-0073011E5) is read in
`kanon-app/data/official/canada.md`, not proved here.

* **Average cost (`average_kept`):** a sale takes the average with it, and the coins left keep the same average.
* **The superficial part (`denied_bounds`, `denied_all`, `denied_none`):** `min (S, P, B) / S` of a loss: never below 0 nor above
  the loss; all of it when at least as many were bought in the 61 days and are left at their end as were sold; none of it when none
  was bought or none is left.
* **A gain is never touched, a loss never becomes a gain (`counted_gain`, `counted_loss`).**
* **Nothing is lost, only put off (`run_total`, `all_sold`):** over any history, what counts adds up to what came in less what was
  paid, plus the cost still held (denied losses in it) and those waiting for their coins; once all is sold and none waits, it is
  exactly what came in less what was paid.
* **The 61 days (`window_61`).**
* **Losses across years (`years_total`):** over any run of years, what is taxed (before the half) is the years' results added up,
  less the loss brought in, plus the loss still waiting: each loss is used once.
* **The tax (`income_tax_mono`, `extra_tax`):** bands of growing income less a credit for a basic amount that is fixed or shrinks,
  with Ontario's surtax and premium and Quebec's abatement, never fall as income rises, so half of a gain never lowers the tax.

Not covered: which purchases are the person's spouse's or company's (the app can't see them and says so), several sales sharing
one purchase (each is measured on its own, as the CRA's formula is written, so more can be put off than need be), the days themselves
(tested in the app), rounding to cents, the alternative minimum tax and every other credit.
-/

namespace Kanon.Canada

/-! ## One coin's pool -/

/-- The cost of `x` of the `Q` coins of a pool that cost `C`, at its average; no more coins than it has. -/
def costOf (Q C x : ℚ) : ℚ := C * (min x Q / Q)

/-- **#63** The coins left after a sale keep the average cost. -/
theorem average_kept (Q C x : ℚ) (hQ : 0 < Q) (hx : x < Q) : (C - costOf Q C x) / (Q - x) = C / Q := by
  have h : Q - x ≠ 0 := by linarith
  unfold costOf; rw [min_eq_left hx.le]; field_simp

/-- The superficial part of a loss `L` on `S` coins sold: `P` bought in the 61 days, `B` left at their end. -/
def denied (S P B L : ℚ) : ℚ := L * (min S (min P B) / S)

/-- **#63** It is never below 0 and never more than the loss. -/
theorem denied_bounds (S P B L : ℚ) (hS : 0 < S) (hP : 0 ≤ P) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    0 ≤ denied S P B L ∧ denied S P B L ≤ L := by
  have h0 : 0 ≤ min S (min P B) / S := div_nonneg (le_min hS.le (le_min hP hB)) hS.le
  have h1 : min S (min P B) / S ≤ 1 := (div_le_one hS).mpr (min_le_left _ _)
  exact ⟨mul_nonneg hL h0, by unfold denied; nlinarith⟩

/-- **#63** All of the loss is put off exactly when at least as many coins as were sold were bought and are left. -/
theorem denied_all (S P B L : ℚ) (hS : 0 < S) (hL : 0 < L) : denied S P B L = L ↔ S ≤ P ∧ S ≤ B := by
  unfold denied
  constructor
  · intro h
    have h1 : min S (min P B) / S = 1 := by
      have := mul_left_cancel₀ hL.ne' (h.trans (mul_one L).symm); exact this
    have h2 : min S (min P B) = S := by rwa [div_eq_one_iff_eq hS.ne'] at h1
    have h3 : S ≤ min P B := by rw [← h2]; exact min_le_right _ _
    exact le_min_iff.mp h3
  · rintro ⟨hP, hB⟩
    rw [min_eq_left (le_min hP hB), div_self hS.ne', mul_one]

/-- **#63** None of it is when none was bought in the 61 days, or none is left at their end. -/
theorem denied_none (S P B L : ℚ) (hS : 0 < S) (hP : 0 ≤ P) (hB : 0 ≤ B) (h : P = 0 ∨ B = 0) : denied S P B L = 0 := by
  have : min S (min P B) = 0 := by
    rcases h with rfl | rfl
    · rw [min_eq_left hB, min_eq_right hS.le]
    · rw [min_eq_right hP, min_eq_right hS.le]
  unfold denied; rw [this]; simp

/-- What counts of a sale that brought `p` for coins that cost `c`: a gain whole, a loss less its superficial part. -/
def putOff (S P B p c : ℚ) : ℚ := if p < c then denied S P B (c - p) else 0
def counts (S P B p c : ℚ) : ℚ := p - c + putOff S P B p c

/-- **#63** A gain is never touched. -/
theorem counted_gain (S P B p c : ℚ) (h : c ≤ p) : counts S P B p c = p - c := by
  unfold counts putOff; rw [if_neg (not_lt.mpr h), add_zero]

/-- **#63** A loss counts for no more than it is, and never becomes a gain. -/
theorem counted_loss (S P B p c : ℚ) (hS : 0 < S) (hP : 0 ≤ P) (hB : 0 ≤ B) (h : p < c) :
    p - c ≤ counts S P B p c ∧ counts S P B p c ≤ 0 := by
  have := denied_bounds S P B (c - p) hS hP hB (by linarith)
  unfold counts putOff; rw [if_pos h]; constructor <;> linarith [this.1, this.2]

/-! ## A history -/

/-- `ca.ts`, `caRun`: the coins owned, what they cost, and the losses waiting for coins still to come. -/
structure Pool where
  qty : ℚ
  cost : ℚ
  waiting : ℚ

/-- What happens to one coin. `sell`: `bought` and `left` are P and B; `now`: the coins its denied loss belongs to are already
there. `leave`: coins that go with their cost (to a spouse). -/
inductive Event
  | buy (qty cost : ℚ)
  | sell (qty got bought left : ℚ) (now : Bool)
  | leave (qty : ℚ)

/-- After one event: the pool, and what counts for tax. -/
def step (s : Pool) : Event → Pool × ℚ
  | .buy q c => (⟨s.qty + q, s.cost + c + s.waiting, 0⟩, 0)
  | .sell q p b l now =>
      let c := costOf s.qty s.cost q
      let d := putOff q b l p c
      (⟨s.qty - min q s.qty, s.cost - c + (if now then d else 0), s.waiting + (if now then 0 else d)⟩, counts q b l p c)
  | .leave q => (⟨s.qty - min q s.qty, s.cost - costOf s.qty s.cost q, s.waiting⟩, 0)

/-- What came in, less what was paid; the cost that leaves with coins is no longer paid for the person's own. -/
def net (s : Pool) : Event → ℚ
  | .buy _ c => -c
  | .sell _ p _ _ _ => p
  | .leave q => costOf s.qty s.cost q

/-- A whole history: the pool at its end, all that counted, and all that came in less what was paid for coins that didn't leave. -/
def run : Pool → List Event → Pool × ℚ × ℚ
  | s, [] => (s, 0, 0)
  | s, e :: es => let r := run (step s e).1 es; (r.1, (step s e).2 + r.2.1, net s e + r.2.2)

theorem step_total (s : Pool) (e : Event) :
    (step s e).2 + (s.cost + s.waiting) = net s e + ((step s e).1.cost + (step s e).1.waiting) := by
  cases e with
  | buy q c => simp only [step, net]; ring
  | sell q p b l now => cases now <;> simp only [step, net, counts, if_true, if_false, Bool.false_eq_true] <;> ring
  | leave q => simp only [step, net]; ring

/-- **#63** Over any history, what counted is what came in less what was paid (for coins that didn't leave), plus the cost still
held and the losses still waiting, less those there at the start. -/
theorem run_total (es : List Event) (s : Pool) :
    (run s es).2.1 = (run s es).2.2 + ((run s es).1.cost + (run s es).1.waiting) - (s.cost + s.waiting) := by
  induction es generalizing s with
  | nil => simp [run]
  | cons e es ih => have h := step_total s e; have := ih (step s e).1; simp only [run]; linarith

/-- **#63** From nothing: once no cost is held and none waits, everything put off has counted, and the total is exactly what came in
less what was paid. -/
theorem all_sold (es : List Event) (hc : (run ⟨0, 0, 0⟩ es).1.cost = 0) (hw : (run ⟨0, 0, 0⟩ es).1.waiting = 0) :
    (run ⟨0, 0, 0⟩ es).2.1 = (run ⟨0, 0, 0⟩ es).2.2 := by
  have := run_total es ⟨0, 0, 0⟩; rw [hc, hw] at this; simpa using this

/-- Selling every coin held leaves no cost, unless a loss of that same sale goes to coins already there. -/
theorem sell_all (s : Pool) (p b l : ℚ) (hQ : 0 < s.qty) :
    (step s (.sell s.qty p b l false)).1.qty = 0 ∧ (step s (.sell s.qty p b l false)).1.cost = 0 := by
  simp [step, costOf, div_self hQ.ne']

/-- The days on which a purchase makes a sale's loss superficial: 30 before, the day itself and 30 after. -/
def window (sale : ℤ) : Finset ℤ := Finset.Icc (sale - 30) (sale + 30)
/-- **#63** They are 61. -/
theorem window_61 (sale : ℤ) : (window sale).card = 61 := by
  unfold window; rw [Int.card_Icc]; have : sale + 30 + 1 - (sale - 30) = 61 := by ring
  rw [this]; rfl

/-! ## Years -/

/-- One year: what is taxed (before the half) and the loss that waits, from the year's result and the loss brought in. -/
def year (loss result : ℚ) : ℚ × ℚ := (max (result - loss) 0, max (loss - result) 0)
def years : ℚ → List ℚ → ℚ × ℚ
  | loss, [] => (0, loss)
  | loss, r :: rs => let y := year loss r; let rest := years y.2 rs; (y.1 + rest.1, rest.2)

/-- **#63** A year is taxed or leaves a loss, never both, and neither is below 0. -/
theorem year_one (loss result : ℚ) : 0 ≤ (year loss result).1 ∧ 0 ≤ (year loss result).2 ∧ ((year loss result).1 = 0 ∨ (year loss result).2 = 0) := by
  refine ⟨le_max_right _ _, le_max_right _ _, ?_⟩
  rcases le_total result loss with h | h
  · left; exact max_eq_right (by linarith)
  · right; exact max_eq_right (by linarith)

/-- **#63** Every loss is used once: what is taxed over the years is their results, less the loss brought in, plus the loss left. -/
theorem years_total (rs : List ℚ) (loss : ℚ) : (years loss rs).1 = rs.sum - loss + (years loss rs).2 := by
  induction rs generalizing loss with
  | nil => simp [years]
  | cons r rs ih =>
    have h : (year loss r).1 = r - loss + (year loss r).2 := by
      unfold year; rcases le_total r loss with h | h
      · simp only [max_eq_right (show r - loss ≤ 0 by linarith), max_eq_left (show (0:ℚ) ≤ loss - r by linarith)]; ring
      · simp only [max_eq_left (show (0:ℚ) ≤ r - loss by linarith), max_eq_right (show loss - r ≤ 0 by linarith)]; ring
    simp only [years, List.sum_cons]; rw [h, ih]; ring

/-! ## The tax -/

/-- Income over `lo`, never below 0. -/
def above (lo x : ℚ) : ℚ := max (x - lo) 0
/-- Tax by bands, each `(from, rate)` up to the next. -/
def bands : List (ℚ × ℚ) → ℚ → ℚ
  | [], _ => 0
  | [(lo, r)], x => r * above lo x
  | (lo, r) :: (hi, r') :: rest, x => r * (above lo x - above hi x) + bands ((hi, r') :: rest) x

/-- Bands in order of income, with no rate below 0. -/
def Fine : List (ℚ × ℚ) → Prop
  | [] => True
  | [(_, r)] => 0 ≤ r
  | (lo, r) :: (hi, r') :: rest => 0 ≤ r ∧ lo ≤ hi ∧ Fine ((hi, r') :: rest)

theorem above_mono (lo : ℚ) {x y : ℚ} (h : x ≤ y) : above lo x ≤ above lo y := max_le_max (by linarith) le_rfl
theorem slice_mono {lo hi x y : ℚ} (hl : lo ≤ hi) (h : x ≤ y) : above lo x - above hi x ≤ above lo y - above hi y := by
  unfold above
  rcases max_cases (x - lo) 0 with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases max_cases (x - hi) 0 with ⟨b, _⟩ | ⟨b, _⟩ <;>
    rcases max_cases (y - lo) 0 with ⟨c, _⟩ | ⟨c, _⟩ <;> rcases max_cases (y - hi) 0 with ⟨d, _⟩ | ⟨d, _⟩ <;> rw [a, b, c, d] <;> linarith

theorem bands_mono : ∀ (bs : List (ℚ × ℚ)), Fine bs → ∀ {x y : ℚ}, x ≤ y → bands bs x ≤ bands bs y
  | [], _, _, _, _ => le_rfl
  | [(_, _)], hr, _, _, h => mul_le_mul_of_nonneg_left (above_mono _ h) hr
  | (_, _) :: (hi, r') :: rest, ⟨hr, hl, hf⟩, _, _, h =>
      add_le_add (mul_le_mul_of_nonneg_left (slice_mono hl h) hr) (bands_mono ((hi, r') :: rest) hf h)

/-- Tax by bands less the credit for a basic amount at the lowest rate, never below 0 (`afterBasic`). -/
def afterBasic (bs : List (ℚ × ℚ)) (basic : ℚ → ℚ) (low x : ℚ) : ℚ := max (bands bs x - basic x * low) 0

theorem afterBasic_mono (bs : List (ℚ × ℚ)) (hf : Fine bs) (basic : ℚ → ℚ) (hb : Antitone basic) (low : ℚ) (hl : 0 ≤ low) :
    Monotone (afterBasic bs basic low) := fun x y h =>
  max_le_max (by nlinarith [bands_mono bs hf h, mul_le_mul_of_nonneg_right (hb h) hl]) le_rfl

/-- `caIncomeTax`: the federal part times what Quebec's abatement leaves of it (`keep`, 1 elsewhere), and the province's with its
surtax (Ontario: 20% of its tax over `s₁`, 36% more over `s₂`; `a₁ = a₂ = 0` elsewhere) and its premium. -/
def incomeTax (fed prov : ℚ → ℚ) (keep s₁ a₁ s₂ a₂ : ℚ) (premium : ℚ → ℚ) (x : ℚ) : ℚ :=
  keep * fed x + (prov x + a₁ * above s₁ (prov x) + a₂ * above s₂ (prov x) + premium x)

/-- **#63** More income never means less tax. -/
theorem income_tax_mono (fed prov premium : ℚ → ℚ) (keep s₁ a₁ s₂ a₂ : ℚ) (hf : Monotone fed) (hp : Monotone prov) (hq : Monotone premium)
    (hk : 0 ≤ keep) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) : Monotone (incomeTax fed prov keep s₁ a₁ s₂ a₂ premium) := fun x y h => by
  have a := mul_le_mul_of_nonneg_left (hf h) hk
  have b := mul_le_mul_of_nonneg_left (above_mono s₁ (hp h)) h₁
  have c := mul_le_mul_of_nonneg_left (above_mono s₂ (hp h)) h₂
  have d := hp h; have e := hq h
  unfold incomeTax; linarith

/-- The half of a year's net gain that is taxed; nothing for a loss (`caTaxable`). -/
def taxable (n : ℚ) : ℚ := max n 0 / 2

/-- **#63** The extra tax a year's crypto brings is never below 0, is 0 for a year with no net gain, and never falls as the gain grows. -/
theorem extra_tax (T : ℚ → ℚ) (hT : Monotone T) (income : ℚ) :
    (∀ n, 0 ≤ T (income + taxable n) - T income) ∧ (∀ n, n ≤ 0 → T (income + taxable n) - T income = 0) ∧
    ∀ n m, n ≤ m → T (income + taxable n) - T income ≤ T (income + taxable m) - T income := by
  refine ⟨fun n => ?_, fun n hn => ?_, fun n m h => ?_⟩
  · have : 0 ≤ taxable n := div_nonneg (le_max_right _ _) (by norm_num)
    exact sub_nonneg.mpr (hT (by linarith))
  · unfold taxable; rw [max_eq_right hn]; simp
  · have : taxable n ≤ taxable m := div_le_div_of_nonneg_right (max_le_max h le_rfl) (by norm_num)
    exact sub_le_sub_right (hT (by linarith)) _

/-- **#63** The whole of it for the app's own shape: bands less a fixed or shrinking basic amount, surtax, premium and abatement. -/
theorem app_tax_mono (fb pb : List (ℚ × ℚ)) (hfb : Fine fb) (hpb : Fine pb) (basic basic' premium : ℚ → ℚ) (hb : Antitone basic) (hb' : Antitone basic')
    (hq : Monotone premium) (low low' keep s₁ s₂ : ℚ) (hl : 0 ≤ low) (hl' : 0 ≤ low') (hk : 0 ≤ keep) :
    Monotone (incomeTax (afterBasic fb basic low) (afterBasic pb basic' low') keep s₁ (1 / 5) s₂ (9 / 25) premium) :=
  income_tax_mono _ _ _ _ _ _ _ _ (afterBasic_mono fb hfb basic hb low hl) (afterBasic_mono pb hpb basic' hb' low' hl') hq hk (by norm_num) (by norm_num)

/-! ## The CRA's examples, by this model -/

/-- S 50, P 20, B 60 and a loss of $750: $300 is put off. -/
example : denied 50 20 60 750 = 300 := by norm_num [denied]
/-- 2.5061 coins that cost $15,000, swapped for $20,600: $5,600, and $2,800 of it is taxed; had they cost $25,000, a loss of $4,400. -/
example : counts 2.5061 0 0 20600 15000 = 5600 ∧ taxable 5600 = 2800 ∧ counts 2.5061 0 0 20600 25000 = -4400 := by
  norm_num [counts, putOff, denied, taxable]
/-- The guide's STU shares: 100 at $15, 150 at $20, 200 sold, 350 at $21: 400 that cost $8,250. -/
example : (run ⟨0, 0, 0⟩ [.buy 100 1500, .buy 150 3000, .sell 200 5000 0 50 true, .buy 350 7350]).1.cost = 8250 := by
  norm_num [run, step, costOf, putOff, denied]

end Kanon.Canada
