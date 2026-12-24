import Mathlib.Tactic

/-!
# Canada: average cost, superficial losses, half of the gain, tax by province (#63)

`kanon-app/src/lib/engine/ca.ts` (`caRun`), `ca-tax.ts`, `src/lib/report/report.ts` (`caReport`) and, for the losses of earlier years,
`src/lib/exit/getout.ts` (`yearOf`; the report shows the half before earlier years' losses, and those apart). The law itself (Income Tax
Act s. 47, 54, 40(2)(g)(i), 53(1)(f); the CRA's Guide T4037 and technical interpretation 2004-0073011E5) is read in
`kanon-app/data/official/canada.md`, not proved here.

* **Average cost (`average_kept`):** a sale takes the coins' average with it, and the coins left keep the same average, before any part
  of its loss that is put off is added to their cost.
* **The superficial part (`denied_bounds`, `denied_all`, `denied_none`):** `min (S, P, B) / S` of a loss: never below 0 nor above
  the loss; all of it when at least as many were bought in the 61 days and are left at their end as were sold; none of it when none
  was bought or none is left. Coins given to a spouse in those days count as bought and as left (`step`, `put_off_more`), and that part
  goes into the spouse's cost; coins that left with no record in those days count as left.
* **A gain is never touched, a loss never becomes a gain (`counted_gain`, `counted_loss`).**
* **Nothing is lost, only put off (`run_total`, `all_sold`):** over any history, what counts adds up to what came in less what was
  paid, plus the cost still held (denied losses in it) and those waiting for their coins; once every coin is gone and no loss
  waits, it is exactly what came in less what was paid. Coins that leave (to a spouse, or with no record of where) take their cost
  with them, and a loss put off onto coins given to a spouse goes with those.
* **The 61 days (`window_61`).**
* **Losses across years (`years_total`):** over any run of years, what is taxed (before the half) is the years' results added up,
  less the loss brought in, plus the loss still waiting: each loss is used once.
* **The tax (`income_tax_mono`, `app_tax_mono`, `extra_tax`):** bands of growing income less a credit for a basic amount that is fixed or shrinks,
  with Ontario's surtax and premium and Quebec's abatement, never fall as income rises, so half of a gain never lowers the tax.

Not covered: what the person's spouse or company buys (the app can't see it and says so); several sales sharing one purchase (each is
measured on its own, as the CRA's formula is written, so more can be put off than need be); which purchases fall in the 61 days, how
many coins given to a spouse or sent somewhere unknown count as kept, and a coin that changes its name (it leaves one pool at its cost
and comes into another, and its recent purchases go along: tested in the app); losses taken back to the three years before; other
capital gains and losses; rounding to cents; the alternative minimum tax, every other credit, and benefits that fall as income rises.
-/

namespace Kanon.Canada

/-! ## One coin's pool -/

/-- The cost of `x` of the `Q` coins of a pool that cost `C`, at its average: all of `C` when `x` is more than it has, 0 when it has
none (coins that never came in cost nothing). -/
def costOf (Q C x : ℚ) : ℚ := C * (min x Q / Q)

/-- **#63** A sale takes the average with it and leaves the rest at the same average (a loss put off is added to their cost after that,
in `step`). -/
theorem average_kept (Q C x : ℚ) (hQ : 0 < Q) (hx : x < Q) :
    costOf Q C x = x * (C / Q) ∧ (C - costOf Q C x) / (Q - x) = C / Q := by
  have h : Q - x ≠ 0 := by linarith
  unfold costOf; rw [min_eq_left hx.le]; constructor <;> field_simp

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

/-- The part of a sale's loss that is put off; nothing for a gain. `p`: what it brought, `c`: what the coins cost. -/
def putOff (S P B p c : ℚ) : ℚ := if p < c then denied S P B (c - p) else 0
/-- What counts of the sale: a gain whole, a loss less its superficial part. -/
def counts (S P B p c : ℚ) : ℚ := p - c + putOff S P B p c

/-- **#63** A gain is never touched. -/
theorem counted_gain (S P B p c : ℚ) (h : c ≤ p) : counts S P B p c = p - c := by
  unfold counts putOff; rw [if_neg (not_lt.mpr h), add_zero]

/-- **#63** A loss counts for no more than it is, and never becomes a gain. -/
theorem counted_loss (S P B p c : ℚ) (hS : 0 < S) (hP : 0 ≤ P) (hB : 0 ≤ B) (h : p < c) :
    p - c ≤ counts S P B p c ∧ counts S P B p c ≤ 0 := by
  have := denied_bounds S P B (c - p) hS hP hB (by linarith)
  unfold counts putOff; rw [if_pos h]; constructor <;> linarith [this.1, this.2]

/-- **#63** More coins bought or kept never put off less, so the part that goes with coins given to a spouse (what is put off with
them counted, less what is put off without them) is never below 0. -/
theorem put_off_more (S P B P' B' p c : ℚ) (hS : 0 < S) (hP : P ≤ P') (hB : B ≤ B') : putOff S P B p c ≤ putOff S P' B' p c := by
  unfold putOff; split
  · next h =>
    unfold denied
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_min le_rfl (min_le_min hP hB)) hS.le) (by linarith)
  · exact le_rfl

/-! ## A history -/

/-- `ca.ts`, `caRun`: the coins owned, what they cost, and the losses waiting for coins still to come. -/
structure Pool where
  qty : ℚ
  cost : ℚ
  waiting : ℚ

/-- What happens to one coin. `sell`: `bought` and `left` are the person's own P and B
(coins that left with no record in those days still count in B), `given` the coins given to a spouse in those
days, which count in both; `before`: some of the coins bought came in before the sale. `leave`: coins that go with their cost (to a
spouse, or with no record of where). -/
inductive Event
  | buy (qty cost : ℚ)
  | sell (qty got bought left given : ℚ) (before : Bool)
  | leave (qty : ℚ)

/-- An event of more than no coins. -/
def Real : Event → Prop
  | .buy q _ => 0 < q
  | .sell q _ _ _ _ _ => 0 < q
  | .leave q => 0 < q

/-- After one event: the pool, and what counts for tax. The person's own part of a loss put off joins the cost of the coins bought: those
already there, or, when none came before the sale or none is left, the next ones; the rest goes into the cost of the spouse's. -/
def step (s : Pool) : Event → Pool × ℚ
  | .buy q c => (⟨s.qty + q, s.cost + c + s.waiting, 0⟩, 0)
  | .sell q p b l g before =>
      let c := costOf s.qty s.cost q
      let own := putOff q b l p c
      let now := before && decide (q < s.qty)
      (⟨s.qty - min q s.qty, s.cost - c + (if now then own else 0), s.waiting + (if now then 0 else own)⟩, counts q (b + g) (l + g) p c)
  | .leave q => (⟨s.qty - min q s.qty, s.cost - costOf s.qty s.cost q, s.waiting⟩, 0)

/-- What came in, less what was paid; the cost that leaves with coins, and a loss put off onto a spouse's coins, are the person's no
longer. -/
def net (s : Pool) : Event → ℚ
  | .buy _ c => -c
  | .sell q p b l g _ => p + (putOff q (b + g) (l + g) p (costOf s.qty s.cost q) - putOff q b l p (costOf s.qty s.cost q))
  | .leave q => costOf s.qty s.cost q

/-- A whole history: the pool at its end, all that counted, and all that came in less what was paid, apart from the cost that left with
coins and the losses put off onto a spouse's coins (`net`). -/
def run : Pool → List Event → Pool × ℚ × ℚ
  | s, [] => (s, 0, 0)
  | s, e :: es => let r := run (step s e).1 es; (r.1, (step s e).2 + r.2.1, net s e + r.2.2)

theorem step_total (s : Pool) (e : Event) :
    (step s e).2 + (s.cost + s.waiting) = net s e + ((step s e).1.cost + (step s e).1.waiting) := by
  cases e with
  | buy q c => simp only [step, net]; ring
  | sell q p b l g before => simp only [step, net, counts]; split <;> ring
  | leave q => simp only [step, net]; ring

/-- **#63** Over any history, what counted is what came in less what was paid (coins that left took their cost with them, and a loss
put off onto a spouse's coins went with those), plus the cost still held and the losses still waiting, less those there at the start. -/
theorem run_total (es : List Event) (s : Pool) :
    (run s es).2.1 = (run s es).2.2 + ((run s es).1.cost + (run s es).1.waiting) - (s.cost + s.waiting) := by
  induction es generalizing s with
  | nil => simp [run]
  | cons e es ih => have h := step_total s e; have := ih (step s e).1; simp only [run]; linarith

/-- A pool with no coins holds no cost. -/
def Sound (s : Pool) : Prop := 0 ≤ s.qty ∧ (s.qty = 0 → s.cost = 0)

theorem costOf_all {Q C x : ℚ} (hQ : 0 < Q) (h : Q ≤ x) : costOf Q C x = C := by
  unfold costOf; rw [min_eq_right h, div_self hQ.ne', mul_one]

theorem taken (s : Pool) (hs : Sound s) (q : ℚ) :
    0 ≤ s.qty - min q s.qty ∧ (s.qty - min q s.qty = 0 → ¬ q < s.qty ∧ s.cost - costOf s.qty s.cost q = 0) := by
  refine ⟨sub_nonneg.mpr (min_le_right _ _), fun h => ?_⟩
  have h1 : s.qty ≤ q := by have := min_le_left q s.qty; linarith
  refine ⟨not_lt.mpr h1, ?_⟩
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [hs.2 h0.symm]; simp [costOf]
  · rw [costOf_all h0 h1, sub_self]

theorem step_sound (s : Pool) (hs : Sound s) (e : Event) (he : Real e) : Sound (step s e).1 := by
  cases e with
  | buy q c =>
    have hq : 0 < q := he
    exact ⟨by have := hs.1; simp only [step]; linarith, fun h => by have := hs.1; simp only [step] at h; linarith⟩
  | sell q p b l g before =>
    obtain ⟨a, b'⟩ := taken s hs q
    refine ⟨a, fun h => ?_⟩
    obtain ⟨h1, h2⟩ := b' h
    simp only [step, h1, decide_false, Bool.and_false, Bool.false_eq_true, if_false, add_zero, h2]
  | leave q =>
    obtain ⟨a, b'⟩ := taken s hs q
    exact ⟨a, fun h => (b' h).2⟩

theorem run_sound (es : List Event) (he : ∀ e ∈ es, Real e) (s : Pool) (hs : Sound s) : Sound (run s es).1 := by
  induction es generalizing s with
  | nil => exact hs
  | cons e es ih =>
    exact ih (fun x hx => he x (List.mem_cons_of_mem _ hx)) _ (step_sound s hs e (he e List.mem_cons_self))

/-- **#63** From nothing: once every coin is gone and no loss waits, everything put off onto the person's own coins has counted, and the total is exactly what
came in less what was paid (coins that left took their cost with them, and a loss put off onto a spouse's coins went with those). -/
theorem all_sold (es : List Event) (he : ∀ e ∈ es, Real e) (hq : (run ⟨0, 0, 0⟩ es).1.qty = 0) (hw : (run ⟨0, 0, 0⟩ es).1.waiting = 0) :
    (run ⟨0, 0, 0⟩ es).2.1 = (run ⟨0, 0, 0⟩ es).2.2 := by
  have h := run_total es ⟨0, 0, 0⟩
  rw [(run_sound es he ⟨0, 0, 0⟩ ⟨le_rfl, fun _ => rfl⟩).2 hq, hw] at h; simpa using h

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

/-- `basicOf`: a basic amount that shrinks in a straight line from `hi` at `a` to `lo` at `b`. -/
def shrinks (hi lo a b x : ℚ) : ℚ := if x ≤ a then hi else if b ≤ x then lo else hi - (x - a) * (hi - lo) / (b - a)

theorem shrinks_anti (hi lo a b : ℚ) (h : lo ≤ hi) (hab : a < b) : Antitone (shrinks hi lo a b) := by
  have hba : 0 < b - a := by linarith
  have key : ∀ z, a ≤ z → z ≤ b → lo ≤ hi - (z - a) * (hi - lo) / (b - a) ∧ hi - (z - a) * (hi - lo) / (b - a) ≤ hi := by
    intro z h1 h2
    have h3 : (z - a) * (hi - lo) / (b - a) ≤ hi - lo := by rw [div_le_iff₀ hba]; nlinarith
    have h4 : 0 ≤ (z - a) * (hi - lo) / (b - a) := div_nonneg (mul_nonneg (by linarith) (by linarith)) hba.le
    constructor <;> linarith
  intro x y hxy
  show shrinks hi lo a b y ≤ shrinks hi lo a b x
  unfold shrinks
  by_cases hx1 : x ≤ a
  · rw [if_pos hx1]
    by_cases hy1 : y ≤ a
    · rw [if_pos hy1]
    · rw [if_neg hy1]
      by_cases hy2 : b ≤ y
      · rw [if_pos hy2]; exact h
      · rw [if_neg hy2]; exact (key y (by linarith) (by linarith)).2
  · have hy1 : ¬ y ≤ a := fun hh => hx1 (hxy.trans hh)
    rw [if_neg hx1, if_neg hy1]
    by_cases hx2 : b ≤ x
    · rw [if_pos hx2, if_pos (hx2.trans hxy)]
    · rw [if_neg hx2]
      by_cases hy2 : b ≤ y
      · rw [if_pos hy2]; exact (key x (by linarith) (by linarith)).1
      · rw [if_neg hy2]
        have : (x - a) * (hi - lo) / (b - a) ≤ (y - a) * (hi - lo) / (b - a) :=
          div_le_div_of_nonneg_right (by nlinarith) hba.le
        linarith

/-- Ontario's health premium (`premium`): five steps, each a slope up to a cap that is reached before the next begins. -/
def ontarioPremium (x : ℚ) : ℚ :=
  min 300 (above 20000 x * (6 / 100)) + min 150 (above 36000 x * (6 / 100)) + min 150 (above 48000 x / 4) + min 150 (above 72000 x / 4) + min 150 (above 200000 x / 4)

theorem ontarioPremium_mono : Monotone ontarioPremium := fun x y h => by
  have k := fun lo => above_mono lo h
  unfold ontarioPremium
  gcongr <;> exact k _

/-- **#63** So more income never means less tax, for every place in the app: bands less a fixed or shrinking basic amount, with the surtax (a₁ = a₂ = 0 outside Ontario),
the premium (0 outside Ontario) and the abatement (keep = 1 outside Quebec). -/
theorem app_tax_mono (fb pb : List (ℚ × ℚ)) (hfb : Fine fb) (hpb : Fine pb) (basic basic' premium : ℚ → ℚ) (hb : Antitone basic) (hb' : Antitone basic')
    (hq : Monotone premium) (low low' keep s₁ a₁ s₂ a₂ : ℚ) (hl : 0 ≤ low) (hl' : 0 ≤ low') (hk : 0 ≤ keep) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) :
    Monotone (incomeTax (afterBasic fb basic low) (afterBasic pb basic' low') keep s₁ a₁ s₂ a₂ premium) :=
  income_tax_mono _ _ _ _ _ _ _ _ (afterBasic_mono fb hfb basic hb low hl) (afterBasic_mono pb hpb basic' hb' low' hl') hq hk h₁ h₂

/-- Alberta, 2026: no surtax and no premium; the federal basic amount shrinks. -/
example : Monotone (incomeTax (afterBasic [(0, 14/100), (58523, 205/1000), (117045, 26/100), (181440, 29/100), (258482, 33/100)] (shrinks 16452 14829 181440 258482) (14/100))
    (afterBasic [(0, 8/100), (61200, 1/10), (154259, 12/100), (185111, 13/100), (246813, 14/100), (370220, 15/100)] (fun _ => 22769) (8/100)) 1 0 0 0 0 (fun _ => 0)) :=
  app_tax_mono _ _ (by norm_num [Fine]) (by norm_num [Fine]) _ _ _ (shrinks_anti _ _ _ _ (by norm_num) (by norm_num)) antitone_const monotone_const _ _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
/-- Ontario, 2026. -/
example : Monotone (incomeTax (afterBasic [(0, 14/100), (58523, 205/1000), (117045, 26/100), (181440, 29/100), (258482, 33/100)] (shrinks 16452 14829 181440 258482) (14/100))
    (afterBasic [(0, 505/10000), (53891, 915/10000), (107785, 1116/10000), (150000, 1216/10000), (220000, 1316/10000)] (fun _ => 12989) (505/10000)) 1 5818 (1/5) 7446 (9/25) ontarioPremium) :=
  app_tax_mono _ _ (by norm_num [Fine]) (by norm_num [Fine]) _ _ _ (shrinks_anti _ _ _ _ (by norm_num) (by norm_num)) antitone_const ontarioPremium_mono _ _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-! ## Worked examples, by this model: CI's for a part of a loss, the CRA's crypto page and Guide T4037 -/

/-- S 50, P 20, B 60 and a loss of $750: $300 is put off. -/
example : denied 50 20 60 750 = 300 := by norm_num [denied]
/-- 2.5061 coins that cost $15,000, swapped for $20,600: $5,600, and $2,800 of it is taxed; had they cost $25,000, a loss of $4,400. -/
example : counts 2.5061 0 0 20600 15000 = 5600 ∧ taxable 5600 = 2800 ∧ counts 2.5061 0 0 20600 25000 = -4400 := by
  norm_num [counts, putOff, denied, taxable]
/-- The guide's STU shares: 100 at $15, 150 at $20, 200 sold, 350 at $21: 400 that cost $8,250. -/
example : (run ⟨0, 0, 0⟩ [.buy 100 1500, .buy 150 3000, .sell 200 5000 0 50 0 true, .buy 350 7350]).1.cost = 8250 := by
  norm_num [run, step, costOf, putOff, denied]

/-- 2 coins at $100, 1 sold at $60, the other given to a spouse within the 30 days: the $40 is put off, into the spouse's coin. -/
example : run ⟨0, 0, 0⟩ [.buy 2 200, .sell 1 60 0 0 1 false, .leave 1] = (⟨0, 0, 0⟩, 0, 0) := by
  norm_num [run, step, net, costOf, counts, putOff, denied]

end Kanon.Canada
