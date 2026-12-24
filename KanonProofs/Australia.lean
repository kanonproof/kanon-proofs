import Mathlib.Tactic

/-!
# Australia: the year's net capital gain, losses before the half, tax (#64)

`kanon-app/src/lib/engine/au.ts` (`auAdd`, `auNet`, `auNetOf`, `auIncomeTax`, `auTax`), `src/lib/report/report.ts` (`auReport`) and
`src/lib/exit/getout.ts` (`yearOf`). The law itself (ITAA 1997 s. 102-5, 102-10, 102-15, 115-25, 115-100; the ATO's rates) is read in
`kanon-app/data/official/australia.md`, not proved here.

* **The least any order of losses leaves (`net_least`, `net_reached`):** a year's losses, and unused ones from earlier years, come off
  gains before the half. KANON takes them off gains without the half first; no other way of sharing them out leaves less to be taxed.
* **Each loss is used once (`used_once`, `years_total`):** what the losses take off and what waits add up to the losses there were; over
  any run of years, what is counted (before the half) is the gains less the losses, plus the losses still waiting.
* **Never below 0 (`net_bounds`):** and never more than the year's gains; the half takes off half of what is left of the
  gains on coins held 12 months or more, so never more than half of them.
* **Two numbers are enough (`two_numbers`, `planner_two_years`):** a year is kept as two numbers (gains with the half; every other gain less
  every loss) in place of three. "Ways out" and the tax-loss finder take earlier years' losses off the second; "Get money out" keeps them apart
  and carries what is left into the next tax year. Both give the report's figures, in any order of sales.
* **Wrapping (`wrap_once`, `wrap_can_cost`):** when a wrap counts as a sale, the gain at the wrap and the gain at the later sale add up, before
  the half, to the gain with no wrap. The 12 months start again, so less of it may get the half.
* **The tax (`tax_mono`, `tax_added`):** for the three years KANON has rates for, more income never means less tax and Medicare levy, so a
  net gain never lowers the bill; and it never adds more than the gain itself.

Not covered: which coins are sold first and whether 12 months have passed (the lot ledger's proofs); the rules for what a coin gains from 1
July 2027 (the report marks a year with such sales and says not to use its figures; a plan that reaches 2027/28 uses today's prices and the old
steps); capital gains and losses on anything but crypto; a smaller half for time as a foreign or temporary resident (s. 115-115); rounding to
cents; the Medicare levy's family thresholds and its surcharge, which can add more than a small gain, and its later thresholds (2025/26's is
used for all three years); offsets other than the low income one (from 2027/28 also the Working Australians one, $250); study loans;
collectables and coins kept for personal use.
-/

namespace Kanon.Australia

/-! ## One year -/

/-- `auNet`: the year's net gain, what the half takes off, and the losses left, from the gains without the half (`s`), those with
it (`l`), and all losses, earlier years' included (`w`). -/
def net (s l w : ℚ) : ℚ := max (s - w) 0 + max (l - max (w - s) 0) 0 - max (l - max (w - s) 0) 0 / 2
def half (s l w : ℚ) : ℚ := max (l - max (w - s) 0) 0 / 2
def lossOut (s l w : ℚ) : ℚ := max (max (w - s) 0 - l) 0

/-- **#64** However the losses are shared out (`a` off the gains without the half, `b` off those with it), the year's net gain is
never below what KANON counts. -/
theorem net_least (s l w a b : ℚ) (ha : a ≤ s) (hb : b ≤ l) (hb0 : 0 ≤ b) (hab : a + b ≤ w) :
    net s l w ≤ (s - a) + (l - b) / 2 := by
  unfold net
  rcases le_total (s - w) 0 with h1 | h1 <;> rcases le_total (w - s) 0 with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2] <;>
    [rcases le_total (l - 0) 0 with h3 | h3; rcases le_total (l - (w - s)) 0 with h3 | h3; rcases le_total (l - 0) 0 with h3 | h3; rcases le_total (l - (w - s)) 0 with h3 | h3] <;>
    simp only [max_eq_left, max_eq_right, h3] <;> linarith

/-- **#64** And there is a way of sharing them out that leaves exactly that. -/
theorem net_reached (s l w : ℚ) (hs : 0 ≤ s) (hl : 0 ≤ l) (hw : 0 ≤ w) :
    ∃ a b, 0 ≤ a ∧ a ≤ s ∧ 0 ≤ b ∧ b ≤ l ∧ a + b ≤ w ∧ net s l w = (s - a) + (l - b) / 2 := by
  refine ⟨min s w, min l (w - min s w), le_min hs hw, min_le_left _ _, le_min hl ?_, min_le_left _ _, ?_, ?_⟩
  · linarith [min_le_right s w]
  · linarith [min_le_right l (w - min s w)]
  · unfold net
    rcases le_total s w with h | h
    · rw [min_eq_left h, max_eq_right (by linarith : s - w ≤ 0), max_eq_left (by linarith : (0:ℚ) ≤ w - s)]
      rcases le_total l (w - s) with h' | h'
      · rw [min_eq_left h', max_eq_right (by linarith : l - (w - s) ≤ 0)]; ring
      · rw [min_eq_right h', max_eq_left (by linarith : (0:ℚ) ≤ l - (w - s))]; ring
    · rw [min_eq_right h, max_eq_left (by linarith : (0:ℚ) ≤ s - w), max_eq_right (by linarith : w - s ≤ 0)]
      rw [sub_zero, sub_self, min_eq_right hl, max_eq_left hl]; ring

/-- **#64** What is counted before the half, less what waits, is the gains less the losses: each loss is used once or waits. -/
theorem used_once (s l w : ℚ) : net s l w + half s l w - lossOut s l w = s + l - w := by
  unfold net half lossOut
  rcases le_total (s - w) 0 with h1 | h1 <;> rcases le_total (w - s) 0 with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2] <;>
    [rcases le_total l 0 with h3 | h3; rcases le_total l (w - s) with h3 | h3; rcases le_total l 0 with h3 | h3; rcases le_total l (w - s) with h3 | h3] <;>
    first
      | (rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith)
      | (rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith)

/-- **#64** A loss waits only when nothing is left to tax. -/
theorem waits_only (s l w : ℚ) (hl : 0 ≤ l) (h : 0 < lossOut s l w) : net s l w = 0 ∧ half s l w = 0 := by
  unfold lossOut at h
  have h' : l < max (w - s) 0 := by
    by_contra hc; rw [max_eq_right (by linarith [not_lt.mp hc])] at h; exact lt_irrefl _ h
  have h2 : 0 < w - s := by
    by_contra hc; rw [max_eq_right (not_lt.mp hc)] at h'; linarith
  unfold net half
  rw [max_eq_right (by linarith : l - max (w - s) 0 ≤ 0), max_eq_right (by linarith : s - w ≤ 0)]
  simp

/-- **#64** The net gain is never below 0 nor above the year's gains; the half is never below 0 nor above half of the gains that have it. -/
theorem net_bounds (s l w : ℚ) (hs : 0 ≤ s) (hl : 0 ≤ l) (hw : 0 ≤ w) :
    0 ≤ net s l w ∧ net s l w ≤ s + l / 2 ∧ 0 ≤ half s l w ∧ half s l w ≤ l / 2 := by
  have h1 : 0 ≤ max (l - max (w - s) 0) 0 := le_max_right _ _
  have h2 : max (l - max (w - s) 0) 0 ≤ l := max_le (by linarith [le_max_right (w - s) 0]) hl
  have h3 : 0 ≤ max (s - w) 0 := le_max_right _ _
  have h4 : max (s - w) 0 ≤ s := max_le (by linarith) hs
  unfold net half
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## A year's sales, and the planner's two numbers -/

/-- A sale: its result, and whether the coins were held 12 months or more. -/
structure Sale where
  gain : ℚ
  long : Bool

/-- `auReport`'s sums: gains without the half, gains with it, losses (each 0 or more: `sums_nonneg`). -/
def sums : List Sale → ℚ × ℚ × ℚ
  | [] => (0, 0, 0)
  | x :: xs => if x.gain < 0 then ((sums xs).1, (sums xs).2.1, (sums xs).2.2 - x.gain)
    else if x.long then ((sums xs).1, (sums xs).2.1 + x.gain, (sums xs).2.2) else ((sums xs).1 + x.gain, (sums xs).2.1, (sums xs).2.2)

/-- `auAdd` over the year's sales, starting from what was so far: `short` (below 0 when losses are more) and `long`. -/
def so_far : ℚ × ℚ → List Sale → ℚ × ℚ
  | a, [] => a
  | a, x :: xs => so_far (if x.long ∧ 0 < x.gain then (a.1, a.2 + x.gain) else (a.1 + x.gain, a.2)) xs

/-- `auNetOf`: the two numbers as gains and losses again. -/
def netOf (a : ℚ × ℚ) : ℚ := net (max a.1 0) a.2 (max (-a.1) 0)
def lossOf (a : ℚ × ℚ) : ℚ := lossOut (max a.1 0) a.2 (max (-a.1) 0)

theorem sums_nonneg (xs : List Sale) : 0 ≤ (sums xs).1 ∧ 0 ≤ (sums xs).2.1 ∧ 0 ≤ (sums xs).2.2 := by
  induction xs with
  | nil => simp [sums]
  | cons x xs ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    unfold sums
    split_ifs with hx hl <;> refine ⟨?_, ?_, ?_⟩ <;> simp only <;> linarith

theorem so_far_sums (xs : List Sale) (a : ℚ × ℚ) :
    so_far a xs = (a.1 + (sums xs).1 - (sums xs).2.2, a.2 + (sums xs).2.1) := by
  induction xs generalizing a with
  | nil => simp [so_far, sums]
  | cons x xs ih =>
    unfold so_far sums
    rw [ih]
    rcases lt_trichotomy x.gain 0 with hx | hx | hx
    · rw [if_neg (by rintro ⟨-, h⟩; linarith), if_pos hx]; ext <;> simp only <;> ring
    · rw [if_neg (by rintro ⟨-, h⟩; linarith), if_neg (by linarith)]
      split_ifs <;> ext <;> simp only [hx] <;> ring
    · rw [if_neg (by linarith : ¬ x.gain < 0)]
      by_cases hl : x.long = true
      · rw [if_pos ⟨hl, hx⟩, if_pos hl]; ext <;> simp only <;> ring
      · rw [if_neg (by rintro ⟨h, -⟩; exact hl h), if_neg hl]; ext <;> simp only <;> ring

/-- Only the gains without the half less the losses matter, not each of the two. -/
theorem net_two (s l w : ℚ) : net s l w = netOf (s - w, l) ∧ lossOut s l w = lossOf (s - w, l) := by
  unfold netOf lossOf net lossOut
  simp only
  rcases le_total s w with h | h
  · rw [max_eq_right (by linarith : s - w ≤ 0), max_eq_left (by linarith : (0:ℚ) ≤ -(s - w)), max_eq_left (by linarith : (0:ℚ) ≤ w - s),
      show -(s - w) - 0 = w - s by ring, show (0:ℚ) - -(s - w) = s - w by ring, max_eq_right (by linarith : s - w ≤ 0), max_eq_left (by linarith : (0:ℚ) ≤ w - s)]
    exact ⟨rfl, rfl⟩
  · rw [max_eq_left (by linarith : (0:ℚ) ≤ s - w), max_eq_right (by linarith : -(s - w) ≤ 0), max_eq_right (by linarith : w - s ≤ 0),
      show s - w - 0 = s - w by ring, show (0:ℚ) - (s - w) = w - s by ring, max_eq_left (by linarith : (0:ℚ) ≤ s - w), max_eq_right (by linarith : w - s ≤ 0)]
    exact ⟨rfl, rfl⟩

theorem two_numbers_same (xs : List Sale) (lossIn : ℚ) :
    netOf (so_far (-lossIn, 0) xs) = net (sums xs).1 (sums xs).2.1 ((sums xs).2.2 + lossIn) ∧
    lossOf (so_far (-lossIn, 0) xs) = lossOut (sums xs).1 (sums xs).2.1 ((sums xs).2.2 + lossIn) := by
  have := net_two (sums xs).1 (sums xs).2.1 ((sums xs).2.2 + lossIn)
  rw [this.1, this.2, so_far_sums]
  have e : ((-lossIn, (0:ℚ)).1 + (sums xs).1 - (sums xs).2.2, (-lossIn, (0:ℚ)).2 + (sums xs).2.1) = ((sums xs).1 - ((sums xs).2.2 + lossIn), (sums xs).2.1) := by
    ext <;> simp only <;> ring
  rw [e]; exact ⟨rfl, rfl⟩

theorem sums_perm {xs ys : List Sale} (h : xs.Perm ys) : sums xs = sums ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sums, ih]
  | swap x y l =>
    simp only [sums]
    split_ifs <;> ext <;> simp only <;> ring
  | trans _ _ h1 h2 => exact h1.trans h2

/-- **#64** Two numbers, with earlier years' losses taken off the first ("Ways out", the tax-loss finder), give the report's net gain and
the losses left, whatever order the sales are taken in. -/
theorem two_numbers {xs ys : List Sale} (h : xs.Perm ys) (lossIn : ℚ) :
    netOf (so_far (-lossIn, 0) xs) = net (sums ys).1 (sums ys).2.1 ((sums ys).2.2 + lossIn) ∧
    lossOf (so_far (-lossIn, 0) xs) = lossOut (sums ys).1 (sums ys).2.1 ((sums ys).2.2 + lossIn) := by
  rw [← sums_perm h]; exact two_numbers_same xs lossIn

/-- `getout.ts`, `yearOf`: a year from its two numbers, with earlier years' losses kept apart (`w`): what is counted before the half, the net
gain, and the losses left. -/
def planned (w : ℚ) (a : ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (net (max a.1 0) a.2 (max (-a.1) 0 + w) + half (max a.1 0) a.2 (max (-a.1) 0 + w), net (max a.1 0) a.2 (max (-a.1) 0 + w), lossOut (max a.1 0) a.2 (max (-a.1) 0 + w))
/-- The report's year from its sales: what is counted before the half, the net gain, the losses left. -/
def reported (w : ℚ) (xs : List Sale) : ℚ × ℚ × ℚ :=
  (net (sums xs).1 (sums xs).2.1 ((sums xs).2.2 + w) + half (sums xs).1 (sums xs).2.1 ((sums xs).2.2 + w), net (sums xs).1 (sums xs).2.1 ((sums xs).2.2 + w), lossOut (sums xs).1 (sums xs).2.1 ((sums xs).2.2 + w))

theorem half_two (s l w s' w' : ℚ) (h : s - w = s' - w') : net s l w = net s' l w' ∧ half s l w = half s' l w' ∧ lossOut s l w = lossOut s' l w' := by
  have h2 : w - s = w' - s' := by linarith
  unfold net half lossOut; rw [h, h2]; exact ⟨rfl, rfl, rfl⟩

theorem so_far_append (xs ys : List Sale) (a : ℚ × ℚ) : so_far (so_far a xs) ys = so_far a (xs ++ ys) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- **#64** "Get money out", one year: the two numbers of the sales so far (`old`) and of the plan's (`new`), with earlier years' losses kept
apart, give the report's year on all of them, whatever order they are taken in. -/
theorem planner_year (old new all : List Sale) (h : (old ++ new).Perm all) (w : ℚ) :
    planned w (so_far (so_far (0, 0) old) new) = reported w all := by
  have hs : so_far (so_far (0, 0) old) new = ((sums all).1 - (sums all).2.2, (sums all).2.1) := by
    rw [so_far_append, so_far_sums, sums_perm h]; simp
  rw [hs]
  obtain ⟨a, b, c⟩ := half_two (max ((sums all).1 - (sums all).2.2) 0) (sums all).2.1 (max (-((sums all).1 - (sums all).2.2)) 0 + w) (sums all).1 ((sums all).2.2 + w) (by
    rcases le_total ((sums all).1 - (sums all).2.2) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring)
  simp only [planned, reported, a, b, c]

/-- **#64** And the year after, with the loss the first leaves: both years are the report's. -/
theorem planner_two_years (old new all next next' : List Sale) (h : (old ++ new).Perm all) (h' : next.Perm next') (w : ℚ) :
    planned w (so_far (so_far (0, 0) old) new) = reported w all ∧
    planned (planned w (so_far (so_far (0, 0) old) new)).2.2 (so_far (0, 0) next) = reported (reported w all).2.2 next' := by
  have h1 := planner_year old new all h w
  refine ⟨h1, ?_⟩
  rw [h1]
  exact planner_year [] next next' (by simpa using h') _

/-! ## Losses across years -/

/-- The years in turn, each as its three sums: all that was counted before the half (`net` and `half` together), and the losses still waiting. -/
def years : ℚ → List (ℚ × ℚ × ℚ) → ℚ × ℚ
  | w, [] => (0, w)
  | w, y :: ys => let r := years (lossOut y.1 y.2.1 (y.2.2 + w)) ys; (net y.1 y.2.1 (y.2.2 + w) + half y.1 y.2.1 (y.2.2 + w) + r.1, r.2)

/-- **#64** Over any run of years, what is counted before the half is the gains less the losses and less the losses brought in, plus the
losses still waiting. -/
theorem years_total (ys : List (ℚ × ℚ × ℚ)) (w : ℚ) :
    (years w ys).1 = (ys.map fun y => y.1 + y.2.1 - y.2.2).sum - w + (years w ys).2 := by
  induction ys generalizing w with
  | nil => simp [years]
  | cons y ys ih =>
    have h := used_once y.1 y.2.1 (y.2.2 + w)
    simp only [years, List.map_cons, List.sum_cons]
    rw [ih]; linarith

/-! ## Wrapping -/

/-- A year's gains less its losses. -/
theorem sums_total (xs : List Sale) : (sums xs).1 + (sums xs).2.1 - (sums xs).2.2 = (xs.map Sale.gain).sum := by
  induction xs with
  | nil => simp [sums]
  | cons x xs ih => unfold sums; split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> linarith

/-- **#64** Coins that cost `c` are wrapped when the wrapped coin is worth `v`, which is then its cost, and sold for `p`. Before the half, a year with
both results in it counts (or leaves as a loss) the same in all as with the one sale and no wrap, however long either coin was held
(`a`, `b`, `d`). The half can differ: the wrapped coin's 12 months start again (`wrap_can_cost`). -/
theorem wrap_once (c v p w : ℚ) (a b d : Bool) (xs : List Sale) :
    (reported w (⟨v - c, a⟩ :: ⟨p - v, b⟩ :: xs)).1 - (reported w (⟨v - c, a⟩ :: ⟨p - v, b⟩ :: xs)).2.2
      = (reported w (⟨p - c, d⟩ :: xs)).1 - (reported w (⟨p - c, d⟩ :: xs)).2.2 := by
  have t := fun ys : List Sale => used_once (sums ys).1 (sums ys).2.1 ((sums ys).2.2 + w)
  have s1 := sums_total (⟨v - c, a⟩ :: ⟨p - v, b⟩ :: xs)
  have s2 := sums_total (⟨p - c, d⟩ :: xs)
  simp only [List.map_cons, List.sum_cons] at s1 s2
  have t1 := t (⟨v - c, a⟩ :: ⟨p - v, b⟩ :: xs)
  have t2 := t (⟨p - c, d⟩ :: xs)
  simp only [reported]
  linarith

/-- **#64, an example:** coins held over 12 months, wrapped at what they cost and sold $10,000 up within 12 months of the wrap: $10,000 counts, not the
$5,000 that would have counted with no wrap. -/
theorem wrap_can_cost : (reported 0 [⟨0, true⟩, ⟨10000, false⟩]).2.1 = 10000 ∧ (reported 0 [⟨10000, true⟩]).2.1 = 5000 := by
  norm_num [reported, sums, net]

/-! ## The tax -/

/-- Income above a limit. -/
def above (lo x : ℚ) : ℚ := max (x - lo) 0
/-- `auYear`: the lowest rate, by the year's first July; a year before 2025/26 takes 2025/26's, one after 2027/28 takes 2027/28's. -/
def lowest (year : ℕ) : ℚ := if year ≤ 2025 then 16/100 else if year = 2026 then 15/100 else 14/100
/-- The resident bands: nothing to $18,200, the lowest rate to $45,000, 30% to $135,000, 37% to $190,000, 45% above. -/
def bands (r x : ℚ) : ℚ :=
  r * above 18200 x + (30/100 - r) * above 45000 x + 7/100 * above 135000 x + 8/100 * above 190000 x
/-- The low income tax offset: $700 to $37,500, less 5 cents a dollar to $45,000, then 1.5 cents a dollar until it is gone. -/
def offset (x : ℚ) : ℚ := if x ≤ 37500 then 700 else if x ≤ 45000 then 700 - (x - 37500) * (5/100) else max (325 - (x - 45000) * (15/1000)) 0
/-- The Medicare levy: 10 cents a dollar above $28,011 until it is 2% of the income. -/
def levy (x : ℚ) : ℚ := min (above 28011 x * (1/10)) (x * (2/100))
/-- `auIncomeTax`, for an income of 0 or more; the app counts a lower one as 0. -/
def tax (year : ℕ) (x : ℚ) : ℚ := max (bands (lowest year) x - offset x) 0 + levy x

theorem above_step (lo : ℚ) {x y : ℚ} (h : x ≤ y) : 0 ≤ above lo y - above lo x ∧ above lo y - above lo x ≤ y - x := by
  unfold above
  rcases le_total (x - lo) 0 with h1 | h1 <;> rcases le_total (y - lo) 0 with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2] <;> constructor <;> linarith

theorem offset_step {x y : ℚ} (h : x ≤ y) : 0 ≤ offset x - offset y ∧ offset x - offset y ≤ (y - x) * (5/100) := by
  have h3 : ∀ z : ℚ, 0 ≤ max (325 - (z - 45000) * (15/1000)) 0 := fun z => le_max_right _ _
  unfold offset
  split_ifs <;> first
    | (constructor <;> linarith)
    | (rcases le_total (325 - (y - 45000) * (15/1000)) 0 with h1 | h1 <;> rcases le_total (325 - (x - 45000) * (15/1000)) 0 with h2 | h2 <;>
        simp only [max_eq_left, max_eq_right, h1, h2] <;> constructor <;> linarith)

theorem levy_step {x y : ℚ} (h : x ≤ y) : 0 ≤ levy y - levy x ∧ levy y - levy x ≤ (y - x) * (1/10) := by
  obtain ⟨h1, h2⟩ := above_step 28011 h
  unfold levy
  rcases le_total (above 28011 x * (1/10)) (x * (2/100)) with a | a <;> rcases le_total (above 28011 y * (1/10)) (y * (2/100)) with b | b <;>
    simp only [min_eq_left, min_eq_right, a, b] <;> constructor <;> linarith

theorem lowest_bounds (year : ℕ) : 14/100 ≤ lowest year ∧ lowest year ≤ 16/100 := by
  unfold lowest; split_ifs <;> norm_num

theorem bands_step (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 30/100) {x y : ℚ} (h : x ≤ y) :
    0 ≤ bands r y - bands r x ∧ bands r y - bands r x ≤ (y - x) * (45/100) := by
  obtain ⟨a0, a1⟩ := above_step 18200 h
  obtain ⟨b0, b1⟩ := above_step 45000 h
  obtain ⟨c0, c1⟩ := above_step 135000 h
  obtain ⟨d0, d1⟩ := above_step 190000 h
  have e : bands r y - bands r x = r * (above 18200 y - above 18200 x) + (30/100 - r) * (above 45000 y - above 45000 x)
      + 7/100 * (above 135000 y - above 135000 x) + 8/100 * (above 190000 y - above 190000 x) := by unfold bands; ring
  have h2 : 0 ≤ 30/100 - r := by linarith
  rw [e]
  refine ⟨by positivity, ?_⟩
  have := mul_le_mul_of_nonneg_left a1 h0
  have := mul_le_mul_of_nonneg_left b1 h2
  nlinarith

/-- **#64** Another dollar of income adds between nothing and 60 cents of tax and levy, in every year KANON has rates for. -/
theorem tax_step (year : ℕ) {x y : ℚ} (h : x ≤ y) : 0 ≤ tax year y - tax year x ∧ tax year y - tax year x ≤ (y - x) * (60/100) := by
  obtain ⟨r0, r1⟩ := lowest_bounds year
  obtain ⟨b0, b1⟩ := bands_step (lowest year) (by linarith) (by linarith) h
  obtain ⟨o0, o1⟩ := offset_step h
  obtain ⟨l0, l1⟩ := levy_step h
  unfold tax
  rcases le_total (bands (lowest year) x - offset x) 0 with p | p <;> rcases le_total (bands (lowest year) y - offset y) 0 with q | q <;>
    simp only [max_eq_left, max_eq_right, p, q] <;> constructor <;> linarith

/-- **#64** More income never means less tax. -/
theorem tax_mono (year : ℕ) : Monotone (tax year) := fun _ _ h => by linarith [(tax_step year h).1]

/-- **#64** What a year's net gain `n` adds to the bill (`auTax`): never below 0, never more than the gain, and never less for a bigger gain. -/
theorem tax_added (year : ℕ) (income n : ℚ) (hn : 0 ≤ n) :
    0 ≤ tax year (income + n) - tax year income ∧ tax year (income + n) - tax year income ≤ n ∧
    ∀ m, n ≤ m → tax year (income + n) - tax year income ≤ tax year (income + m) - tax year income := by
  have h := tax_step year (show income ≤ income + n by linarith)
  refine ⟨h.1, by linarith [h.2], fun m hm => ?_⟩
  linarith [tax_mono year (show income + n ≤ income + m by linarith)]

/-- **#64** The two together: the tax a year's sales add, with what earlier years left, is never below 0, and never more than its gains. -/
theorem year_tax (year : ℕ) (income : ℚ) (s l w : ℚ) (hs : 0 ≤ s) (hl : 0 ≤ l) (hw : 0 ≤ w) :
    0 ≤ tax year (income + net s l w) - tax year income ∧ tax year (income + net s l w) - tax year income ≤ s + l / 2 := by
  obtain ⟨h0, h1, -, -⟩ := net_bounds s l w hs hl hw
  obtain ⟨t0, t1, -⟩ := tax_added year income (net s l w) h0
  exact ⟨t0, by linarith⟩

/-- **#64, an example:** $10,000 gained on coins held 12 months, on $90,000 of other income in 2026/27: half of it at 30%, and the 2% levy. -/
theorem example_2026 : tax 2026 (90000 + net 0 10000 0) - tax 2026 90000 = 1600 := by
  norm_num [tax, bands, above, lowest, offset, levy, net]

end Kanon.Australia
