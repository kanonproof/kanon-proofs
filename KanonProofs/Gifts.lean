import Mathlib.Tactic

/-!
# Gifts, donations, stolen and lost coins: UK and US (#58)

The person says what a transfer was (`kanon-app/src/lib/money-map/labels.ts`); each country's law decides what that
does (`data/official/gifts-losses.md`). Amounts are exact here; the app rounds each shown row to the cent.

**US, a gift received, not from a husband or wife** (IRS digital asset FAQ 76 and 77; IRC 1015(a)): `g` is what the giver paid for the coins sold, `v`
what they were worth on the day of the gift, `p` what they were sold for.

* Sold for at least what the giver paid: the gain counts from what the giver paid.
* Given when worth less than the giver paid, and sold for less than that worth: the loss counts from the worth.
* In between: neither.
* A gain only above what the giver paid, a loss only below the lower of the two; never a bigger loss than from the
  giver's cost; more received never lowers the result; a sale in parts at one price per coin uses each part's share of both
  figures and gives the same in all.

**US, a donation** (FAQ 78; IRC 170): the figure a deduction starts from is the value for coins held more than a year,
else the lower of cost and value: never above the value, and over many lots never above the value of them all.

**UK, a day with coins given to family** (TCGA 1992 s.18(3), HMRC CG14561): the day's cost is shared by the number of
coins. The day's coins given to family, taken together (KANON doesn't ask which person each gift was to), stand apart when
they made a loss, and nothing disappears: gains less losses less the loss set apart is the day's whole result.

**UK, coins given to a husband, wife, civil partner or charity** (s.58, s.257): those that come from the section 104 pool
(after the same-day and 30-day matching every disposal goes through) take their share of its cost, and the cost of each
coin left doesn't change.

**Which label counts where.** Each answer does one thing per country. An answer about coins that went out is never used for
coins that came in, nor a gift answer under the other country's name (the transfer is asked about again).
-/

namespace Kanon.Gifts

/-! ## US: a gift received -/

/-- The cost a sale of gifted coins uses (`lots.ts`, `giftBasis`; `labels.ts` when the giver paid no more than the value). -/
def costUsed (g v p : ℚ) : ℚ := if v < g then (if g ≤ p then g else if p < v then v else p) else g

/-- The gain (or loss, below 0) on Form 8949. -/
def result (g v p : ℚ) : ℚ := p - costUsed g v p

/-- **#58** Sold for at least what the giver paid: the gain counts from what the giver paid. -/
theorem gain_from_giver (g v p : ℚ) (h : g ≤ p) : result g v p = p - g := by
  unfold result costUsed; split_ifs <;> rfl

/-- **#58** Given when worth less than the giver paid, sold for less than that worth: the loss counts from the worth. -/
theorem loss_from_value (g v p : ℚ) (hv : v < g) (h : p < v) : result g v p = p - v := by
  unfold result costUsed; rw [if_pos hv, if_neg (by linarith), if_pos h]

/-- **#58** In between, neither a gain nor a loss. -/
theorem neither (g v p : ℚ) (hv : v ≤ p) (hg : p < g) : result g v p = 0 := by
  unfold result costUsed; rw [if_pos (by linarith), if_neg (by linarith), if_neg (by linarith)]; ring

/-- **#58** Given when worth at least what the giver paid: always from what the giver paid, a loss too. -/
theorem worth_more (g v p : ℚ) (h : g ≤ v) : result g v p = p - g := by
  unfold result costUsed; rw [if_neg (by linarith)]

/-- **#58** There is a gain exactly when the coins sold for more than the giver paid. -/
theorem gain_iff (g v p : ℚ) : 0 < result g v p ↔ g < p := by
  unfold result costUsed; split_ifs <;> constructor <;> intro h <;> linarith

/-- **#58** There is a loss exactly when they sold for less than both what the giver paid and what they were worth. -/
theorem loss_iff (g v p : ℚ) : result g v p < 0 ↔ p < min g v := by
  unfold result costUsed; rw [lt_min_iff]
  split_ifs with h1 h2 h3
  · constructor
    · intro h; linarith
    · rintro ⟨h, _⟩; linarith
  · constructor
    · intro _; exact ⟨by linarith, h3⟩
    · intro _; linarith
  · constructor
    · intro h; linarith
    · rintro ⟨_, h⟩; exact absurd h h3
  · constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h, _⟩; linarith

/-- **#58** Never a bigger loss (or a smaller gain) than from what the giver paid, and never a bigger gain than from the
lower of the two figures, which is the one the ledger keeps elsewhere. -/
theorem between_the_two (g v p : ℚ) : p - g ≤ result g v p ∧ result g v p ≤ p - min g v := by
  unfold result costUsed
  rcases le_total g v with h | h
  · rw [min_eq_left h, if_neg (by linarith)]; exact ⟨le_refl _, le_refl _⟩
  · rw [min_eq_right h]; split_ifs <;> constructor <;> linarith

/-- **#58** Selling for more never lowers the result. -/
theorem result_mono (g v p q : ℚ) (h : p ≤ q) : result g v p ≤ result g v q := by
  unfold result costUsed; split_ifs <;> linarith

/-- **#58** A sale of part of the gift, at the same price per coin, uses that part's share of both figures: the result is
that share of the whole's. -/
theorem in_parts (g v p k : ℚ) (hk : 0 < k) : result (k * g) (k * v) (k * p) = k * result g v p := by
  have a : k * v < k * g ↔ v < g := mul_lt_mul_iff_right₀ hk
  have b : k * g ≤ k * p ↔ g ≤ p := mul_le_mul_iff_right₀ hk
  have c : k * p < k * v ↔ p < v := mul_lt_mul_iff_right₀ hk
  unfold result costUsed; simp only [a, b, c]; split_ifs <;> ring

/-- **#58** With nothing to show what the giver paid, the cost is 0 and all that was received is gain. -/
theorem no_proof (v p : ℚ) (hv : 0 ≤ v) : result 0 v p = p := by rw [worth_more 0 v p hv]; ring

/-! ## US: a donation -/

/-- The figure a charity deduction starts from, for the coins of one lot. -/
def deductFrom (long : Bool) (cost value : ℚ) : ℚ := if long then value else min cost value

/-- **#58** Never above what the coins were worth; for coins held a year or less, never above their cost either. -/
theorem deduct_le (long : Bool) (cost value : ℚ) :
    deductFrom long cost value ≤ value ∧ (long = false → deductFrom long cost value ≤ cost) := by
  cases long <;> simp [deductFrom]

/-- **#58** Lot by lot, the figure for a whole donation is never above what all its coins were worth. -/
theorem deduct_total_le (lots : List (Bool × ℚ × ℚ)) :
    (lots.map fun l => deductFrom l.1 l.2.1 l.2.2).sum ≤ (lots.map fun l => l.2.2).sum := by
  induction lots with
  | nil => simp
  | cons l ls ih => simp only [List.map_cons, List.sum_cons]; linarith [(deduct_le l.1 l.2.1 l.2.2).1]

/-! ## UK: a day with coins given to family -/

/-- The family part's own result: what those coins were worth that day, less their share of the day's cost. -/
def familyPart (famValue dayCost famQty dayQty : ℚ) : ℚ := famValue - dayCost * famQty / dayQty

/-- A day's gains, the losses that count, and the loss set apart (`report.ts`, `gbReport`). `rest`: what the day's other
coins sold for. -/
structure Day where
  gains : ℚ
  losses : ℚ
  apart : ℚ

def day (famValue rest dayCost famQty dayQty : ℚ) : Day :=
  let f := familyPart famValue dayCost famQty dayQty
  let all := famValue + rest - dayCost
  if f < 0 then ⟨max (all - f) 0, max (-(all - f)) 0, -f⟩ else ⟨max all 0, max (-all) 0, 0⟩

private theorem max_sub (x : ℚ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- **#58** Nothing disappears: gains less losses less the loss set apart is the day's whole result. -/
theorem day_adds_up (fv r c fq q : ℚ) :
    (day fv r c fq q).gains - (day fv r c fq q).losses - (day fv r c fq q).apart = fv + r - c := by
  unfold day; simp only; split_ifs with h
  · have := max_sub (fv + r - c - familyPart fv c fq q); simp only; linarith
  · have := max_sub (fv + r - c); simp only; linarith

/-- **#58** A loss on the day's coins given to family, taken together, is set apart whole; when together they made a gain,
nothing is. -/
theorem apart_is_the_family_loss (fv r c fq q : ℚ) : (day fv r c fq q).apart = max (-(familyPart fv c fq q)) 0 := by
  unfold day; simp only; split_ifs with h
  · simp only; rw [max_eq_left (by linarith)]
  · simp only; rw [max_eq_right (by linarith)]

/-- **#58** When the family part made a loss, the losses that count are those of the day's other coins alone, at their own
share of the cost. -/
theorem losses_without_family (fv r c fq q : ℚ) (h : familyPart fv c fq q < 0) :
    (day fv r c fq q).losses = max ((c - c * fq / q) - r) 0 := by
  unfold day; simp only [if_pos h]; congr 1; unfold familyPart; ring

/-- **#58** All the day's coins given to family at a loss: no loss counts, and no gain either. -/
theorem all_to_family (fv c q : ℚ) (hq : q ≠ 0) (h : fv < c) :
    (day fv 0 c q q).losses = 0 ∧ (day fv 0 c q q).gains = 0 ∧ (day fv 0 c q q).apart = c - fv := by
  have f : familyPart fv c q q = fv - c := by unfold familyPart; field_simp
  unfold day; simp only [f, if_pos (show fv - c < 0 by linarith)]
  refine ⟨?_, ?_, by ring⟩ <;> norm_num

/-! ## UK: coins that leave the pool with their cost -/

/-- **#58** Coins given to a husband, wife, civil partner or charity that come from the pool take their share of its cost:
each coin left costs what it did, and when all of them go no cost stays behind. -/
theorem leaves_with_its_cost (qty cost n : ℚ) (hq : 0 < qty) (hn : n ≤ qty) :
    (n < qty → (cost - cost * n / qty) / (qty - n) = cost / qty) ∧ (n = qty → cost - cost * n / qty = 0) := by
  constructor
  · intro h
    have : qty - n ≠ 0 := by linarith
    field_simp
  · rintro rfl; field_simp; ring

/-! ## Which label counts where -/

inductive Country | uk | us
  deriving DecidableEq
inductive Out | given | gift | giftFamily | giftSpouse | donated | stolen | lost
  deriving DecidableEq
/-- What the ledger does with coins that went out: a sale at the day's value; they leave with their cost, unreported; or
they stay the person's, held apart. -/
inductive Does | sale | leaves | kept
  deriving DecidableEq

/-- `labels.ts`, `OUT`. `none`: the answer doesn't belong to that country, so it isn't used. -/
def does : Country → Out → Option Does
  | .uk, .gift | .uk, .giftFamily => some .sale
  | .uk, .giftSpouse | .uk, .donated => some .leaves
  | .uk, .stolen | .uk, .lost => some .kept
  | .uk, .given => none
  | .us, .given | .us, .donated => some .leaves
  | .us, .stolen | .us, .lost => some .kept
  | .us, .gift | .us, .giftFamily | .us, .giftSpouse => none

/-- What is used, for coins out (`out`) with or without a value that day: a sale needs one. -/
def used (c : Country) (out priced : Bool) (a : Out) : Option Does :=
  if out then (does c a).filter fun d => priced || d != .sale else none

/-- **#58** Never used for coins that came in, nor under the other country's name for a gift. -/
theorem only_where_it_belongs (c : Country) (priced : Bool) (a : Out) :
    used c false priced a = none ∧ used .us true priced .gift = none ∧ used .us true priced .giftFamily = none ∧
      used .us true priced .giftSpouse = none ∧ used .uk true priced .given = none := by
  cases priced <;> cases c <;> cases a <;> decide

/-- **#58** Nothing that happens to coins in the US but a sale is a sale: no gift, donation, theft or loss of keys is
reported as one. In the UK only a gift to someone other than a husband, wife or civil partner is. -/
theorem sales_only (priced : Bool) (a : Out) :
    used .us true priced a ≠ some .sale ∧ (used .uk true priced a = some .sale ↔ priced = true ∧ (a = .gift ∨ a = .giftFamily)) := by
  cases priced <;> cases a <;> decide

/-- **#58** A gift counted as a sale always has a value that day. -/
theorem sale_has_value (c : Country) (a : Out) : used c true false a ≠ some .sale := by
  cases c <;> cases a <;> decide

/-- **#58** Stolen coins and coins whose keys are lost stay the person's in both countries: held apart, never a sale. (That
coins moved between places keep their date and cost is #4, `Lots.lean`.) -/
theorem still_theirs (c : Country) (priced : Bool) :
    used c true priced .stolen = some .kept ∧ used c true priced .lost = some .kept := by
  cases c <;> cases priced <;> decide

/-! ## US: which day counts for what -/

/-- A lot: the day the person got the coins, and since when they count as held (the giver's day, where it can be shown). -/
structure Held where
  got : ℕ
  since : ℕ

/-- The day a sale's holding period counts from (`lots.ts`, `giftBasis`): the day of the gift when the loss counts from the
value that day, else the giver's. -/
def heldFrom (l : Held) (g v p : ℚ) : ℕ := if v < g ∧ p < v then l.got else l.since

/-- **#58** The giver's day counts for every gain; the day of the gift only for a loss counted from the value that day. -/
theorem held_from (l : Held) (g v p : ℚ) :
    (0 < result g v p → heldFrom l g v p = l.since) ∧ (heldFrom l g v p ≠ l.since → result g v p = p - v ∧ result g v p < 0) := by
  constructor
  · intro h
    have := (gain_iff g v p).1 h
    unfold heldFrom; rw [if_neg (by rintro ⟨a, b⟩; linarith)]
  · intro h
    unfold heldFrom at h
    by_cases c : v < g ∧ p < v
    · have e := loss_from_value g v p c.1 c.2
      exact ⟨e, by rw [e]; linarith [c.2]⟩
    · exact absurd (if_neg c) h

end Kanon.Gifts
