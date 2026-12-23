import Mathlib.Tactic

/-!
# Coins that came for nothing (#62)

A gift, an airdrop asked for nothing in return, coins mined, a new coin from a fork: the person says which
(`kanon-app/src/lib/money-map/labels.ts`, `IN` and `labelled`), and each country's law decides whether they are income that
day, what they cost, and since when they count as held. The law itself is read in `kanon-app/data/official/labels-more.md`
and `gifts-losses.md`, not proved here. The US rule for a gift from anyone but a husband or wife is #58's (`Gifts.lean`).

* **Taxed once (`once`):** where the coins are income, that income and the gain on a later sale add up to what the sale
  brought in, no more and no less; where they are not, only the gain counts, from the cost the law gives.
* **Careful (`zero_most`):** where no cost is known, 0 gives the biggest gain any cost could.
* **Only with what the law needs (`needs_value`, `needs_giver`, `not_after`):** never at a value or a giver's cost that isn't
  known, nor from a day after the coins came.
* **Coins that went out (`does`):** which answers count as a sale, per country, and that a sale always has a value.
-/

namespace Kanon.FreeCoins

inductive Country | uk | us | jp | de | it | es | fr deriving DecidableEq
inductive Free | gifted | spouse | airdrop | mined | fork deriving DecidableEq
/-- `labels.ts`, `InTax`. -/
inductive Tax | income | value | zero | zeroDated | giver | giverDated | irsGift deriving DecidableEq

/-- `labels.ts`, `IN`. `none`: the answer isn't offered there, and one saved elsewhere isn't used. -/
def rule : Country → Free → Option Tax
  | .uk, .gifted => some .value | .uk, .spouse => some .giver | .uk, .airdrop => some .zero | .uk, .mined => some .income | .uk, .fork => some .zero
  | .us, .gifted => some .irsGift | .us, .spouse => some .giverDated | .us, .airdrop => some .income | .us, .mined => some .income | .us, .fork => some .income
  | .jp, .gifted => some .value | .jp, .airdrop => some .income | .jp, .mined => some .income | .jp, .fork => some .zero
  | .de, .gifted => some .giverDated | .de, .airdrop => some .zero | .de, .mined => some .income | .de, .fork => some .zeroDated
  | .it, .gifted => some .giver | .es, .gifted => some .value | .fr, .gifted => some .value
  | _, _ => none

/-- How the coins are booked: the income of the day they came, their cost, and the day they count as held from. -/
structure Booked where
  income : ℚ
  cost : ℚ
  since : ℕ

/-- `labelled`, and what the money map makes of it. `value`: what the coins were worth the day they came (`day`), where known;
`paid`: what the giver paid; `bought`: the day the giver, or the person for a fork's old coins, bought them. Coins with no price
that count as income count at 0. -/
def book (t : Tax) (value paid : Option ℚ) (bought : Option ℕ) (day : ℕ) : Option Booked :=
  if bought.any (fun b => day < b) then none else
  match t with
  | .income => some ⟨value.getD 0, value.getD 0, day⟩
  | .value => value.map fun v => ⟨0, v, day⟩
  | .zero => some ⟨0, 0, day⟩
  | .zeroDated => some ⟨0, 0, bought.getD day⟩
  | .giver => paid.map fun c => ⟨0, c, day⟩
  | .giverDated => paid.map fun c => ⟨0, c, bought.getD day⟩
  | .irsGift => none

/-- All that is taxed over the coins' life when they are sold for `p`: the income, and the gain. -/
def taxed (b : Booked) (p : ℚ) : ℚ := b.income + (p - b.cost)

/-- **#62, taxed once:** coins that were income, or that cost nothing, are taxed on exactly what they were sold for, over the
day they came and the day they went together. -/
theorem once (t : Tax) (ht : t = .income ∨ t = .zero ∨ t = .zeroDated) (value paid : Option ℚ) (bought : Option ℕ) (day : ℕ)
    (b : Booked) (h : book t value paid bought day = some b) (p : ℚ) : taxed b p = p := by
  unfold book at h
  split at h
  · simp at h
  · rcases ht with rfl | rfl | rfl <;> simp only [Option.some.injEq] at h <;> subst h <;> simp [taxed]

/-- **#62** A gift at its value that day: no income, and a sale is taxed on what it brings above that value. -/
theorem at_value (v : ℚ) (paid : Option ℚ) (bought : Option ℕ) (day : ℕ) (b : Booked)
    (h : book .value (some v) paid bought day = some b) (p : ℚ) : b.income = 0 ∧ taxed b p = p - v := by
  unfold book at h
  split at h
  · simp at h
  · simp only [Option.map_some, Option.some.injEq] at h; subst h; simp [taxed]

/-- **#62** A gift at what the giver paid: no income, and a sale is taxed on what it brings above that. -/
theorem at_giver (t : Tax) (ht : t = .giver ∨ t = .giverDated) (c : ℚ) (value : Option ℚ) (bought : Option ℕ) (day : ℕ) (b : Booked)
    (h : book t value (some c) bought day = some b) (p : ℚ) : b.income = 0 ∧ taxed b p = p - c := by
  unfold book at h
  split at h
  · simp at h
  · rcases ht with rfl | rfl <;> simp only [Option.map_some, Option.some.injEq] at h <;> subst h <;> simp [taxed]

/-- **#62, careful:** a cost of 0 gives a gain at least as big as any cost could. -/
theorem zero_most (t : Tax) (ht : t = .zero ∨ t = .zeroDated) (value paid : Option ℚ) (bought : Option ℕ) (day : ℕ) (b : Booked)
    (h : book t value paid bought day = some b) (p c : ℚ) (hc : 0 ≤ c) : b.income = 0 ∧ p - c ≤ p - b.cost := by
  unfold book at h
  split at h
  · simp at h
  · rcases ht with rfl | rfl <;> simp only [Option.some.injEq] at h <;> subst h <;> simp [hc]

/-- **#62** Only a label the law calls income makes income. -/
theorem income_only (t : Tax) (ht : t ≠ .income) (value paid : Option ℚ) (bought : Option ℕ) (day : ℕ) (b : Booked)
    (h : book t value paid bought day = some b) : b.income = 0 := by
  unfold book at h
  split at h
  · simp at h
  · cases t <;> simp at ht h
    · obtain ⟨v, -, rfl⟩ := h; rfl
    · subst h; rfl
    · subst h; rfl
    · obtain ⟨v, -, rfl⟩ := h; rfl
    · obtain ⟨v, -, rfl⟩ := h; rfl

/-- **#62** A gift that counts at its value isn't used without one. -/
theorem needs_value (paid : Option ℚ) (bought : Option ℕ) (day : ℕ) : book .value none paid bought day = none := by
  unfold book; split <;> simp

/-- **#62** A gift that keeps the giver's cost isn't used without it. -/
theorem needs_giver (t : Tax) (ht : t = .giver ∨ t = .giverDated) (value : Option ℚ) (bought : Option ℕ) (day : ℕ) :
    book t value none bought day = none := by
  unfold book
  split
  · rfl
  · rcases ht with rfl | rfl <;> simp

/-- **#62** An answer whose day is after the coins came isn't used, whatever the label. -/
theorem not_after (t : Tax) (value paid : Option ℚ) (b day : ℕ) (h : day < b) : book t value paid (some b) day = none := by
  simp [book, h]

/-- **#62** Coins never count as held from a day after they came; and from an earlier one only where the law takes the giver's,
or the old coins', day. -/
theorem held_since (t : Tax) (value paid : Option ℚ) (bought : Option ℕ) (day : ℕ) (b : Booked)
    (h : book t value paid bought day = some b) : b.since ≤ day ∧ (b.since ≠ day → t = .zeroDated ∨ t = .giverDated) := by
  unfold book at h
  split at h
  · simp at h
  · rename_i hb
    have hd : bought.getD day ≤ day := by
      cases bought with
      | none => simp
      | some x => simpa using hb
    cases t <;> simp at h
    · subst h; simp
    · obtain ⟨v, -, rfl⟩ := h; simp
    · subst h; simp
    · subst h; exact ⟨hd, fun _ => Or.inl rfl⟩
    · obtain ⟨v, -, rfl⟩ := h; simp
    · obtain ⟨v, -, rfl⟩ := h; exact ⟨hd, fun _ => Or.inr rfl⟩

/-- **#62** An airdrop, mined coins or a fork's new coin are, in every country that offers the answer, either income that day or
coins that cost nothing: never a cost without income. -/
theorem free_coins (c : Country) (f : Free) (hf : f = .airdrop ∨ f = .fork ∨ f = .mined) (t : Tax) (h : rule c f = some t) :
    t = .income ∨ t = .zero ∨ t = .zeroDated := by
  rcases hf with rfl | rfl | rfl <;> cases c <;> simp [rule] at h <;> subst h <;> simp

/-! ## Coins that went out -/

inductive Gone | given | gift | giftFamily | giftSpouse | donated | stolen | lost deriving DecidableEq
inductive Does | sale | leaves | kept deriving DecidableEq

/-- `labels.ts`, `OUT`. -/
def does : Country → Gone → Option Does
  | .uk, .gift => some .sale | .uk, .giftFamily => some .sale | .uk, .giftSpouse => some .leaves | .uk, .donated => some .leaves
  | .uk, .stolen => some .kept | .uk, .lost => some .kept
  | .us, .given => some .leaves | .us, .donated => some .leaves | .us, .stolen => some .kept | .us, .lost => some .kept
  | .jp, .given => some .sale | .jp, .donated => some .sale
  | .de, .given => some .leaves | .de, .donated => some .leaves
  | .it, .given => some .leaves | .it, .donated => some .leaves | .it, .stolen => some .leaves | .it, .lost => some .leaves
  | _, _ => none

/-- What is used, with or without a value that day (`labelled`): a sale needs one. -/
def used (c : Country) (g : Gone) (priced : Bool) : Option Does :=
  match does c g with
  | some .sale => if priced then some .sale else none
  | x => x

/-- **#62** Coins given away count as a sale only in the UK (a gift to anyone but a husband, wife, civil partner or charity) and
in Japan (any gift, a donation too), and never without a value that day. -/
theorem sale_where (c : Country) (g : Gone) (priced : Bool) (h : used c g priced = some .sale) :
    priced = true ∧ ((c = .uk ∧ (g = .gift ∨ g = .giftFamily)) ∨ (c = .jp ∧ (g = .given ∨ g = .donated))) := by
  cases c <;> cases g <;> cases priced <;> simp_all [used, does]

/-- **#62** Stolen or lost coins are never a sale in any country. -/
theorem never_sold (c : Country) (g : Gone) (hg : g = .stolen ∨ g = .lost) (priced : Bool) : used c g priced ≠ some .sale := by
  rcases hg with rfl | rfl <;> cases c <;> cases priced <;> simp [used, does]

end Kanon.FreeCoins
