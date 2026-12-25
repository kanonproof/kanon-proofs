import Mathlib.Tactic

/-!
# Coins that came for nothing (#62)

A gift, an airdrop asked for nothing in return, coins mined, a new coin from a fork: the person says which
(`kanon-app/src/lib/money-map/labels.ts`, `IN` and `labelled`), and each country's law decides whether they are income that
day, what they cost, and since when they count as held. The law itself is read in `kanon-app/data/official/labels-more.md`
and `gifts-losses.md` (Canada's in `canada.md`, Australia's in `australia.md`), not proved here. `other` is a country the app has no rules for. The US rule for a gift from anyone but a husband or wife is #58's (`Gifts.lean`).
In Brazil `giver` is the value in the gift's papers; in India `spouse` stands for a gift from any relative, or from others when all of the
year's come to ₹50,000 or less, and `gifted` for one above that.

* **Income (`at_income`):** coins that count as income count at their value the day they came, and that is then their cost.
* **Counted once (`once`):** that income and the gain on a later sale add up to what the sale brought in, no more and no less.
  How much of the two is taxed is each country's rule (Germany's gain is tax-free after a year), and not said here.
* **Careful (`zero_most`):** where no cost is known, 0 gives the biggest gain any cost could.
* **Only with what the law needs (`needs_value`, `needs_giver`, `not_after`), and then always (`is_used`):** a gift never at a
  value or a giver's cost that isn't known, nothing from a day after the coins came. Income in a coin with no price counts at 0 (`no_price`).
* **Held since (`held_from`):** the giver's day where the law takes it and it is known, else the day the coins came.
* **A fork in the UK and Germany isn't covered (`fork_where`):** there the old coins' cost has to be split between old and new, which the app
  doesn't do, so it doesn't offer the answer. In Canada neither an airdrop nor a fork is an answer: the CRA says nothing of them. The same in Brazil, India
  and Nigeria, mining too; in Thailand only coins given away in a promotion are one.
* **Australia's airdrop (`free_coins`, `at_value`):** the one case of coins that came for nothing, aren't income and still have a cost: their
  value that day (the ATO's draft ruling TR 2026/D1).
* **Coins that went out (`does`):** which of the answers the app offers count as a sale, per country, and that a sale always has a value; and that coins lost
  or stolen are a loss of what they cost in Australia and South Africa only (`loss_iff`, `loss_is_cost`).
-/

namespace Kanon.FreeCoins

/-- `other`: a country the app has no rules for. Its report works out no tax; the answer says what the coins were. -/
inductive Country | uk | us | jp | de | it | es | fr | ca | au | za | br | ind | ng | th | other deriving DecidableEq
inductive Free | gifted | spouse | airdrop | mined | fork deriving DecidableEq
/-- `labels.ts`, `InTax`. -/
inductive Tax | income | value | zero | giver | giverDated | irsGift deriving DecidableEq

/-- `labels.ts`, `IN`. `none`: the answer isn't offered there, and one saved elsewhere isn't used. -/
def rule : Country → Free → Option Tax
  | .uk, .gifted => some .value | .uk, .spouse => some .giver | .uk, .airdrop => some .zero | .uk, .mined => some .income
  | .us, .gifted => some .irsGift | .us, .spouse => some .giverDated | .us, .airdrop => some .income | .us, .mined => some .income | .us, .fork => some .income
  | .jp, .gifted => some .value | .jp, .airdrop => some .income | .jp, .mined => some .income | .jp, .fork => some .zero
  | .de, .gifted => some .giverDated | .de, .airdrop => some .zero | .de, .mined => some .income
  | .it, .gifted => some .giver | .es, .gifted => some .value | .fr, .gifted => some .value
  | .ca, .gifted => some .value | .ca, .spouse => some .giver | .ca, .mined => some .income
  | .au, .gifted => some .value | .au, .airdrop => some .value | .au, .fork => some .zero
  | .za, .gifted => some .value | .za, .spouse => some .giver | .za, .airdrop => some .zero | .za, .mined => some .income | .za, .fork => some .zero
  | .br, .gifted => some .giver | .ind, .gifted => some .value | .ind, .spouse => some .giver | .ng, .gifted => some .giver | .th, .airdrop => some .income
  | .other, .gifted => some .value | .other, .airdrop => some .income | .other, .mined => some .income | .other, .fork => some .zero
  | _, _ => none

/-- How the coins are booked: the income of the day they came, their cost, and the day they count as held from. -/
structure Booked where
  income : ℚ
  cost : ℚ
  since : ℕ

/-- `labelled`, and what the money map makes of it. `value`: what the coins were worth the day they came (`day`), where known;
`paid`: what the giver paid; `bought`: the day the giver bought them. Coins with no price that count as income count at 0. -/
def book (t : Tax) (value paid : Option ℚ) (bought : Option ℕ) (day : ℕ) : Option Booked :=
  if bought.any (fun b => day < b) then none else
  match t with
  | .income => some ⟨value.getD 0, value.getD 0, day⟩
  | .value => value.map fun v => ⟨0, v, day⟩
  | .zero => some ⟨0, 0, day⟩
  | .giver => paid.map fun c => ⟨0, c, day⟩
  | .giverDated => paid.map fun c => ⟨0, c, bought.getD day⟩
  | .irsGift => none

/-- All that is counted over the coins' life when they are sold for `p`: the income, and the gain (how much of each is taxed is
each country's rule). -/
def counted (b : Booked) (p : ℚ) : ℚ := b.income + (p - b.cost)

/-- **#62** Coins that were income: the income is their value the day they came, and that is their cost. -/
theorem at_income (v : ℚ) (paid : Option ℚ) (bought : Option ℕ) (day : ℕ) (b : Booked)
    (h : book .income (some v) paid bought day = some b) : b.income = v ∧ b.cost = v := by
  unfold book at h
  split at h
  · simp at h
  · simp only [Option.getD_some, Option.some.injEq] at h; subst h; simp

/-- **#62, counted once:** for coins that were income, or that cost nothing, the income of the day they came and the gain of the
day they went add up to exactly what they were sold for. -/
theorem once (t : Tax) (ht : t = .income ∨ t = .zero) (value paid : Option ℚ) (bought : Option ℕ) (day : ℕ)
    (b : Booked) (h : book t value paid bought day = some b) (p : ℚ) : counted b p = p := by
  unfold book at h
  split at h
  · simp at h
  · rcases ht with rfl | rfl <;> simp only [Option.some.injEq] at h <;> subst h <;> simp [counted]

/-- **#62** Coins at their value that day (a gift; in Australia an airdrop): no income is booked (see `gift_not_income` for India), and a sale's gain
is what it brings above that value. -/
theorem at_value (v : ℚ) (paid : Option ℚ) (bought : Option ℕ) (day : ℕ) (b : Booked)
    (h : book .value (some v) paid bought day = some b) (p : ℚ) : b.income = 0 ∧ counted b p = p - v := by
  unfold book at h
  split at h
  · simp at h
  · simp only [Option.map_some, Option.some.injEq] at h; subst h; simp [counted]

/-- **#62** A gift at what the giver paid: no income is booked, and a sale's gain is what it brings above that. -/
theorem at_giver (t : Tax) (ht : t = .giver ∨ t = .giverDated) (c : ℚ) (value : Option ℚ) (bought : Option ℕ) (day : ℕ) (b : Booked)
    (h : book t value (some c) bought day = some b) (p : ℚ) : b.income = 0 ∧ counted b p = p - c := by
  unfold book at h
  split at h
  · simp at h
  · rcases ht with rfl | rfl <;> simp only [Option.map_some, Option.some.injEq] at h <;> subst h <;> simp [counted]

/-- **#62, careful:** a cost of 0 gives a gain at least as big as any cost could. -/
theorem zero_most (value paid : Option ℚ) (bought : Option ℕ) (day : ℕ) (b : Booked)
    (h : book .zero value paid bought day = some b) (p c : ℚ) (hc : 0 ≤ c) : b.income = 0 ∧ p - c ≤ p - b.cost := by
  unfold book at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h; subst h; simp [hc]

/-- **#62** Only a label the law calls income makes income. -/
theorem income_only (t : Tax) (ht : t ≠ .income) (value paid : Option ℚ) (bought : Option ℕ) (day : ℕ) (b : Booked)
    (h : book t value paid bought day = some b) : b.income = 0 := by
  unfold book at h
  split at h
  · simp at h
  · cases t <;> simp at ht h
    · obtain ⟨v, -, rfl⟩ := h; rfl
    · subst h; rfl
    · obtain ⟨v, -, rfl⟩ := h; rfl
    · obtain ⟨v, -, rfl⟩ := h; rfl

/-- **#62** Coins that count at their value aren't used without one. -/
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

/-- **#62** Every answer with what its label needs is used: a gift at its value needs the value, one at the giver's cost needs that
cost, the others nothing; and no day after the coins came (the US gift is #58's). -/
theorem is_used (t : Tax) (ht : t ≠ .irsGift) (value paid : Option ℚ) (hv : t = .value → value.isSome)
    (hp : t = .giver ∨ t = .giverDated → paid.isSome) (bought : Option ℕ) (day : ℕ) (hb : ∀ x ∈ bought, x ≤ day) :
    ∃ b, book t value paid bought day = some b := by
  have : ¬ (bought.any (fun b => day < b) = true) := by
    cases bought with
    | none => simp
    | some x => simpa using hb x rfl
  unfold book
  rw [if_neg this]
  cases t <;> cases value <;> cases paid <;> simp at ht hv hp ⊢

/-- **#62** Income in a coin with no price that day counts at 0, and that is its cost. -/
theorem no_price (paid : Option ℚ) (bought : Option ℕ) (day : ℕ) (b : Booked)
    (h : book .income none paid bought day = some b) : b.income = 0 ∧ b.cost = 0 := by
  unfold book at h
  split at h
  · simp at h
  · simp only [Option.getD_none, Option.some.injEq] at h; subst h; simp

/-- **#62** A fork's new coins are an answer in the US, Japan, Australia and South Africa, and where the app has no rules, only. -/
theorem fork_where (c : Country) : rule c .fork ≠ none ↔ c = .us ∨ c = .jp ∨ c = .au ∨ c = .za ∨ c = .other := by
  cases c <;> simp [rule]

/-- **#62** The day coins count as held from: the giver's, where the law takes it and it is known; else the day they came. -/
theorem held_from (t : Tax) (value paid : Option ℚ) (bought : Option ℕ) (day : ℕ) (b : Booked)
    (h : book t value paid bought day = some b) : b.since = if t = .giverDated then bought.getD day else day := by
  unfold book at h
  split at h
  · simp at h
  · cases t <;> simp at h
    · subst h; simp
    · obtain ⟨v, -, rfl⟩ := h; simp
    · subst h; simp
    · obtain ⟨v, -, rfl⟩ := h; simp
    · obtain ⟨v, -, rfl⟩ := h; simp

/-- **#62** Coins never count as held from a day after they came. -/
theorem not_later (t : Tax) (value paid : Option ℚ) (bought : Option ℕ) (day : ℕ) (b : Booked)
    (h : book t value paid bought day = some b) : b.since ≤ day := by
  have hs := held_from t value paid bought day b h
  have hb : ∀ x ∈ bought, x ≤ day := by
    intro x hx
    obtain rfl : bought = some x := hx
    by_contra hlt
    rw [not_after t value paid x day (by omega)] at h
    simp at h
  rw [hs]
  split
  · cases bought with
    | none => simp
    | some x => simpa using hb x rfl
  · exact le_refl day

/-- **#62** An airdrop, mined coins or a fork's new coin are, in every country that offers the answer, either income that day or
coins that cost nothing, so never a cost without income; but for an airdrop in Australia, which costs its value and isn't income. -/
theorem free_coins (c : Country) (f : Free) (hf : f = .airdrop ∨ f = .fork ∨ f = .mined) (t : Tax) (h : rule c f = some t) :
    t = .income ∨ t = .zero ∨ (c = .au ∧ f = .airdrop ∧ t = .value) := by
  rcases hf with rfl | rfl | rfl <;> cases c <;> simp [rule] at h <;> subst h <;> simp

/-- **#62** A gift received is never booked as income, and never costs nothing by rule. (In India one from someone who isn't a relative, over
₹50,000 in the year, is income by law, the case `.ind, .gifted`: KANON gives its cost, that value, and doesn't work the income out.) -/
theorem gift_not_income (c : Country) (f : Free) (hf : f = .gifted ∨ f = .spouse) (t : Tax) (h : rule c f = some t) :
    t ≠ .income ∧ t ≠ .zero := by
  rcases hf with rfl | rfl <;> cases c <;> simp [rule] at h <;> subst h <;> simp

/-! ## Coins that went out -/

inductive Gone | given | gift | giftFamily | giftSpouse | donated | stolen | lost deriving DecidableEq
/-- `loss`: gone for nothing, so a loss of what they cost. -/
inductive Does | sale | leaves | kept | loss deriving DecidableEq

/-- `labels.ts`, `OUT`. -/
def does : Country → Gone → Option Does
  | .uk, .gift => some .sale | .uk, .giftFamily => some .sale | .uk, .giftSpouse => some .leaves | .uk, .donated => some .leaves
  | .uk, .stolen => some .kept | .uk, .lost => some .kept
  | .us, .given => some .leaves | .us, .donated => some .leaves | .us, .stolen => some .kept | .us, .lost => some .kept
  | .jp, .given => some .sale | .jp, .donated => some .sale
  | .de, .given => some .leaves | .de, .donated => some .leaves
  | .it, .given => some .leaves | .it, .donated => some .leaves | .it, .stolen => some .leaves | .it, .lost => some .leaves
  | .es, .given => some .sale | .es, .donated => some .leaves | .fr, .given => some .leaves | .fr, .donated => some .leaves
  | .ca, .gift => some .sale | .ca, .giftSpouse => some .leaves | .ca, .donated => some .sale
  | .au, .given => some .sale | .au, .donated => some .sale | .au, .stolen => some .loss | .au, .lost => some .loss
  | .za, .gift => some .sale | .za, .giftFamily => some .sale | .za, .giftSpouse => some .leaves | .za, .donated => some .leaves | .za, .stolen => some .loss | .za, .lost => some .loss
  | .br, .given => some .leaves | .br, .donated => some .leaves | .br, .stolen => some .leaves | .br, .lost => some .leaves
  | .ind, .given => some .leaves | .ind, .donated => some .leaves | .ind, .stolen => some .leaves | .ind, .lost => some .leaves
  | .ng, .stolen => some .leaves | .ng, .lost => some .leaves
  | .other, .given => some .leaves | .other, .donated => some .leaves | .other, .stolen => some .leaves | .other, .lost => some .leaves
  | _, _ => none

/-- What is used, with or without a value that day (`labelled`): a sale needs one. -/
def used (c : Country) (g : Gone) (priced : Bool) : Option Does :=
  match does c g with
  | some .sale => if priced then some .sale else none
  | x => x

/-- **#62** Which coins given away count as a sale: in the UK a gift to anyone but a husband, wife, civil partner or charity, in
Japan and Australia any gift and a donation, in Canada a gift to anyone but a spouse or partner and a donation, in South Africa a gift to
anyone but a spouse or a public benefit organisation, in Spain any gift but a donation to a charity (a loss on it doesn't count: #68), each only
with a value that day; and no other answer the app offers in any of the fifteen. (In Nigeria a gift given can count as a disposal by law: the app
doesn't offer that answer there. In France it is no sale, but takes its share of the acquisition price with it: #68.) -/
theorem sale_iff (c : Country) (g : Gone) (priced : Bool) : used c g priced = some .sale ↔
    priced = true ∧ ((c = .uk ∧ (g = .gift ∨ g = .giftFamily)) ∨ ((c = .jp ∨ c = .au) ∧ (g = .given ∨ g = .donated)) ∨ (c = .ca ∧ (g = .gift ∨ g = .donated)) ∨ (c = .za ∧ (g = .gift ∨ g = .giftFamily)) ∨ (c = .es ∧ g = .given)) := by
  cases c <;> cases g <;> cases priced <;> simp [used, does]

/-- **#62** Stolen or lost coins are never a sale in any country. -/
theorem never_sold (c : Country) (g : Gone) (hg : g = .stolen ∨ g = .lost) (priced : Bool) : used c g priced ≠ some .sale := by
  rcases hg with rfl | rfl <;> cases c <;> cases priced <;> simp [used, does]

/-- **#62** Coins gone count as a loss only when stolen or lost, and only in Australia and South Africa; the value that day plays no part. -/
theorem loss_iff (c : Country) (g : Gone) (priced : Bool) : used c g priced = some .loss ↔ (c = .au ∨ c = .za) ∧ (g = .stolen ∨ g = .lost) := by
  cases c <;> cases g <;> cases priced <;> simp [used, does]

/-- What coins gone bring to the year's result: a sale its value (`v`) less their cost (`c`), a loss nothing less their cost; the others nothing.
(In Spain a gift that would show a loss brings nothing: `GiftsGiven.lean`, #68.) -/
def result : Does → ℚ → ℚ → ℚ
  | .sale, v, c => v - c
  | .loss, _, c => 0 - c
  | _, _, _ => 0

/-- **#62** By definition of `result` (`map.ts` books such coins as sold for 0), a loss is what the coins cost; and it is never more than a sale at any value
would leave. -/
theorem loss_is_cost (v c : ℚ) (hv : 0 ≤ v) : result .loss v c = -c ∧ result .loss v c ≤ result .sale v c := by
  constructor <;> simp [result] <;> linarith

end Kanon.FreeCoins
