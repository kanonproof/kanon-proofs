import KanonProofs.France

/-!
# Coins given away, in Spain and in France (#68)

Which answers count as a sale is #62's. These two countries add a rule of their own (the law read in
`kanon-app/data/official/labels-more.md`, not proved here):

* **Spain** (art. 36 and 33.5.c LIRPF; Tribunal Supremo 1675/2024): a gift counts at its value that day; a gain is taxed, a loss never
  counts, not even against the gain on another gift. The app (`src/lib/report/es.ts`) takes each purchase's coins in the gift on their own,
  oldest first, so a gift of coins some of which gained and some lost counts all of the gain.
* **France** (art. 150 VH bis III-B CGI; BOFiP BOI-RPPM-PVBMC-30-20 § 100): a gift is no cession against payment, so no line and no tax for
  the giver; but the share of the total acquisition price in what was given comes off for every later sale, like a sale's. The app
  (`src/lib/engine/fr.ts`, `FrGift`) takes that share with the same formula as a cession's (l.223 × value ÷ l.212).

Not covered: the coins' value that day, gift tax (the other person's), and in Spain which boxes of the return a gift goes in.
-/

namespace Kanon.GiftsGiven

/-! ### Spain -/

/-- One purchase's coins in a gift: what they were worth that day and what they had cost. -/
structure Part where
  value : ℚ
  cost : ℚ

/-- What a gift adds to the year (`gg`): the gains of its parts, each on its own. -/
def gains : List Part → ℚ
  | [] => 0
  | p :: ps => max (p.value - p.cost) 0 + gains ps

/-- The losses left out (`gl`), which the report says. -/
def lost : List Part → ℚ
  | [] => 0
  | p :: ps => max (p.cost - p.value) 0 + lost ps

def values : List Part → ℚ
  | [] => 0
  | p :: ps => p.value + values ps

def costs : List Part → ℚ
  | [] => 0
  | p :: ps => p.cost + costs ps

/-- **#68 Spain** A gift never lowers the year's result: what it adds is never below 0. (A loss put off earlier under art. 33.5.e can count
when the coins bought back are given away: that is the earlier sale's loss, in `Spain.lean`, not the gift's.) -/
theorem gift_never_lowers (ps : List Part) : 0 ≤ gains ps := by
  induction ps with
  | nil => simp [gains]
  | cons p ps ih => simp only [gains]; have := le_max_right (p.value - p.cost) 0; linarith

/-- **#68 Spain** What counts, less the losses left out and said, is exactly the value given less what it had cost. -/
theorem gains_less_lost (ps : List Part) : gains ps - lost ps = values ps - costs ps := by
  induction ps with
  | nil => simp [gains, lost, values, costs]
  | cons p ps ih =>
    simp only [gains, lost, values, costs]
    rcases le_total p.cost p.value with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith

/-- **#68 Spain** So the gain that counts is never less than the whole gift's own gain or loss. -/
theorem at_least_net (ps : List Part) : values ps - costs ps ≤ gains ps := by
  have h : 0 ≤ lost ps := by
    induction ps with
    | nil => simp [lost]
    | cons p ps ih => simp only [lost]; have := le_max_right (p.cost - p.value) 0; linarith
  linarith [gains_less_lost ps]

/-- **#68 Spain** A gift at a loss, or another gift's loss, takes nothing off a gift's gain: gifts add up each on its own. -/
theorem gifts_apart (ps qs : List Part) : gains (ps ++ qs) = gains ps + gains qs := by
  induction ps with
  | nil => simp [gains]
  | cons p ps ih => simp only [List.cons_append, gains, ih]; ring

/-- **#68 Spain** A gift of coins none of which gained adds nothing. -/
theorem all_at_a_loss (ps : List Part) (h : ∀ p ∈ ps, p.value ≤ p.cost) : gains ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [gains]
    rw [ih (fun q hq => h q (by simp [hq])), max_eq_right (by linarith [h p (by simp)])]; ring

/-! ### France -/

open Kanon.France

/-- A gift of `v` from a portfolio worth `p` just before (none: not known): what `frRun` does to the running totals. The same as a
cession at `v` with no fees and no money on top, but no line comes out of it. -/
def gift (s : State) (v : ℚ) (p : Option ℚ) : State := (step s (.cession ⟨v, 0, 0, p, false⟩)).1

/-- **#68 France** The part of the acquisition price that goes with a gift: what is left before it (l.223), times the gift's value,
over the portfolio's. Later sales find it on l.221. -/
theorem gift_takes (s : State) (v p : ℚ) (hk : s.known = true) (hv : 0 ≤ v) (hp : 0 < p) (hle : v ≤ p) :
    (gift s v (some p)).fractions = s.fractions + net s * v / p ∧ (gift s v (some p)).pta = s.pta ∧
      (gift s v (some p)).soultes = s.soultes ∧ (gift s v (some p)).known = true := by
  have hu : usable ⟨v, 0, 0, some p, false⟩ = some p := by simp [usable, l217, not_le.mpr hp, not_lt.mpr hle]
  rcases hv.eq_or_lt with h0 | h0
  · subst h0; simp [gift, step, hk, hu, exchangeIn, fraction, l217]
  · simp [gift, step, hk, hu, exchangeIn, fraction, l217, h0]

/-- **#68 France** What is left after a gift: the same share less as the portfolio lost. -/
theorem left_after (s : State) (v p : ℚ) (hk : s.known = true) (hv : 0 ≤ v) (hp : 0 < p) (hle : v ≤ p) :
    net (gift s v (some p)) = net s * (1 - v / p) := by
  obtain ⟨h1, h2, h3, _⟩ := gift_takes s v p hk hv hp hle
  have hs : 0 ≤ 1 - v / p := by rw [sub_nonneg, div_le_one hp]; exact hle
  unfold net at *
  rw [h1, h2, h3]
  rcases le_total (s.pta - s.fractions - s.soultes) 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith [show (0 : ℚ) * v / p = 0 by ring])]; ring
  · rw [max_eq_left h]
    have e : s.pta - (s.fractions + (s.pta - s.fractions - s.soultes) * v / p) - s.soultes
        = (s.pta - s.fractions - s.soultes) * (1 - v / p) := by ring
    rw [e, max_eq_left (mul_nonneg h hs)]

/-- **#68 France** Never more goes with a gift than there is, and never less than nothing. -/
theorem between (s : State) (v p : ℚ) (hk : s.known = true) (hv : 0 ≤ v) (hp : 0 < p) (hle : v ≤ p) :
    0 ≤ net (gift s v (some p)) ∧ net (gift s v (some p)) ≤ net s := by
  have hn : 0 ≤ net s := le_max_right _ _
  rw [left_after s v p hk hv hp hle]
  have h1 : 0 ≤ v / p := div_nonneg hv hp.le
  have h2 : v / p ≤ 1 := by rw [div_le_one hp]; exact hle
  constructor <;> nlinarith

/-- **#68 France** Everything given away: nothing of the acquisition price is left. -/
theorem all_given (s : State) (p : ℚ) (hk : s.known = true) (hp : 0 < p) : net (gift s p (some p)) = 0 := by
  rw [left_after s p p hk hp.le hp le_rfl, div_self hp.ne']; ring

/-- **#68 France** A gift changes nothing in a later sale's gain when prices haven't moved: the same sale, with the same fees, from what
is left (worth `p - v`) shows the gain it would have shown before the gift. -/
theorem same_gain (s : State) (v p price fees : ℚ) (hk : s.known = true) (hv : 0 ≤ v) (hp : v < p) :
    gain (net (gift s v (some p))) ⟨price, 0, fees, some (p - v), false⟩ (p - v)
      = gain (net s) ⟨price, 0, fees, some p, false⟩ p := by
  have hp0 : 0 < p := lt_of_le_of_lt hv hp
  rw [left_after s v p hk hv hp0 hp.le]
  unfold gain fraction
  simp only [l217, l218, add_zero]
  split_ifs with h
  · have h1 : p - v ≠ 0 := by linarith
    have h2 : p ≠ 0 := hp0.ne'
    congr 1
    field_simp
  · rfl

/-- **#68 France** A gift whose value, or the portfolio's, isn't known: every sale after it, whatever comes between, has no gain worked
out (not a guess), and nothing is said to be left. -/
theorem unknown_from_then_on (s : State) (v : ℚ) (ops : List Op) :
    (∀ L ∈ (run (gift s v none) ops).1, L.l223 = none ∧ L.l224 = none) ∧ left (run (gift s v none) ops).2 = none := by
  apply unknown_sticks
  unfold gift
  cases h : s.known <;> simp [step, h, usable, exchangeIn]

/-! ### Examples (the app's tests run the same) -/

/-- 10 coins, 4 bought at 100 and 2 of the next at 300, given at 150: 200 counts, 300 is left out. -/
example : gains [⟨600, 400⟩, ⟨300, 600⟩] = 200 ∧ lost [⟨600, 400⟩, ⟨300, 600⟩] = 300 := by norm_num [gains, lost]
/-- BOFiP's own figures (§ 110) with the sale of 450 given away instead: 375 of the 1,000 goes, and all sold later at 1,300 gains 675. -/
example : net (gift (start 1000) 450 (some 1200)) = 625 := by norm_num [gift, step, start, usable, l217, net, exchangeIn, fraction]
example : gain 625 ⟨1300, 0, 0, some 1300, false⟩ 1300 = 675 := by norm_num [gain, fraction, l217, l218]

end Kanon.GiftsGiven
