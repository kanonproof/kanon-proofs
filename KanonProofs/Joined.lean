import Mathlib.Tactic

/-!
# Rows the person joins into one trade, or splits into parts (#59)

`kanon-app/src/lib/money-map/join.ts` and `edits.ts`. Times are whole milliseconds. A joined trade has two moments: the
coins given all go when the last of them left (`last`), and the coins got all come when the first of them arrived
(`first`). Coins got a little before the last one given (a service that pays before the block, a block's own clock) are
allowed only within `W` (two hours) and one tax day: then the coins given count at the moment those came.

* The coins given never count after the coins got for them.
* Coins got in their turn (after those given): both sides count at their real moments.
* The moment the coins given count at is never after the last of them left, nor more than `W` before it, and always on that
  same tax day.
* A split: the parts' amounts add up to the row, and a value given for the whole row is shared by amount exactly, in the
  currency it was typed in, unless a part has a value of its own.
-/

namespace Kanon.Joined

/-- When the coins given count (`joinTimes`, `gave`). -/
def gave (last first : ℤ) : ℤ := if first < last then first else last

/-- Whether coins got at `first` can be for coins whose last left at `last` (`joinFault`, "first"). `day` is a moment's tax day. -/
def fits (W : ℤ) (day : ℤ → ℤ) (last first : ℤ) : Prop := last ≤ first ∨ (last - W ≤ first ∧ day first = day last)

/-- **#59** The coins given never count after the coins got. -/
theorem given_not_after_got (last first : ℤ) : gave last first ≤ first := by
  unfold gave; split_ifs <;> omega

/-- **#59** Coins got in their turn: the coins given count when the last of them left. -/
theorem in_turn (last first : ℤ) (h : last ≤ first) : gave last first = last := by
  unfold gave; rw [if_neg (by omega)]

/-- **#59** The moment the coins given count is never after the last of them left, nor more than `W` before it. Coins given
earlier that day count later than they left, on the same tax day (`same_tax_day`). -/
theorem moved_little (W : ℤ) (day : ℤ → ℤ) (last first : ℤ) (hW : 0 ≤ W) (h : fits W day last first) :
    gave last first ≤ last ∧ last - W ≤ gave last first := by
  unfold gave; unfold fits at h; split_ifs <;> constructor <;> omega

/-- **#59** The sale is always on the tax day the last coin given left: never in another day's, or another year's, figures. -/
theorem same_tax_day (W : ℤ) (day : ℤ → ℤ) (last first : ℤ) (h : fits W day last first) :
    day (gave last first) = day last := by
  unfold gave; unfold fits at h; split_ifs with c
  · rcases h with h | h
    · omega
    · exact h.2
  · rfl

/-- **#59** Coins given on one tax day (`joinFault`, "given"): each of them counts on the day it really left. -/
theorem each_on_its_day (W : ℤ) (day : ℤ → ℤ) (last first t : ℤ) (h : fits W day last first) (ht : day t = day last) :
    day (gave last first) = day t := by rw [same_tax_day W day last first h, ht]

/-- The share of a value given for a whole row that a part of `q` coins carries (`edits.ts`, `editedPrice` with `of`). -/
def share (value whole q : ℚ) : ℚ := value * q / whole

/-- **#59** A row split into parts that add up to it: a value given for the whole is shared out exactly (when no part has a
value of its own). -/
theorem split_value (value whole : ℚ) (parts : List ℚ) (hw : whole ≠ 0) (h : parts.sum = whole) :
    (parts.map (share value whole)).sum = value := by
  have key : ∀ l : List ℚ, (l.map (share value whole)).sum = value * l.sum / whole := by
    intro l; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, share]; ring
  rw [key, h]; field_simp

/-- What the page puts in the last part's box: the whole less the parts typed (`restOf`). -/
def rest (whole : ℚ) (typed : List ℚ) : ℚ := whole - typed.sum

/-- **#59** With the last part filled in by the page, the parts always add up to the row. -/
theorem rest_adds_up (whole : ℚ) (typed : List ℚ) : (typed ++ [rest whole typed]).sum = whole := by
  simp [rest]

end Kanon.Joined
