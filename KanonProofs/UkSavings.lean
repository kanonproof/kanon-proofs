import Mathlib.Tactic

/-!
# UK tax on savings interest (#61)

`kanon-app/src/lib/options/gb-interest.ts`. A year's interest `s` on top of other income `n`, before the Personal Allowance
(GOV.UK, "Tax on savings interest"): the Personal Allowance covers other income first and then interest; the starting rate
for savings takes £5,000 less what other income is above the Personal Allowance, at 0%; the Personal Savings Allowance takes
£1,000 (£500 when any income, the interest included, is in the higher band, none when any is in the additional band), at 0%;
the rest is taxed at the rates of the bands it falls in, as the top slice of income. Money is in whole units, `u` of them to
the pound (100 for pence, or as fine as wanted). The rates are parts of one whole: `b h a` for savings, `b' h' a'` for the
other income; `tax` and `cost` are in those parts.

* **The interest's own tax (`tax`):** the tax up to the top of income less the tax up to where the 0% part ends, nothing cut
  off (`tax_split`); nothing exactly when the interest fits in the three (`tax_zero_iff`); between the basic and the
  additional rate on what doesn't (`tax_between`); exactly the basic rate, the higher rate above £500, or the additional rate
  on all of it, when it lies in one band (`tax_basic`, `tax_higher`, `tax_additional`).
* **What it adds to the whole bill (`cost`, the tax the app counts):** above £100,000 interest also shrinks the Personal
  Allowance, so other income is taxed more. The bill with the interest is the bill without it plus `cost` (`bill_cost`), which
  is the interest's own tax when all income is £100,000 or less (`cost_eq_tax`), and can be more above it (`cost_taper`).
* **No step the wrong way:** more interest never means less tax or a smaller bill (`tax_mono`, `cost_mono`), and more other
  income never less tax on the interest (`tax_mono_other`), through the taper and both steps in the Personal Savings Allowance.

Not here: the order of the Personal Allowance is the one GOV.UK describes, and the one the law requires from 2027/28 for income
such as salary and pension; for 2026/27, and between rent and interest, the law uses the order that gives the lowest tax.
-/

namespace Kanon.UkSavings

/-- The Personal Allowance: £12,570, less £1 for each whole £2 of income over £100,000. -/
def allowance (u inc : Nat) : Nat := 12570 * u - (inc - 100000 * u) / (2 * u) * u

/-- Other income left to tax after the Personal Allowance. -/
def other (u n s : Nat) : Nat := n - allowance u (n + s)

/-- Interest left to tax after what other income leaves of the Personal Allowance. -/
def savings (u n s : Nat) : Nat := s - (allowance u (n + s) - n)

/-- All the taxable income. -/
def top (u n s : Nat) : Nat := other u n s + savings u n s

/-- The Personal Savings Allowance, by the highest band any income is in. -/
def psa (u t : Nat) : Nat := if t > 125140 * u then 0 else if t > 37700 * u then 500 * u else 1000 * u

/-- Interest taxed at 0% by the starting rate for savings. -/
def starting (u n s : Nat) : Nat := min (savings u n s) (5000 * u - other u n s)

/-- Interest taxed at 0% by the Personal Savings Allowance. -/
def personal (u n s : Nat) : Nat := min (savings u n s - starting u n s) (psa u (top u n s))

/-- The tax on the first `x` of taxable income: `b` to £37,700, `h` to £125,140, `a` above. -/
def upTo (u b h a x : Nat) : Nat :=
  min x (37700 * u) * b + (min x (125140 * u) - 37700 * u) * h + (x - 125140 * u) * a

/-- The tax on the interest: from where the 0% part ends to the top. -/
def tax (u b h a n s : Nat) : Nat :=
  upTo u b h a (top u n s) - upTo u b h a (other u n s + starting u n s + personal u n s)

theorem upTo_eq (u b h a x : Nat) (hbh : b ≤ h) (hha : h ≤ a) :
    upTo u b h a x = x * b + (x - 37700 * u) * (h - b) + (x - 125140 * u) * (a - h) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hbh
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hha
  have e1 : b + p - b = p := by omega
  have e2 : b + p + q - (b + p) = q := by omega
  rw [upTo, e1, e2]
  rcases Nat.le_total x (37700 * u) with h1 | h1
  · have h2 : x ≤ 125140 * u := by omega
    rw [Nat.min_eq_left h1, Nat.min_eq_left h2, Nat.sub_eq_zero_of_le h1, Nat.sub_eq_zero_of_le h2]
    ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    rcases Nat.le_total (37700 * u + d) (125140 * u) with h2 | h2
    · rw [Nat.min_eq_right h1, Nat.min_eq_left h2, Nat.sub_eq_zero_of_le h2, Nat.add_sub_cancel_left]
      ring
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h2
      rw [Nat.min_eq_right h1, Nat.min_eq_right h2, Nat.add_sub_cancel_left, he, Nat.add_sub_cancel_left]
      have hd : d = 87440 * u + e := by omega
      have h3 : 125140 * u - 37700 * u = 87440 * u := by omega
      rw [h3, hd]
      ring

/-- The bands' tax grows at least as fast higher up: a slice of the same or a bigger size costs at least as much there. -/
theorem upTo_convex (u b h a : Nat) (hbh : b ≤ h) (hha : h ≤ a) {x x' y y' : Nat} (hx : x ≤ x') (hxy : x ≤ y)
    (hd : x' - x ≤ y' - y) (hy : y ≤ y') :
    upTo u b h a x' + upTo u b h a y ≤ upTo u b h a y' + upTo u b h a x := by
  rw [upTo_eq u b h a x' hbh hha, upTo_eq u b h a y hbh hha, upTo_eq u b h a y' hbh hha, upTo_eq u b h a x hbh hha]
  have k0 : x' + y ≤ y' + x := by omega
  have k1 : (x' - 37700 * u) + (y - 37700 * u) ≤ (y' - 37700 * u) + (x - 37700 * u) := by omega
  have k2 : (x' - 125140 * u) + (y - 125140 * u) ≤ (y' - 125140 * u) + (x - 125140 * u) := by omega
  have m0 := Nat.mul_le_mul_right b k0
  have m1 := Nat.mul_le_mul_right (h - b) k1
  have m2 := Nat.mul_le_mul_right (a - h) k2
  rw [Nat.add_mul, Nat.add_mul] at m0 m1 m2
  omega

theorem upTo_mono (u b h a : Nat) (hbh : b ≤ h) (hha : h ≤ a) {x y : Nat} (hxy : x ≤ y) :
    upTo u b h a x ≤ upTo u b h a y := by
  rw [upTo_eq u b h a x hbh hha, upTo_eq u b h a y hbh hha]
  have m0 := Nat.mul_le_mul_right b hxy
  have m1 := Nat.mul_le_mul_right (h - b) (Nat.sub_le_sub_right hxy (37700 * u))
  have m2 := Nat.mul_le_mul_right (a - h) (Nat.sub_le_sub_right hxy (125140 * u))
  omega

/-- All taxable income is income less the Personal Allowance: the allowance is used once, on other income and then on interest. -/
theorem top_eq (u n s : Nat) : top u n s = n + s - allowance u (n + s) := by
  unfold top other savings
  omega

/-- Where the 0% part ends: the starting rate reaches to £5,000, or other income is past it, and then the Personal Savings Allowance. -/
theorem free_eq (u n s : Nat) :
    other u n s + starting u n s + personal u n s = min (top u n s) (max (other u n s) (5000 * u) + psa u (top u n s)) := by
  unfold personal starting
  generalize psa u (top u n s) = p
  unfold top
  omega

/-- **#61, nothing due:** interest within the Personal Allowance left over, the starting rate and the Personal Savings Allowance. -/
theorem tax_zero (u b h a n s : Nat)
    (hs : s ≤ (allowance u (n + s) - n) + (5000 * u - other u n s) + psa u (top u n s)) : tax u b h a n s = 0 := by
  have hf := free_eq u n s
  have ht : top u n s ≤ max (other u n s) (5000 * u) + psa u (top u n s) := by
    generalize psa u (top u n s) = p at hs ⊢
    unfold top savings
    omega
  rw [Nat.min_eq_left ht] at hf
  rw [tax, hf]
  omega

/-- **#61, a cap:** the interest's own tax is never more than the additional rate on it. -/
theorem tax_le (u b h a n s : Nat) (hbh : b ≤ h) (hha : h ≤ a) : tax u b h a n s ≤ s * a := by
  have hle : other u n s ≤ other u n s + starting u n s + personal u n s := by omega
  have m := upTo_mono u b h a hbh hha hle
  have hsv : savings u n s ≤ s := by unfold savings; omega
  have key : upTo u b h a (top u n s) ≤ upTo u b h a (other u n s) + savings u n s * a := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hbh
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hha
    rw [upTo_eq u _ _ _ _ (by omega) (by omega), upTo_eq u _ _ _ _ (by omega) (by omega)]
    have e1 : b + p - b = p := by omega
    have e2 : b + p + q - (b + p) = q := by omega
    rw [e1, e2, top]
    generalize other u n s = o
    generalize savings u n s = v
    have k1 : o + v - 37700 * u ≤ (o - 37700 * u) + v := by omega
    have k2 : o + v - 125140 * u ≤ (o - 125140 * u) + v := by omega
    have m1 := Nat.mul_le_mul_right p k1
    have m2 := Nat.mul_le_mul_right q k2
    have e : v * (b + p + q) = v * b + v * p + v * q := by ring
    rw [Nat.add_mul] at m1 m2
    rw [e, Nat.add_mul]
    omega
  have := Nat.mul_le_mul_right a hsv
  unfold tax
  omega

theorem allowance_anti (u : Nat) {x y : Nat} (hxy : x ≤ y) : allowance u y ≤ allowance u x := by
  unfold allowance
  have := Nat.mul_le_mul_right u (Nat.div_le_div_right (c := 2 * u) (Nat.sub_le_sub_right hxy (100000 * u)))
  omega

/-- **#61, the Personal Allowance:** all £12,570 up to £100,000 of income. -/
theorem allowance_full (u inc : Nat) (hi : inc ≤ 100000 * u) : allowance u inc = 12570 * u := by
  unfold allowance
  rw [Nat.sub_eq_zero_of_le hi]
  simp

/-- **#61, the taper:** £1 less for each whole £2 over £100,000, an odd £1 or pence not counted, down to nothing. -/
theorem allowance_taper (u k r : Nat) (hr : r < 2 * u) :
    allowance u (100000 * u + k * (2 * u) + r) = (12570 - k) * u := by
  unfold allowance
  have e : 100000 * u + k * (2 * u) + r - 100000 * u = r + k * (2 * u) := by omega
  rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add, Nat.sub_mul]

theorem psa_anti (u : Nat) {x y : Nat} (hxy : x ≤ y) : psa u y ≤ psa u x := by
  unfold psa
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- **#61, no step the wrong way:** more interest never means less tax on it. -/
theorem tax_mono (u b h a n : Nat) (hbh : b ≤ h) (hha : h ≤ a) {s s' : Nat} (hs : s ≤ s') :
    tax u b h a n s ≤ tax u b h a n s' := by
  have hA := allowance_anti u (show n + s ≤ n + s' by omega)
  have t1 := top_eq u n s
  have t2 := top_eq u n s'
  have htop : top u n s ≤ top u n s' := by omega
  have hp := psa_anti u htop
  have f1 := free_eq u n s
  have f2 := free_eq u n s'
  have ho : other u n s' - other u n s ≤ top u n s' - top u n s := by
    unfold other at *
    omega
  have ho' : other u n s ≤ other u n s' := by
    unfold other
    omega
  unfold tax
  rw [f1, f2]
  generalize psa u (top u n s) = p at *
  generalize psa u (top u n s') = p' at *
  generalize top u n s = t at *
  generalize top u n s' = t' at *
  generalize other u n s = o at *
  generalize other u n s' = o' at *
  rcases Nat.le_total (min t (max o (5000 * u) + p)) (min t' (max o' (5000 * u) + p')) with hl | hl
  · have hc := upTo_convex u b h a hbh hha hl (Nat.min_le_left t _) (y' := t') (by omega) htop
    have m1 := upTo_mono u b h a hbh hha (Nat.min_le_left t (max o (5000 * u) + p))
    omega
  · have m1 := upTo_mono u b h a hbh hha hl
    have m2 := upTo_mono u b h a hbh hha htop
    omega

/-- As `upTo_mono`, for any rates. -/
theorem upTo_mono_any (u b h a : Nat) {x y : Nat} (hxy : x ≤ y) : upTo u b h a x ≤ upTo u b h a y := by
  unfold upTo
  have m0 := Nat.mul_le_mul_right b (show min x (37700 * u) ≤ min y (37700 * u) by omega)
  have m1 := Nat.mul_le_mul_right h (show min x (125140 * u) - 37700 * u ≤ min y (125140 * u) - 37700 * u by omega)
  have m2 := Nat.mul_le_mul_right a (Nat.sub_le_sub_right hxy (125140 * u))
  omega

/-- **#61, the slice:** the tax on what lies under the interest and its 0% part, and the tax on the interest, are together the tax
up to the top: the subtraction in `tax` never cuts anything off, whatever the rates. -/
theorem tax_split (u b h a n s : Nat) :
    upTo u b h a (other u n s + starting u n s + personal u n s) + tax u b h a n s = upTo u b h a (top u n s) := by
  have hf := free_eq u n s
  have := upTo_mono_any u b h a (show other u n s + starting u n s + personal u n s ≤ top u n s by omega)
  unfold tax
  omega

/-- The interest that is taxed at nothing: what other income leaves of the Personal Allowance, the starting rate and the Personal
Savings Allowance. -/
def covered (u n s : Nat) : Nat := (allowance u (n + s) - n) + (5000 * u - other u n s) + psa u (top u n s)

/-- What is left to tax is the interest above `covered`. -/
theorem taxed_eq (u n s : Nat) :
    top u n s - (other u n s + starting u n s + personal u n s) = s - covered u n s := by
  unfold covered personal starting
  generalize psa u (top u n s) = p
  unfold top savings
  omega

/-- **#61, between the rates:** what the three don't cover is taxed at no less than the basic and no more than the additional rate. -/
theorem tax_between (u b h a n s : Nat) (hbh : b ≤ h) (hha : h ≤ a) :
    (s - covered u n s) * b ≤ tax u b h a n s ∧ tax u b h a n s ≤ (s - covered u n s) * a := by
  have hf := free_eq u n s
  have hs := tax_split u b h a n s
  rw [← taxed_eq]
  have hle : other u n s + starting u n s + personal u n s ≤ top u n s := by omega
  generalize other u n s + starting u n s + personal u n s = f at *
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd] at hs ⊢
  rw [Nat.add_sub_cancel_left]
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hbh
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hha
  rw [upTo_eq u _ _ _ _ (by omega) (by omega), upTo_eq u _ _ _ _ (by omega) (by omega)] at hs
  have e1 : b + p - b = p := by omega
  have e2 : b + p + q - (b + p) = q := by omega
  rw [e1, e2] at hs
  have k1 : f + d - 37700 * u ≤ (f - 37700 * u) + d := by omega
  have k2 : f + d - 125140 * u ≤ (f - 125140 * u) + d := by omega
  have l1 : f - 37700 * u ≤ f + d - 37700 * u := by omega
  have l2 : f - 125140 * u ≤ f + d - 125140 * u := by omega
  have m1 := Nat.mul_le_mul_right p k1
  have m2 := Nat.mul_le_mul_right q k2
  have n1 := Nat.mul_le_mul_right p l1
  have n2 := Nat.mul_le_mul_right q l2
  have e : d * (b + p + q) = d * b + d * p + d * q := by ring
  rw [Nat.add_mul] at m1 m2
  rw [Nat.add_mul f d b] at hs
  rw [e]
  omega

/-- **#61, exactly when nothing is due** on the interest. -/
theorem tax_zero_iff (u b h a n s : Nat) (hb : 0 < b) (hbh : b ≤ h) (hha : h ≤ a) :
    tax u b h a n s = 0 ↔ s ≤ covered u n s := by
  have ⟨lo, _⟩ := tax_between u b h a n s hbh hha
  constructor
  · intro h0
    rw [h0] at lo
    by_contra hc
    have : 0 < (s - covered u n s) * b := Nat.mul_pos (by omega) hb
    omega
  · exact tax_zero u b h a n s

/-- **#61, all income in the basic band:** exactly the basic rate on what is above the Personal Allowance left over, the starting rate
and £1,000. -/
theorem tax_basic (u b h a n s : Nat) (ht : top u n s ≤ 37700 * u) :
    tax u b h a n s = (s - ((allowance u (n + s) - n) + (5000 * u - other u n s) + 1000 * u)) * b := by
  have hp : psa u (top u n s) = 1000 * u := by unfold psa; split <;> (try split) <;> omega
  have hq := taxed_eq u n s
  unfold covered at hq
  rw [hp] at hq
  rw [← hq]
  have hf := free_eq u n s
  have hs := tax_split u b h a n s
  have hle : other u n s + starting u n s + personal u n s ≤ top u n s := by omega
  generalize other u n s + starting u n s + personal u n s = f at *
  unfold upTo at hs
  rw [Nat.min_eq_left ht, Nat.min_eq_left (show f ≤ 37700 * u by omega)] at hs
  have z1 : min f (125140 * u) - 37700 * u = 0 := by omega
  have z2 : min (top u n s) (125140 * u) - 37700 * u = 0 := by omega
  have z3 : f - 125140 * u = 0 := by omega
  have z4 : top u n s - 125140 * u = 0 := by omega
  rw [z1, z2, z3, z4] at hs
  rw [Nat.sub_mul]
  omega

/-- **#61, all that is taxed in the higher band:** exactly the higher rate on what is above £500 (from £37,200 of other income
after the Personal Allowance, the £500 reaches the higher band or covers all the interest). -/
theorem tax_higher (u b h a n s : Nat) (ho : 37200 * u ≤ other u n s) (ht : top u n s ≤ 125140 * u) :
    tax u b h a n s = (s - 500 * u) * h := by
  have hA : allowance u (n + s) ≤ 12570 * u := by unfold allowance; omega
  have hsv : savings u n s = s := by unfold savings other at *; omega
  have htop : top u n s = other u n s + s := by unfold top; omega
  rcases Nat.lt_or_ge (37700 * u) (top u n s) with hb | hb
  · have hp : psa u (top u n s) = 500 * u := by rw [psa, if_neg (by omega), if_pos hb]
    have hf := free_eq u n s
    have hs := tax_split u b h a n s
    rw [hp] at hf
    have hdiff : top u n s - (other u n s + starting u n s + personal u n s) = s - 500 * u := by omega
    rw [← hdiff]
    have hge : 37700 * u ≤ other u n s + starting u n s + personal u n s := by omega
    have hle : other u n s + starting u n s + personal u n s ≤ top u n s := by omega
    generalize other u n s + starting u n s + personal u n s = f at *
    unfold upTo at hs
    rw [Nat.min_eq_right hge, Nat.min_eq_right (show 37700 * u ≤ top u n s by omega), Nat.min_eq_left ht,
      Nat.min_eq_left (show f ≤ 125140 * u by omega), Nat.sub_eq_zero_of_le ht, Nat.sub_eq_zero_of_le (show f ≤ 125140 * u by omega)] at hs
    have : (top u n s - f) * h = (top u n s - 37700 * u) * h - (f - 37700 * u) * h := by
      rw [← Nat.sub_mul]; congr 1; omega
    rw [this]
    omega
  · have hp : psa u (top u n s) = 1000 * u := by rw [psa, if_neg (by omega), if_neg (by omega)]
    rw [tax_zero u b h a n s (by rw [hp]; omega), Nat.sub_eq_zero_of_le (show s ≤ 500 * u by omega), Nat.zero_mul]

/-- **#61, all the interest in the additional band:** exactly the additional rate on all of it. -/
theorem tax_additional (u b h a n s : Nat) (ho : 125140 * u ≤ other u n s) : tax u b h a n s = s * a := by
  have hA : allowance u (n + s) ≤ 12570 * u := by unfold allowance; omega
  have hsv : savings u n s = s := by unfold savings other at *; omega
  have hf := free_eq u n s
  have hs := tax_split u b h a n s
  have htop : top u n s = other u n s + s := by unfold top; omega
  have hfo : s = 0 ∨ other u n s + starting u n s + personal u n s = other u n s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · exact Or.inl h0
    · right
      have hp : psa u (top u n s) = 0 := by unfold psa; split <;> omega
      unfold personal starting
      rw [hp]; omega
  rcases hfo with h0 | hfo
  · subst h0
    have := tax_zero u b h a n 0 (Nat.zero_le _)
    rw [this]; omega
  · rw [hfo, htop] at hs
    unfold upTo at hs
    generalize other u n s = o at *
    rw [Nat.min_eq_right (show 37700 * u ≤ o by omega), Nat.min_eq_right (show 125140 * u ≤ o by omega),
      Nat.min_eq_right (show 37700 * u ≤ o + s by omega), Nat.min_eq_right (show 125140 * u ≤ o + s by omega)] at hs
    have : o + s - 125140 * u = (o - 125140 * u) + s := by omega
    rw [this, Nat.add_mul] at hs
    omega

/-- **#61:** more other income never lowers the tax on the interest. -/
theorem tax_mono_other (u b h a s : Nat) (hbh : b ≤ h) (hha : h ≤ a) {n n' : Nat} (hn : n ≤ n') :
    tax u b h a n s ≤ tax u b h a n' s := by
  have hA := allowance_anti u (show n + s ≤ n' + s by omega)
  have t1 := top_eq u n s
  have t2 := top_eq u n' s
  have htop : top u n s ≤ top u n' s := by omega
  have hp := psa_anti u htop
  have f1 := free_eq u n s
  have f2 := free_eq u n' s
  have ho : other u n' s - other u n s ≤ top u n' s - top u n s := by
    unfold other at *
    omega
  have ho' : other u n s ≤ other u n' s := by
    unfold other
    omega
  unfold tax
  rw [f1, f2]
  generalize psa u (top u n s) = p at *
  generalize psa u (top u n' s) = p' at *
  generalize top u n s = t at *
  generalize top u n' s = t' at *
  generalize other u n s = o at *
  generalize other u n' s = o' at *
  rcases Nat.le_total (min t (max o (5000 * u) + p)) (min t' (max o' (5000 * u) + p')) with hl | hl
  · have hc := upTo_convex u b h a hbh hha hl (Nat.min_le_left t _) (y' := t') (by omega) htop
    have m1 := upTo_mono u b h a hbh hha (Nat.min_le_left t (max o (5000 * u) + p))
    omega
  · have m1 := upTo_mono u b h a hbh hha hl
    have m2 := upTo_mono u b h a hbh hha htop
    omega

/-- The whole Income Tax bill: other income at its own rates (`b' h' a'`), then the interest. -/
def bill (u b' h' a' b h a n s : Nat) : Nat := upTo u b' h' a' (other u n s) + tax u b h a n s

/-- What the interest adds to the whole bill: its own tax, and, above £100,000 of income, the tax on the other income that the
smaller Personal Allowance no longer covers. This is the tax the app counts. -/
def cost (u b' h' a' b h a n s : Nat) : Nat :=
  upTo u b' h' a' (other u n s) - upTo u b' h' a' (other u n 0) + tax u b h a n s

theorem other_mono (u n : Nat) {s s' : Nat} (hs : s ≤ s') : other u n s ≤ other u n s' := by
  have := allowance_anti u (show n + s ≤ n + s' by omega)
  unfold other
  omega

/-- **#61, the whole bill:** the bill with the interest is the bill without it plus `cost`, whatever the rates. -/
theorem bill_cost (u b' h' a' b h a n s : Nat) :
    bill u b' h' a' b h a n s = bill u b' h' a' b h a n 0 + cost u b' h' a' b h a n s := by
  have h0 := tax_zero u b h a n 0 (Nat.zero_le _)
  have := upTo_mono_any u b' h' a' (other_mono u n (Nat.zero_le s))
  unfold bill cost
  omega

/-- **#61:** more interest never makes the bill smaller. -/
theorem cost_mono (u b' h' a' b h a n : Nat) (hbh : b ≤ h) (hha : h ≤ a) {s s' : Nat} (hs : s ≤ s') :
    cost u b' h' a' b h a n s ≤ cost u b' h' a' b h a n s' := by
  have h1 := tax_mono u b h a n hbh hha hs
  have h2 := upTo_mono_any u b' h' a' (other_mono u n hs)
  unfold cost
  omega

/-- **#61, up to £100,000 of income in all:** the interest adds exactly its own tax. -/
theorem cost_eq_tax (u b' h' a' b h a n s : Nat) (hi : n + s ≤ 100000 * u) :
    cost u b' h' a' b h a n s = tax u b h a n s := by
  have ho : other u n s = other u n 0 := by
    unfold other allowance
    rw [Nat.sub_eq_zero_of_le hi, Nat.sub_eq_zero_of_le (show n + 0 ≤ 100000 * u by omega)]
  unfold cost
  rw [ho]
  omega

/-- Above it, more: £450 of interest on £110,000 is inside the Personal Savings Allowance, and still adds £90 to the bill
(£225 less Personal Allowance, at 40%). -/
theorem cost_taper : tax 1 24 44 49 110000 450 = 0 ∧ cost 1 20 40 45 24 44 49 110000 450 = 9000 := by
  decide +kernel

/-- At the band's edge the Personal Savings Allowance halves: £1,000 of interest on £49,270 is taxed at nothing, £1,001 at £100.40. -/
theorem tax_edge : tax 1 20 40 45 49270 1000 = 0 ∧ tax 1 20 40 45 49270 1001 = 10040 := by decide +kernel

/-- At the additional band's edge it goes, whether other income or the interest gets there: £500 of interest on £124,640 is taxed
at nothing, £501 at £200.45. -/
theorem tax_edge_top : tax 1 20 40 45 124640 500 = 0 ∧ tax 1 20 40 45 124640 501 = 20045 := by decide +kernel

end Kanon.UkSavings
