import Mathlib.Tactic

/-!
# UK tax on savings interest (#61)

`kanon-app/src/lib/options/gb-interest.ts`. A year's interest `s` on top of other taxable income `n` (GOV.UK, "Tax on
savings interest"): the Personal Allowance covers other income first and then interest; the starting rate for savings
takes £5,000 less what other income is above the Personal Allowance, at 0%; the Personal Savings Allowance takes £1,000
(£500 when any income is in the higher band, none when any is in the additional band), at 0%; the rest is taxed at the
rates of the bands it falls in, as the top slice of income. Money is in whole units, `u` of them to the pound (100 for
pence, or as fine as wanted). The rates are parts of one whole, `b ≤ h ≤ a`, and `tax` is in those parts.

* **`tax_zero`:** interest that fits in the Personal Allowance left over, the starting rate and the Personal Savings
  Allowance pays nothing.
* **`tax_le`:** the tax is never more than the additional rate on the interest itself.
* **`tax_mono`:** more interest never means less tax, through the Personal Allowance's taper above £100,000 and the two
  steps down in the Personal Savings Allowance.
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

/-- **#61, a cap:** never more than the additional rate on the interest. -/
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

theorem psa_anti (u : Nat) {x y : Nat} (hxy : x ≤ y) : psa u y ≤ psa u x := by
  unfold psa
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- **#61, no cliff the wrong way:** more interest never means less tax. -/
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

end Kanon.UkSavings
