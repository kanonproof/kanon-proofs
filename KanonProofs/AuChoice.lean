import Mathlib.Tactic

/-!
# Australia: choosing which coins were sold (#67)

Of shares, where records don't show which went, the ATO accepts the person's own selection (Guide to capital gains tax,
"Identifying shares or units sold"), and its Tax Time sheet lets the way differ from sale to sale, if clear and consistent for
that sale. KANON reads coins the same way (its reading: the ATO says nothing of coins here) and keeps one way for each income year (`src/lib/engine/lots.ts`, `AuPicks`, `auOrders`): the oldest coins first, the costliest, the newest, or the
least taxed first. The first three are #36's orders. "Least taxed first" is new: for each sale, the coins that add least to
the year's gain.

What one coin adds (`counted`): all of its gain or loss, but half of a gain when the coins were held for at least 12 months.

Proved here:

* **Least taxed first adds the least.** For one sale at one price, taking lots in order of what a coin of each adds, least
  first, the coins sold add no more in total than any other way of taking the same number of coins from the same lots.
* **The app's list is in that order.** The app doesn't sort by that figure at every sale. It keeps the lots by cost per coin,
  highest first, walks those with the half off and the others apart, merges the two by what the next coin of each adds, and
  puts coins whose cost isn't known last. That list is in the order above, and holds each lot once; so the coins it gives add no
  more than any other choice of as many coins from the same lots.
* **A year's choice is that year's.** A sale from 1 July to 30 June uses the way picked for that income year; with none
  picked, the oldest coins first, whatever was picked for other years.

Not covered here, tested in the app: the 40-digit decimals the app works in; ties between lots that add the same (oldest
first); which day the 12 months are reached (`isLongTerm`, #5). Not claimed: that the least taxed coins give the smallest net
gain for the year or over several years. Losses come off gains with no half first (#64), and cheaper coins left are sold
later: the page shows the year's figure for each way and says so.
-/

namespace Kanon.AuChoice

/-- A lot: how many coins, what each cost, and whether a gain on it is halved (held for at least 12 months on the day). -/
structure Lot where
  qty : ℚ
  unit : ℚ
  half : Bool

/-- What a gain (or a loss, below 0) of `g` adds to the year: half of a gain where the half comes off, all of anything else. -/
def counted (half : Bool) (g : ℚ) : ℚ := if half = true ∧ 0 < g then g / 2 else g

/-- What one coin of a lot adds when sold at `p`. -/
def adds (p : ℚ) (l : Lot) : ℚ := counted l.half (p - l.unit)

/-- What `q` coins taken from the lots in the order given add (the app's sale). -/
def taken (p : ℚ) : List Lot → ℚ → ℚ
  | [], _ => 0
  | l :: ls, q => if q ≤ l.qty then q * adds p l else l.qty * adds p l + taken p ls (q - l.qty)

/-- Any way of taking coins from the lots: how many from each (`t`), never below 0 nor above what the lot holds. -/
def Valid : List (Lot × ℚ) → Prop
  | [] => True
  | (l, t) :: rest => 0 ≤ t ∧ t ≤ l.qty ∧ Valid rest

def count : List (Lot × ℚ) → ℚ
  | [] => 0
  | (_, t) :: rest => t + count rest

/-- What such a way adds to the year. -/
def addsOf (p : ℚ) : List (Lot × ℚ) → ℚ
  | [] => 0
  | (l, t) :: rest => t * adds p l + addsOf p rest

/-- In order of what a coin adds, least first. -/
def LeastFirst (p : ℚ) (ls : List Lot) : Prop := ls.Pairwise (fun a b => adds p a ≤ adds p b)

lemma count_nonneg (sel : List (Lot × ℚ)) (hv : Valid sel) : 0 ≤ count sel := by
  induction sel with
  | nil => simp [count]
  | cons x r ih => obtain ⟨_, t⟩ := x; obtain ⟨h1, _, h3⟩ := hv; simp only [count]; linarith [ih h3]

lemma taken_zero (p : ℚ) (ls : List Lot) (h : ∀ l ∈ ls, 0 ≤ l.qty) : taken p ls 0 = 0 := by
  cases ls with
  | nil => rfl
  | cons l ls => simp [taken, h l (by simp)]

/-- Each further coin taken adds at least the least any coin of the lots adds, as long as the lots hold that many. -/
lemma taken_step (p u : ℚ) (ls : List Lot) (hs : ∀ l ∈ ls, 0 ≤ l.qty) (hu : ∀ l ∈ ls, u ≤ adds p l) :
    ∀ s s', 0 ≤ s' → s' ≤ s → s ≤ (ls.map Lot.qty).sum → taken p ls s' + (s - s') * u ≤ taken p ls s := by
  induction ls with
  | nil => intro s s' h0 h hq; simp at hq; have : s = s' := by linarith
           subst this; simp [taken]
  | cons l ls ih =>
    intro s s' h0 h hq
    have hl := hu l (by simp)
    have hsl := hs l (by simp)
    have ih' := ih (fun x hx => hs x (by simp [hx])) (fun x hx => hu x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons] at hq
    simp only [taken]
    by_cases hA : s ≤ l.qty
    · have hB : s' ≤ l.qty := le_trans h hA
      simp only [hA, hB, if_true]; nlinarith
    · by_cases hB : s' ≤ l.qty
      · simp only [hA, hB, if_true, if_false]
        have := ih' (s - l.qty) 0 le_rfl (by linarith) (by linarith)
        rw [taken_zero p ls (fun x hx => hs x (by simp [hx]))] at this
        nlinarith
      · simp only [hA, hB, if_false]
        have := ih' (s - l.qty) (s' - l.qty) (by linarith) (by linarith) (by linarith)
        linarith

lemma count_le (sel : List (Lot × ℚ)) (hv : Valid sel) : count sel ≤ ((sel.map Prod.fst).map Lot.qty).sum := by
  induction sel with
  | nil => simp [count]
  | cons x r ih => obtain ⟨l, t⟩ := x; obtain ⟨_, h2, h3⟩ := hv; simp only [count, List.map_cons, List.sum_cons]; linarith [ih h3]

lemma valid_qty (sel : List (Lot × ℚ)) (hv : Valid sel) : ∀ l ∈ sel.map Prod.fst, 0 ≤ l.qty := by
  induction sel with
  | nil => simp
  | cons x r ih =>
    obtain ⟨l, t⟩ := x; obtain ⟨h1, h2, h3⟩ := hv
    intro y hy
    simp only [List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · linarith
    · exact ih h3 y hy

/-- **#67 Least taxed first** Taking coins in order of what each adds, least first, the coins sold add no more to the
year than any other way of taking the same number of coins from the same lots. -/
theorem least_first_adds_least (p : ℚ) (sel : List (Lot × ℚ)) (hv : Valid sel) (hh : LeastFirst p (sel.map Prod.fst)) :
    taken p (sel.map Prod.fst) (count sel) ≤ addsOf p sel := by
  induction sel with
  | nil => simp [addsOf, taken]
  | cons x rest ih =>
    have hq := valid_qty _ hv
    obtain ⟨l, t⟩ := x
    obtain ⟨ht0, htq, hv'⟩ := hv
    simp only [List.map_cons] at hh hq ⊢
    have hsr : ∀ y ∈ rest.map Prod.fst, 0 ≤ y.qty := fun y hy => hq y (by simp [hy])
    have habove : ∀ y ∈ rest.map Prod.fst, adds p l ≤ adds p y := (List.pairwise_cons.mp hh).1
    have ih' := ih hv' (List.pairwise_cons.mp hh).2
    have hc := count_nonneg rest hv'
    have hle := count_le rest hv'
    have step := taken_step p (adds p l) (rest.map Prod.fst) hsr habove
    simp only [addsOf, count, taken]
    by_cases hA : t + count rest ≤ l.qty
    · simp only [hA, if_true]
      have := step (count rest) 0 le_rfl hc hle
      rw [taken_zero p _ hsr] at this
      nlinarith
    · simp only [hA, if_false]
      have := step (count rest) (t + count rest - l.qty) (by linarith) (by linarith) hle
      nlinarith

/-! ### The app's list -/

lemma counted_mono (half : Bool) {a b : ℚ} (h : a ≤ b) : counted half a ≤ counted half b := by
  unfold counted
  split_ifs with h1 h2 h2
  · linarith
  · rcases h1 with ⟨hh, ha⟩; exact absurd ⟨hh, lt_of_lt_of_le ha h⟩ h2
  · rcases h2 with ⟨hh, hb⟩
    have : a ≤ 0 := by by_contra hc; exact h1 ⟨hh, not_le.mp hc⟩
    linarith
  · exact h

/-- **#67 The app's list** Among lots that all have the half off, or all don't, highest cost first is least added first. -/
theorem dearest_first_is_least_first (p : ℚ) (half : Bool) (ls : List Lot) (hc : ∀ l ∈ ls, l.half = half)
    (hd : ls.Pairwise (fun a b => b.unit ≤ a.unit)) : LeastFirst p ls := by
  refine List.Pairwise.imp_of_mem ?_ hd
  intro a b ha hb hab
  unfold adds
  rw [hc a ha, hc b hb]
  exact counted_mono half (by linarith)

/-- The two walked together: the next coin that adds least, from the front of either. -/
def merged (p : ℚ) (halved others : List Lot) : List Lot := List.merge halved others (fun a b => decide (adds p a ≤ adds p b))

/-- The app's list for a sale at `p`: the two merged, then the coins whose cost isn't known. -/
def queue (p : ℚ) (halved others unknown : List Lot) : List Lot := merged p halved others ++ unknown

/-- A coin whose cost isn't known counts as bought for nothing, with no half off. -/
def Unknown (l : Lot) : Prop := l.unit = 0 ∧ l.half = false

lemma adds_le_price (p : ℚ) (l : Lot) (hl : 0 ≤ l.unit) : adds p l ≤ p := by
  unfold adds counted
  split_ifs <;> linarith

/-- **#67 The app's list** With the lots of each kind highest cost first, and those of unknown cost last, the app's list is
in order of what a coin adds, least first. -/
theorem queue_least_first (p : ℚ) (halved others unknown : List Lot)
    (h1 : ∀ l ∈ halved, l.half = true) (h2 : ∀ l ∈ others, l.half = false) (h3 : ∀ l ∈ unknown, Unknown l)
    (d1 : halved.Pairwise (fun a b => b.unit ≤ a.unit)) (d2 : others.Pairwise (fun a b => b.unit ≤ a.unit))
    (hc : ∀ l ∈ halved ++ others, 0 ≤ l.unit) :
    LeastFirst p (queue p halved others unknown) := by
  have s1 := dearest_first_is_least_first p true halved h1 d1
  have s2 := dearest_first_is_least_first p false others h2 d2
  have hm : (merged p halved others).Pairwise (fun a b => adds p a ≤ adds p b) := by
    have := List.pairwise_merge (le := fun a b : Lot => decide (adds p a ≤ adds p b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) halved others
      (s1.imp (fun h => by simpa using h)) (s2.imp (fun h => by simpa using h))
    exact this.imp (fun h => by simpa using h)
  have hu : ∀ l ∈ unknown, adds p l = p := by
    intro l hl; obtain ⟨hu0, hh⟩ := h3 l hl; simp [adds, counted, hu0, hh]
  unfold LeastFirst queue
  rw [List.pairwise_append]
  refine ⟨hm, ?_, ?_⟩
  · exact List.pairwise_of_forall_mem_list (fun a ha b hb => by rw [hu a ha, hu b hb])
  · intro a ha b hb
    rw [hu b hb]
    have : a ∈ halved ++ others := (List.Perm.mem_iff (List.merge_perm_append _)).mp ha
    exact adds_le_price p a (hc a this)

/-- **#67 The app's list** It holds every lot once: nothing is left out and nothing is counted twice. -/
theorem queue_perm (p : ℚ) (halved others unknown : List Lot) :
    (queue p halved others unknown).Perm (halved ++ others ++ unknown) :=
  (List.merge_perm_append _).append_right unknown

/-- `addsOf` and `count` don't care about the order of the selection. -/
lemma addsOf_perm (p : ℚ) {a b : List (Lot × ℚ)} (h : a.Perm b) : addsOf p a = addsOf p b := by
  induction h with
  | nil => rfl
  | cons x _ ih => obtain ⟨l, t⟩ := x; simp [addsOf, ih]
  | swap x y l => obtain ⟨a, s⟩ := x; obtain ⟨b, t⟩ := y; simp only [addsOf]; ring
  | trans _ _ h1 h2 => exact h1.trans h2

lemma count_perm {a b : List (Lot × ℚ)} (h : a.Perm b) : count a = count b := by
  induction h with
  | nil => rfl
  | cons x _ ih => obtain ⟨l, t⟩ := x; simp [count, ih]
  | swap x y l => obtain ⟨a, s⟩ := x; obtain ⟨b, t⟩ := y; simp only [count]; ring
  | trans _ _ h1 h2 => exact h1.trans h2

lemma valid_iff (a : List (Lot × ℚ)) : Valid a ↔ ∀ x ∈ a, 0 ≤ x.2 ∧ x.2 ≤ x.1.qty := by
  induction a with
  | nil => simp [Valid]
  | cons x r ih => obtain ⟨l, t⟩ := x; simp only [Valid, ih, List.mem_cons, forall_eq_or_imp]; tauto

lemma exists_perm_map (q : List Lot) : ∀ sel : List (Lot × ℚ), q.Perm (sel.map Prod.fst) → ∃ s' : List (Lot × ℚ), s'.Perm sel ∧ s'.map Prod.fst = q := by
  induction q with
  | nil => intro sel h; have : sel = [] := by simpa using h.symm.eq_nil
           subst this; exact ⟨[], List.Perm.refl _, rfl⟩
  | cons l q ih =>
    intro sel h
    have hm : l ∈ sel.map Prod.fst := h.subset (by simp)
    obtain ⟨x, hx, hxl⟩ := List.mem_map.mp hm
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
    have h2 : (l :: q).Perm (l :: ((a ++ b).map Prod.fst)) := h.trans (by rw [← hxl]; simpa using (List.perm_middle (a := x.1) (l₁ := a.map Prod.fst) (l₂ := b.map Prod.fst)))
    obtain ⟨s', hs, hq⟩ := ih (a ++ b) (List.Perm.cons_inv h2)
    exact ⟨x :: s', (List.Perm.cons x hs).trans List.perm_middle.symm, by simp [hq, hxl]⟩

/-- **#67 Least taxed first, end to end** The coins the app's list gives add no more to the year than any choice of as many coins
from the same lots, whatever order the lots are written in. -/
theorem app_adds_least (p : ℚ) (halved others unknown : List Lot) (sel : List (Lot × ℚ)) (hv : Valid sel)
    (hs : (sel.map Prod.fst).Perm (halved ++ others ++ unknown))
    (h1 : ∀ l ∈ halved, l.half = true) (h2 : ∀ l ∈ others, l.half = false) (h3 : ∀ l ∈ unknown, Unknown l)
    (d1 : halved.Pairwise (fun a b => b.unit ≤ a.unit)) (d2 : others.Pairwise (fun a b => b.unit ≤ a.unit))
    (hc : ∀ l ∈ halved ++ others, 0 ≤ l.unit) :
    taken p (queue p halved others unknown) (count sel) ≤ addsOf p sel := by
  obtain ⟨s', hp, hq⟩ := exists_perm_map (queue p halved others unknown) sel ((queue_perm p halved others unknown).trans hs.symm)
  have hv' : Valid s' := (valid_iff _).mpr fun x hx => (valid_iff _).mp hv x (hp.subset hx)
  have := least_first_adds_least p s' hv' (by rw [hq]; exact queue_least_first p halved others unknown h1 h2 h3 d1 d2 hc)
  rw [hq, count_perm hp, addsOf_perm p hp] at this
  exact this

/-! ### One choice for each income year -/

/-- 1 July of a year. A day is written as a number: 20260701 is 1 July 2026. -/
def startOf (y : ℕ) : ℕ := 10000 * y + 701

/-- The income year a day is in, by the year it starts (the app's `auYearOf`): from July on that year, before it the last. -/
def yearOf (d : ℕ) : ℕ := if d % 10000 < 701 then d / 10000 - 1 else d / 10000

inductive Way | oldest | costliest | newest | least
  deriving DecidableEq

/-- The orders the app makes of the picks (`auOrders`): each picked year's way from its 1 July; and from the next 1 July the
oldest first again, unless the next year is picked too. `years`: the years picked, in order. -/
def ordersOf (years : List ℕ) (pick : ℕ → Way) : List (ℕ × Way) :=
  years.flatMap fun y => (startOf y, pick y) :: (if y + 1 ∈ years then [] else [(startOf (y + 1), Way.oldest)])

/-- The way a sale on day `d` uses: the last order from that day or before, else the oldest first (`methodFor`). -/
def wayOn (orders : List (ℕ × Way)) (d : ℕ) : Way :=
  match orders.reverse.find? (fun o => decide (o.1 ≤ d)) with
  | none => .oldest
  | some o => o.2

lemma startOf_le (y d : ℕ) (hd : 10000 ≤ d) : startOf y ≤ d ↔ y ≤ yearOf d := by
  unfold startOf yearOf; split_ifs <;> omega

lemma mem_orders (years : List ℕ) (pick : ℕ → Way) (o : ℕ × Way) :
    o ∈ ordersOf years pick ↔ ∃ y ∈ years, o = (startOf y, pick y) ∨ (y + 1 ∉ years ∧ o = (startOf (y + 1), Way.oldest)) := by
  unfold ordersOf
  simp only [List.mem_flatMap, List.mem_cons]
  constructor
  · rintro ⟨y, hy, h | h⟩
    · exact ⟨y, hy, Or.inl h⟩
    · split_ifs at h with hm
      · simp at h
      · exact ⟨y, hy, Or.inr ⟨hm, by simpa using h⟩⟩
  · rintro ⟨y, hy, h | ⟨hm, h⟩⟩
    · exact ⟨y, hy, Or.inl h⟩
    · exact ⟨y, hy, Or.inr (by simp [hm, h])⟩

lemma orders_sorted (years : List ℕ) (pick : ℕ → Way) (hs : years.Pairwise (· < ·)) :
    (ordersOf years pick).Pairwise (fun a b => a.1 < b.1) := by
  unfold ordersOf
  rw [List.pairwise_flatMap]
  constructor
  · intro y _
    split_ifs
    · simp
    · simp [startOf]
  · refine List.Pairwise.imp_of_mem ?_ hs
    intro y y' _ hy' hlt a ha b hb
    have h1 : a.1 = startOf y ∨ (y + 1 ∉ years ∧ a.1 = startOf (y + 1)) := by
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact Or.inl rfl
      · split_ifs at ha with hm
        · simp at ha
        · simp only [List.mem_singleton] at ha; exact Or.inr ⟨hm, by rw [ha]⟩
    have h2 : startOf y' ≤ b.1 := by
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact le_rfl
      · split_ifs at hb with hm
        · simp at hb
        · simp only [List.mem_singleton] at hb; rw [hb]; simp [startOf]
    rcases h1 with h1 | ⟨hm, h1⟩
    · rw [h1]; unfold startOf at *; omega
    · have : y + 1 ≠ y' := fun e => hm (e ▸ hy')
      rw [h1]; unfold startOf at *; omega

/-- In a list in order of day, the last entry from `d` or before is the latest such day. -/
lemma find_last (os : List (ℕ × Way)) (hs : os.Pairwise (fun a b => a.1 < b.1)) (d : ℕ) (o : ℕ × Way)
    (h : os.reverse.find? (fun o => decide (o.1 ≤ d)) = some o) :
    o ∈ os ∧ o.1 ≤ d ∧ ∀ x ∈ os, x.1 ≤ d → x = o ∨ x.1 < o.1 := by
  induction os using List.reverseRecOn with
  | nil => simp at h
  | append_singleton os y ih =>
    rw [List.reverse_append] at h
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.find?_cons] at h
    rw [List.pairwise_append] at hs
    obtain ⟨hs1, _, hs3⟩ := hs
    by_cases hy : y.1 ≤ d
    · simp only [hy, decide_true, Option.some.injEq] at h
      subst h
      refine ⟨by simp, hy, ?_⟩
      intro x hx _
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inr (hs3 x hx y (by simp))
      · exact Or.inl (by simpa using hx)
    · simp only [hy, decide_false] at h
      obtain ⟨h1, h2, h3⟩ := ih hs1 h
      refine ⟨by simp [h1], h2, ?_⟩
      intro x hx hxd
      rcases List.mem_append.mp hx with hx | hx
      · exact h3 x hx hxd
      · have : x = y := by simpa using hx
        subst this; exact absurd hxd hy

/-- **#67 A year's choice** A sale uses the way picked for its own income year; when none was picked for it, the oldest
coins first, whatever was picked for other years. -/
theorem way_of_its_year (years : List ℕ) (pick : ℕ → Way) (hs : years.Pairwise (· < ·)) (d : ℕ) (hd : 10000 ≤ d) :
    wayOn (ordersOf years pick) d = if yearOf d ∈ years then pick (yearOf d) else Way.oldest := by
  unfold wayOn
  have hsort := orders_sorted years pick hs
  split
  · rename_i hnone
    split_ifs with hy
    · exfalso
      rw [List.find?_eq_none] at hnone
      have hm : (startOf (yearOf d), pick (yearOf d)) ∈ ordersOf years pick := (mem_orders _ _ _).mpr ⟨_, hy, Or.inl rfl⟩
      have := hnone _ (List.mem_reverse.mpr hm)
      simp only [decide_eq_true_eq] at this
      exact this ((startOf_le _ d hd).mpr le_rfl)
    · rfl
  · rename_i o hsome
    obtain ⟨hmem, hle, hmax⟩ := find_last _ hsort d o hsome
    obtain ⟨y, hy, ho⟩ := (mem_orders _ _ _).mp hmem
    split_ifs with hY
    · have hm : (startOf (yearOf d), pick (yearOf d)) ∈ ordersOf years pick := (mem_orders _ _ _).mpr ⟨_, hY, Or.inl rfl⟩
      rcases hmax _ hm ((startOf_le _ d hd).mpr le_rfl) with h | h
      · rw [← h]
      · exfalso
        rcases ho with rfl | ⟨_, rfl⟩
        · have := (startOf_le y d hd).mp hle; simp only [startOf] at h; omega
        · have := (startOf_le (y + 1) d hd).mp hle; simp only [startOf] at h; omega
    · rcases ho with rfl | ⟨_, rfl⟩
      · exfalso
        have hyd := (startOf_le y d hd).mp hle
        have hne : y ≠ yearOf d := fun e => hY (e ▸ hy)
        have hnext : startOf (y + 1) ≤ d := (startOf_le _ d hd).mpr (by omega)
        by_cases hn : y + 1 ∈ years
        · have hm : (startOf (y + 1), pick (y + 1)) ∈ ordersOf years pick := (mem_orders _ _ _).mpr ⟨_, hn, Or.inl rfl⟩
          rcases hmax _ hm hnext with h | h
          · have := congrArg Prod.fst h; simp only [startOf] at this; omega
          · simp only [startOf] at h; omega
        · have hm : (startOf (y + 1), Way.oldest) ∈ ordersOf years pick := (mem_orders _ _ _).mpr ⟨y, hy, Or.inr ⟨hn, rfl⟩⟩
          rcases hmax _ hm hnext with h | h
          · have := congrArg Prod.fst h; simp only [startOf] at this; omega
          · simp only [startOf] at h; omega
      · rfl

/-! ### Examples (the app's tests run the same) -/

/-- Three lots of one coin: bought for 1,000 and 3,000 more than 12 months ago, and for 3,600 lately. -/
def old1 : Lot := ⟨1, 1000, true⟩
def old2 : Lot := ⟨1, 3000, true⟩
def new1 : Lot := ⟨1, 3600, false⟩

example : (adds 4000 old1, adds 4000 old2, adds 4000 new1) = (1500, 500, 400) := by norm_num [adds, counted, old1, old2, new1]
example : (adds 5000 old1, adds 5000 old2, adds 5000 new1) = (2000, 1000, 1400) := by norm_num [adds, counted, old1, old2, new1]
example : (adds 2000 old2, adds 2000 new1) = (-1000, -1600) := by norm_num [adds, counted, old2, new1]
example : yearOf 20260630 = 2025 ∧ yearOf 20260701 = 2026 := by decide
example : (wayOn (ordersOf [2025] fun _ => .costliest) 20250630, wayOn (ordersOf [2025] fun _ => .costliest) 20250701,
    wayOn (ordersOf [2025] fun _ => .costliest) 20260630, wayOn (ordersOf [2025] fun _ => .costliest) 20260701)
    = (.oldest, .costliest, .costliest, .oldest) := by decide

example : taken 5000 (queue 5000 [old2, old1] [new1] []) 1 = 1000 := by
  norm_num [queue, merged, taken, adds, counted, old1, old2, new1, List.merge]
example : taken 4000 (queue 4000 [old2, old1] [new1] []) 2 = 900 := by
  norm_num [queue, merged, taken, adds, counted, old1, old2, new1, List.merge]

end Kanon.AuChoice
