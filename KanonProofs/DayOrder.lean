import Mathlib.Tactic

/-!
# The order of a day's trades (#65)

`kanon-app/src/lib/engine/day.ts` (`dayOrder`), used by every ledger and average that depends on it: the lot ledger (`lots.ts`: highest cost
or newest first in the US), Brazil's average (`br.ts`), Japan's moving average (`jp.ts`), Canada's average (`ca.ts`), and South Africa's
and Thailand's queues. What a sale costs depends on the coins held before it, so a purchase made later the same day must not count in it; but a file with days
and no times, or with the newest row first, can list a sale before the purchase it was made from.

The model is one coin on one day, in one book (one wallet where the country counts wallet by wallet, all of them where it doesn't): what
comes in and what goes out, in the order given.

* **Nothing lost or doubled (`order_perm`):** the day's records, each once.
* **Purchases keep their order among themselves, and so do sales (`ins_kept`, `outs_kept`).**
* **As given, when that works (`order_id`):** when no sale is of more than is held, the order isn't touched, so for a coin sold and bought back
  the same day the sale stays first (`sold_then_bought`), and is worked out on the coins held before it.
* **Only until there is enough (`only_enough`):** what is put before a sale is that day's next arrivals, in their order, and before the last of them
  there wasn't enough.
* **Never short without need (`never_short`):** when the day's purchases and what was held before cover the day's sales, no sale in the order used is of
  more than is held by then.
* **Short only at the end (`short_last`):** a sale of more than is held has no purchase of that day left after it.

Not covered: the time of each record, which is the chain's or the file's (`map.ts` sorts by it); a record that takes a coin out of one book and into
another (a move to another wallet, a change of name), which needs its own coins first: tested in the app, not proved (with coins going back and forth between
two books on one day, a record can still be left short); the UK, whose law matches a day's sales with that day's purchases, and Japan's yearly average, where
the order doesn't matter; rounding (the app takes a gap of less than one part in 10^30 of a record as none).
-/

namespace Kanon.DayOrder

/-- A record of the day: `isIn`, coins that come in (a purchase, a reward, an arrival); else coins that go out. -/
structure Rec where
  isIn : Bool
  qty : ℚ

/-- What is held after it: never below 0 (coins never seen coming in cover the rest). -/
def after (h : ℚ) (r : Rec) : ℚ := if r.isIn then h + r.qty else max (h - r.qty) 0

/-- The first record that comes in, and the others. -/
def firstIn : List Rec → Option (Rec × List Rec)
  | [] => none
  | r :: rs => if r.isIn then some (r, rs) else (firstIn rs).map fun x => (x.1, r :: x.2)

theorem firstIn_length {rs : List Rec} {x : Rec × List Rec} (h : firstIn rs = some x) : x.2.length + 1 = rs.length := by
  induction rs generalizing x with
  | nil => simp [firstIn] at h
  | cons r rs ih =>
    unfold firstIn at h
    split_ifs at h with hr
    · simp only [Option.some.injEq] at h; subst h; rfl
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ih hy]

/-- `dayOrder` for one day and one book, from what is held (`h`): the order given; a record that takes out more than is held first
brings in that day's next arrivals, one at a time, until there is enough or none is left. -/
def order (h : ℚ) : List Rec → List Rec
  | [] => []
  | r :: rs =>
    if r.isIn ∨ r.qty ≤ h then r :: order (after h r) rs
    else match _hx : firstIn rs with
      | none => r :: order (after h r) rs
      | some x => x.1 :: order (after h x.1) (r :: x.2)
  termination_by l => l.length
  decreasing_by
    · simp
    · simp
    · have := firstIn_length _hx; simp; omega

theorem firstIn_perm {rs : List Rec} {x : Rec × List Rec} (h : firstIn rs = some x) : (x.1 :: x.2).Perm rs := by
  induction rs generalizing x with
  | nil => simp [firstIn] at h
  | cons r rs ih =>
    unfold firstIn at h
    split_ifs at h with hr
    · simp only [Option.some.injEq] at h; subst h; exact List.Perm.refl _
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (List.Perm.swap _ _ _).trans ((ih hy).cons r)

theorem firstIn_isIn {rs : List Rec} {x : Rec × List Rec} (h : firstIn rs = some x) : x.1.isIn = true := by
  induction rs generalizing x with
  | nil => simp [firstIn] at h
  | cons r rs ih =>
    unfold firstIn at h
    split_ifs at h with hr
    · simp only [Option.some.injEq] at h; subst h; exact hr
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih (x := y) hy

theorem firstIn_none {rs : List Rec} (h : firstIn rs = none) : ∀ r ∈ rs, r.isIn = false := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    unfold firstIn at h
    split_ifs at h with hr
    have h' := ih (Option.map_eq_none_iff.mp h)
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · simpa using hr
    · exact h' s hs

/-- **#65** The day's records, each once: none lost, none doubled. -/
theorem order_perm (h : ℚ) (rs : List Rec) : (order h rs).Perm rs := by
  fun_induction order h rs with
  | case1 => exact List.Perm.refl _
  | case2 h r rs _ ih => exact ih.cons r
  | case3 h r rs _ _ ih => exact ih.cons r
  | case4 h r rs _ x hx ih =>
    exact (ih.cons x.1).trans ((List.Perm.swap _ _ _).trans ((firstIn_perm hx).cons r))

theorem firstIn_ins {rs : List Rec} {x : Rec × List Rec} (h : firstIn rs = some x) :
    x.1 :: x.2.filter (·.isIn) = rs.filter (·.isIn) ∧ x.2.filter (!·.isIn) = rs.filter (!·.isIn) := by
  induction rs generalizing x with
  | nil => simp [firstIn] at h
  | cons r rs ih =>
    unfold firstIn at h
    split_ifs at h with hr
    · simp only [Option.some.injEq] at h; subst h; simp [hr]
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨a, b⟩ := ih hy
      simp [hr, a, b]

/-- **#65** Purchases keep their order among themselves. -/
theorem ins_kept (h : ℚ) (rs : List Rec) : (order h rs).filter (·.isIn) = rs.filter (·.isIn) := by
  fun_induction order h rs with
  | case1 => rfl
  | case2 h r rs _ ih => simp only [List.filter_cons, ih]
  | case3 h r rs _ _ ih => simp only [List.filter_cons, ih]
  | case4 h r rs hr x hx ih =>
    have hi := firstIn_isIn hx
    have hr' : r.isIn = false := by simpa using fun c => hr (Or.inl c)
    rw [List.filter_cons, if_pos hi, ih, List.filter_cons, if_neg (by simp [hr']), List.filter_cons, if_neg (by simp [hr'])]
    exact (firstIn_ins hx).1

/-- **#65** And so do sales. -/
theorem outs_kept (h : ℚ) (rs : List Rec) : (order h rs).filter (!·.isIn) = rs.filter (!·.isIn) := by
  fun_induction order h rs with
  | case1 => rfl
  | case2 h r rs _ ih => simp only [List.filter_cons, ih]
  | case3 h r rs _ _ ih => simp only [List.filter_cons, ih]
  | case4 h r rs hr x hx ih =>
    have hi := firstIn_isIn hx
    rw [List.filter_cons, if_neg (by simp [hi]), ih, List.filter_cons, List.filter_cons, (firstIn_ins hx).2]

/-- No record takes out more than is held by then. -/
def Covered : ℚ → List Rec → Prop
  | _, [] => True
  | h, r :: rs => (r.isIn = true ∨ r.qty ≤ h) ∧ Covered (after h r) rs

/-- **#65** Where the order given works, it is the one used. -/
theorem order_id (h : ℚ) (rs : List Rec) (hc : Covered h rs) : order h rs = rs := by
  induction rs generalizing h with
  | nil => simp [order]
  | cons r rs ih =>
    rw [order, if_pos hc.1, ih _ hc.2]

/-- **#65** Coins sold (`q`, all of them held) and bought back later the same day (`b`): the sale stays first. (Each ledger works out what a
sale costs from the records before it: tested in the app.) -/
theorem sold_then_bought (h q b : ℚ) (hq : q ≤ h) : order h [⟨false, q⟩, ⟨true, b⟩] = [⟨false, q⟩, ⟨true, b⟩] :=
  order_id _ _ ⟨Or.inr hq, Or.inl rfl, trivial⟩

/-- What is held after some records. -/
def held (h : ℚ) (rs : List Rec) : ℚ := rs.foldl after h

/-- **#65** Only until there is enough: what is put before a record is that day's next arrivals (`as`), in their order, and before the last of
them there wasn't enough yet. -/
theorem only_enough (h : ℚ) (r : Rec) (rs : List Rec) :
    ∃ as rest, order h (r :: rs) = as ++ r :: rest ∧ as <+: rs.filter (·.isIn) ∧ ∀ bs a, as = bs ++ [a] → held h bs < r.qty := by
  induction hn : rs.length using Nat.strong_induction_on generalizing h rs with
  | _ n ih =>
    subst hn
    by_cases hc : r.isIn = true ∨ r.qty ≤ h
    · exact ⟨[], order (after h r) rs, by rw [order, if_pos hc]; rfl, List.nil_prefix, fun bs a e => by simp at e⟩
    · match hx : firstIn rs with
      | none =>
        refine ⟨[], order (after h r) rs, ?_, List.nil_prefix, fun bs a e => by simp at e⟩
        rw [order, if_neg hc]; split
        · rfl
        · next x hx' => rw [hx] at hx'; cases hx'
      | some x =>
        have hl := firstIn_length hx
        obtain ⟨as, rest, h1, h2, h3⟩ := ih x.2.length (by omega) (after h x.1) x.2 rfl
        refine ⟨x.1 :: as, rest, ?_, ?_, ?_⟩
        · rw [order, if_neg hc]; split
          · next hx' => rw [hx] at hx'; cases hx'
          · next y hx' => rw [hx] at hx'; cases hx'; rw [h1]; rfl
        · rw [← (firstIn_ins hx).1]; exact List.cons_prefix_cons.mpr ⟨rfl, h2⟩
        · intro bs a e
          cases bs with
          | nil => simp only [held, List.foldl_nil]; push_neg at hc; exact hc.2
          | cons b bs =>
            simp only [List.cons_append, List.cons.injEq] at e
            obtain ⟨rfl, e⟩ := e
            exact h3 bs a e
/-- All that comes in less all that goes out. -/
def net : List Rec → ℚ
  | [] => 0
  | r :: rs => (if r.isIn then r.qty else -r.qty) + net rs

theorem net_perm {a b : List Rec} (h : a.Perm b) : net a = net b := by
  induction h with
  | nil => rfl
  | cons r _ ih => simp only [net, ih]
  | swap r s l => simp only [net]; ring
  | trans _ _ i j => exact i.trans j

theorem net_outs {rs : List Rec} (hq : ∀ r ∈ rs, 0 ≤ r.qty) (ho : ∀ r ∈ rs, r.isIn = false) : net rs ≤ 0 := by
  induction rs with
  | nil => simp [net]
  | cons r rs ih =>
    have := ih (fun s hs => hq s (List.mem_cons_of_mem _ hs)) (fun s hs => ho s (List.mem_cons_of_mem _ hs))
    have h1 := hq r List.mem_cons_self
    simp only [net, ho r List.mem_cons_self]; simp; linarith

/-- **#65** When what was held before and the day's purchases cover the day's sales, no sale in the order used is of more than is held
by then. -/
theorem never_short (h : ℚ) (rs : List Rec) (hq : ∀ r ∈ rs, 0 ≤ r.qty) (hn : 0 ≤ h + net rs) : Covered h (order h rs) := by
  fun_induction order h rs with
  | case1 => trivial
  | case2 h r rs hr ih =>
    refine ⟨hr, ih (fun s hs => hq s (List.mem_cons_of_mem _ hs)) ?_⟩
    simp only [net] at hn
    unfold after
    split_ifs with hi
    · rw [if_pos hi] at hn; linarith
    · rw [if_neg hi] at hn; linarith [le_max_left (h - r.qty) 0]
  | case3 h r rs hr hx ih =>
    exfalso
    have ho := firstIn_none hx
    have := net_outs (fun s hs => hq s (List.mem_cons_of_mem _ hs)) ho
    push_neg at hr
    have hr' : r.isIn = false := by simpa using hr.1
    simp only [net, hr'] at hn
    simp at hn; linarith [hr.2]
  | case4 h r rs hr x hx ih =>
    have hi := firstIn_isIn hx
    have hp : (x.1 :: r :: x.2).Perm (r :: rs) := (List.Perm.swap _ _ _).trans ((firstIn_perm hx).cons r)
    refine ⟨Or.inl hi, ih (fun s hs => hq s (hp.subset (List.mem_cons_of_mem _ hs))) ?_⟩
    have := net_perm hp
    simp only [net, hi] at this hn
    simp only [after, hi, net]
    simp at this ⊢; linarith

/-- Any record of more than is held by then has nothing coming in after it. -/
def ShortLast : ℚ → List Rec → Prop
  | _, [] => True
  | h, r :: rs => (r.isIn = true ∨ r.qty ≤ h ∨ ∀ s ∈ rs, s.isIn = false) ∧ ShortLast (after h r) rs

/-- **#65** A sale of more than is held by then has no purchase of that day left after it. -/
theorem short_last (h : ℚ) (rs : List Rec) : ShortLast h (order h rs) := by
  fun_induction order h rs with
  | case1 => trivial
  | case2 h r rs hr ih => exact ⟨hr.imp id Or.inl, ih⟩
  | case3 h r rs hr hx ih =>
    exact ⟨Or.inr (Or.inr fun s hs => firstIn_none hx s ((order_perm _ _).subset hs)), ih⟩
  | case4 h r rs hr x hx ih => exact ⟨Or.inl (firstIn_isIn hx), ih⟩

end Kanon.DayOrder
