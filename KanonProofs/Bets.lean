import Mathlib.Tactic

/-!
# Bets on a prediction market (#69)

A bet is a number of shares of one answer (`kanon-app/src/lib/money-map/bets.ts`, `betsOf`). Shares are bought for money, leave for money (sold, cashed
in, or worth nothing from the day their market was settled against them), or are moved away with nothing paid. Each time some leave, their part of what
the shares held had cost is set against what they brought: the difference goes to what was won, or to what was lost. How a bet is read from the chain, which day
a market was settled and what the law makes of a bet (`kanon-app/data/official/polymarket.md`) aren't proved here.

* **Every dollar counted once (`once`):** after any history, what was won less what was lost is what came back less what was paid, plus what the shares still
  held cost, plus what the shares moved away had cost. Nothing is counted twice, nothing is dropped.
* **A lost bet (`ends`):** when all the shares end worth nothing, exactly what they had cost is added to what was lost, and nothing is left to count later.
* **Never both, never less than nothing (`one_side`, `sound`):** a result adds to what was won or to what was lost, never to both and never less than 0; what
  the shares held cost is never below 0 when no price is.
* **Shares given for other shares (`turn_keeps`):** a No turned into other answers' Yes, with `x` dollars back or none: no loss, a gain only of the dollars above what the
  shares given had cost, and the rest of that cost is what the new shares cost. Nothing is lost on the way (`turn_once`).
  Costs here are averages. A report that sells the oldest shares first can show a gain or a loss on the day they are turned, and that much less or more later. Where the person
  gave the new shares a value, the app uses that instead: not modelled.
* **A Yes and a No merged (`merge_side`):** the dollars are shared by what each cost, so both parts are a gain or both a loss (or both nothing), and together they are the dollars less the cost.
  Only where the two cost something: with no cost known the app shares by number, not modelled.
* **Kept apart or counted like coins (`apart`):** the dollars bought, spent on bets and got back are booked the same both ways, at their value that day (that is how both
  books are written here; that the app writes them so is checked by its tests, not proved); the two results differ by what was won less what was lost, and by nothing else.
  Here the shares are at their average cost. Where a country's report takes the oldest first, one year's difference can be another, and only the total once all have left is the same.
-/

namespace Kanon.Bets

inductive Step
  /-- `q` shares came for `v`. -/ | buy (q v : ℚ)
  /-- `q` shares left for `v` (0: they ended worth nothing). -/ | leave (q v : ℚ)
  /-- `q` shares moved away with nothing paid. -/ | move (q : ℚ)

structure St where
  held : ℚ := 0
  cost : ℚ := 0
  paid : ℚ := 0
  back : ℚ := 0
  won : ℚ := 0
  lost : ℚ := 0
  moved : ℚ := 0

/-- The part of what the shares held cost that goes with `q` of them (all of it when none were seen coming). -/
def basis (s : St) (q : ℚ) : ℚ := s.cost * (if 0 < s.held then min (q / s.held) 1 else 1)

/-- `betsOf`, one line of a bet. -/
def step (s : St) : Step → St
  | .buy q v => { s with held := s.held + q, cost := s.cost + v, paid := s.paid + v }
  | .leave q v => { s with
      held := max (s.held - q) 0, cost := s.cost - basis s q, back := s.back + v
      won := s.won + max (v - basis s q) 0, lost := s.lost + max (basis s q - v) 0 }
  | .move q => { s with held := max (s.held - q) 0, cost := s.cost - basis s q, moved := s.moved + basis s q }

def run (l : List Step) (s : St := {}) : St := l.foldl step s

theorem max_sub_max (a : ℚ) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

private def Even (s : St) : Prop := s.won - s.lost = s.back - s.paid + s.cost + s.moved

private theorem step_even (s : St) (x : Step) (h : Even s) : Even (step s x) := by
  unfold Even at *
  cases x with
  | buy q v => simp only [step]; linarith
  | move q => simp only [step]; linarith
  | leave q v =>
    have := max_sub_max (v - basis s q)
    rw [neg_sub] at this
    simp only [step]; linarith

/-- **Every dollar counted once.** -/
theorem once (l : List Step) :
    (run l).won - (run l).lost = (run l).back - (run l).paid + (run l).cost + (run l).moved := by
  have : ∀ (l : List Step) (s : St), Even s → Even (run l s) := by
    intro l
    induction l with
    | nil => intro s h; exact h
    | cons x l ih => intro s h; exact ih _ (step_even s x h)
  exact this l {} (by simp [Even])

/-- No share and no price below 0. -/
def Fair : Step → Prop
  | .buy q v => 0 ≤ q ∧ 0 ≤ v
  | .leave q v => 0 ≤ q ∧ 0 ≤ v
  | .move q => 0 ≤ q

private def Sound (s : St) : Prop := 0 ≤ s.held ∧ 0 ≤ s.cost ∧ 0 ≤ s.won ∧ 0 ≤ s.lost

private theorem basis_le (s : St) (q : ℚ) (hc : 0 ≤ s.cost) : basis s q ≤ s.cost := by
  unfold basis
  split
  · nlinarith [min_le_right (q / s.held) 1]
  · simp

private theorem step_sound (s : St) (x : Step) (h : Sound s) (hx : Fair x) : Sound (step s x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases x with
  | buy q v => obtain ⟨a, b⟩ := hx; exact ⟨by simp only [step]; linarith, by simp only [step]; linarith, h3, h4⟩
  | move q => exact ⟨le_max_right _ _, by simp only [step]; linarith [basis_le s q h2], h3, h4⟩
  | leave q v =>
    exact ⟨le_max_right _ _, by simp only [step]; linarith [basis_le s q h2],
      by simp only [step]; linarith [le_max_right (v - basis s q) 0], by simp only [step]; linarith [le_max_right (basis s q - v) 0]⟩

/-- **Never less than nothing:** after any history of shares and prices that aren't below 0, neither is what is held, what it cost, what was won or what was lost. -/
theorem sound (l : List Step) (hl : ∀ x ∈ l, Fair x) :
    0 ≤ (run l).held ∧ 0 ≤ (run l).cost ∧ 0 ≤ (run l).won ∧ 0 ≤ (run l).lost := by
  have : ∀ (l : List Step) (s : St), (∀ x ∈ l, Fair x) → Sound s → Sound (run l s) := by
    intro l
    induction l with
    | nil => intro s _ h; exact h
    | cons x l ih => intro s hx h; exact ih _ (fun y hy => hx y (by simp [hy])) (step_sound s x h (hx x (by simp)))
  exact this l {} hl (by simp [Sound])

/-- **Never both:** one result adds to what was won or to what was lost, not to the two. -/
theorem one_side (s : St) (q v : ℚ) : (step s (.leave q v)).won = s.won ∨ (step s (.leave q v)).lost = s.lost := by
  rcases le_total (v - basis s q) 0 with h | h
  · left; simp only [step]; rw [max_eq_right h, add_zero]
  · right; simp only [step]; rw [max_eq_right (by linarith), add_zero]

/-- **A lost bet:** all the shares held end worth nothing. What they had cost is lost, all of it, once: none are held any more and no cost is left. -/
theorem ends (s : St) (hh : 0 < s.held) (hc : 0 ≤ s.cost) :
    (step s (.leave s.held 0)).lost = s.lost + s.cost ∧ (step s (.leave s.held 0)).won = s.won ∧
      (step s (.leave s.held 0)).cost = 0 ∧ (step s (.leave s.held 0)).held = 0 := by
  have hb : basis s s.held = s.cost := by unfold basis; rw [if_pos hh, div_self hh.ne', min_self, mul_one]
  simp only [step, hb]
  refine ⟨by rw [sub_zero, max_eq_left hc], by rw [max_eq_right (by linarith), add_zero], by ring, by simp⟩

/-! ## Shares given for other shares, and shares merged (`betsOf`, `split`) -/

/-- `q` shares of `s` given for `n` shares of another answer `t` and `x` dollars, in one transaction. What was given is worth what it cost, or the dollars where they are
more; what came is worth the rest. (Several kinds given or got at once share these by what each cost, or by number: not modelled.) -/
def turn (s t : St) (q n x : ℚ) : St × St := (step s (.leave q (max (basis s q) x)), step t (.buy n (max (basis s q) x - x)))

/-- **Shares given for other shares:** never a loss; a gain only of the dollars above the cost; the rest of the cost goes on with the new shares. -/
theorem turn_keeps (s t : St) (q n x : ℚ) :
    (turn s t q n x).1.lost = s.lost ∧ (turn s t q n x).1.won = s.won + max (x - basis s q) 0 ∧
      (turn s t q n x).2.cost = t.cost + max (basis s q - x) 0 ∧ (turn s t q n x).2.won = t.won ∧ (turn s t q n x).2.lost = t.lost := by
  rcases le_total (basis s q) x with h | h
  · refine ⟨?_, ?_, ?_, rfl, rfl⟩ <;> simp only [turn, step]
    · rw [max_eq_right h, max_eq_right (by linarith), add_zero]
    · rw [max_eq_right h]
    · rw [max_eq_right h, max_eq_right (by linarith : basis s q - x ≤ 0), sub_self]
  · refine ⟨?_, ?_, ?_, rfl, rfl⟩ <;> simp only [turn, step]
    · rw [max_eq_left h, sub_self, max_self, add_zero]
    · rw [max_eq_left h, sub_self, max_self, max_eq_right (by linarith : x - basis s q ≤ 0)]
    · rw [max_eq_left h, max_eq_left (by linarith : 0 ≤ basis s q - x)]

/-- **Nothing lost on the way:** over the two bets, won less lost less what is held costs changes by the dollars that came, and by nothing else. -/
theorem turn_once (s t : St) (q n x : ℚ) :
    ((turn s t q n x).1.won + (turn s t q n x).2.won) - ((turn s t q n x).1.lost + (turn s t q n x).2.lost) - ((turn s t q n x).1.cost + (turn s t q n x).2.cost) =
      (s.won + t.won) - (s.lost + t.lost) - (s.cost + t.cost) + x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := turn_keeps s t q n x
  have hc : (turn s t q n x).1.cost = s.cost - basis s q := rfl
  have := max_sub_max (x - basis s q)
  rw [neg_sub] at this
  rw [h1, h2, h3, h4, h5, hc]
  linarith

/-- **Merged:** `n` dollars for two shares that cost `a` and `b`, shared by cost: one result, never a gain on one beside a loss on the other. -/
theorem merge_side (a b n : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) :
    (n * a / (a + b) - a) + (n * b / (a + b) - b) = n - (a + b) ∧ 0 ≤ (n * a / (a + b) - a) * (n * b / (a + b) - b) := by
  have e : ∀ c : ℚ, n * c / (a + b) - c = c * ((n - (a + b)) / (a + b)) := by intro c; field_simp
  constructor
  · field_simp
  · rw [e a, e b]
    have : a * ((n - (a + b)) / (a + b)) * (b * ((n - (a + b)) / (a + b))) = a * b * ((n - (a + b)) / (a + b)) ^ 2 := by ring
    rw [this]; positivity

/-! ## Kept apart, or counted like coins -/

inductive Rule | coins | apart deriving DecidableEq

/-- One line of the whole book: dollars bought (`x` for `v`), dollars sold, `x` dollars worth `v` that day spent on `q` shares, `q` shares that left for
`x` dollars worth `v` that day, shares that ended worth nothing. -/
inductive Line
  | get (x v : ℚ) | sell (x v : ℚ) | stake (x v q : ℚ) | cash (q x v : ℚ) | dead (q : ℚ)

/-- The book: the dollars held and what they cost, the shares of the bet, and the year's result. -/
structure Book where
  usd : ℚ := 0
  usdCost : ℚ := 0
  bet : St := {}
  result : ℚ := 0

/-- `x` dollars given up for `v`: a sale, at the cost of that part of those held (`toEvents` in `map.ts`, a dispose). -/
def give (b : Book) (x v : ℚ) : Book :=
  { b with usd := b.usd - x, usdCost := b.usdCost - b.usdCost * (x / b.usd), result := b.result + (v - b.usdCost * (x / b.usd)) }
/-- `x` dollars that came for `v`: held at that cost (an acquire). -/
def take (b : Book) (x v : ℚ) : Book := { b with usd := b.usd + x, usdCost := b.usdCost + v }

/-- The shares' own result, in the year's figures only where bets count like coins. -/
def shares (r : Rule) (b : Book) (x : Step) : Book :=
  let s := step b.bet x
  { b with bet := s, result := b.result + (if r = .coins then (s.won - b.bet.won) - (s.lost - b.bet.lost) else 0) }

def line (r : Rule) (b : Book) : Line → Book
  | .get x v => take b x v
  | .sell x v => give b x v
  | .stake x v q => shares r (give b x v) (.buy q v)
  | .cash q x v => shares r (take b x v) (.leave q v)
  | .dead q => shares r b (.leave q 0)

def book (r : Rule) (l : List Line) (b : Book := {}) : Book := l.foldl (line r) b

/-- **The choice moves the bets' result and nothing else** (shares at their average cost): the dollars and the bets are booked the same both ways, and the result with bets counted like coins is
the result with them apart plus what was won less what was lost. -/
theorem apart (l : List Line) :
    (book .coins l).usd = (book .apart l).usd ∧ (book .coins l).usdCost = (book .apart l).usdCost ∧ (book .coins l).bet = (book .apart l).bet ∧
      (book .coins l).result = (book .apart l).result + ((book .apart l).bet.won - (book .apart l).bet.lost) := by
  have : ∀ (l : List Line) (a b : Book), a.usd = b.usd → a.usdCost = b.usdCost → a.bet = b.bet → a.result = b.result + (b.bet.won - b.bet.lost) →
      (book .coins l a).usd = (book .apart l b).usd ∧ (book .coins l a).usdCost = (book .apart l b).usdCost ∧ (book .coins l a).bet = (book .apart l b).bet ∧
        (book .coins l a).result = (book .apart l b).result + ((book .apart l b).bet.won - (book .apart l b).bet.lost) := by
    intro l
    induction l with
    | nil => intro a b h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    | cons x l ih =>
      intro a b h1 h2 h3 h4
      apply ih
      · cases x <;> simp [line, shares, give, take, h1]
      · cases x <;> simp [line, shares, give, take, h1, h2]
      · cases x <;> simp [line, shares, give, take, h3]
      · cases x <;> simp [line, shares, give, take, h1, h2, h3, h4, step] <;> ring
  exact this l {} {} rfl rfl rfl (by simp)

/-! The app's own test (`polymarket.test.ts`): 100 Yes for $60, 30 of them sold for $24, the other 70 cashed in for $70; 40 No for $18 that end worth nothing. -/
example : let s := run [.buy 100 60, .leave 30 24, .leave 70 70]; (s.won, s.lost, s.back - s.paid, s.held) = (34, 0, 34, 0) := by norm_num [run, step, basis]
example : let s := run [.buy 40 18, .leave 40 0]; (s.won, s.lost, s.cost) = (0, 18, 0) := by norm_num [run, step, basis]
/-! A No bought for $70 turned into two Yes ($35 each), one wins $100 and the other ends worth nothing: $30 in all, and nothing on the day they were turned. -/
example : let p := turn (run [.buy 100 70]) {} 100 200 0; (p.1.won, p.1.lost, p.1.cost, p.2.cost) = (0, 0, 0, 70) := by norm_num [turn, run, step, basis]

end Kanon.Bets
