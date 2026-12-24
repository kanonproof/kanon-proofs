# Statement review: a day's order (#65), 24 December 2026

An independent reviewer (a separate AI session that had not seen the work) checked every statement in `KanonProofs/DayOrder.lean` against the code it
describes (`kanon-app/src/lib/engine/day.ts` and the ledgers that use it) and the public sentences that rest on it.

20,000 random days printed by Lean and run through the app: no difference (7,363 of them needed another order than the one given).

**Round 1: don't lock, until these are in as written. They are.**
- No theorem said "only until there is enough": `only_enough` does.
- "A coin sold and bought back the same day is sold at what the coins held before it cost" isn't true in the UK, whose law matches the sale with that day's
  purchase, nor under Japan's yearly average. The texts say so.
- `sold_then_bought` proves the order, not the price: said so.
- It found faults in the app on days when coins go back and forth between two places: an arrival that was itself waiting for the record being placed was
  put first, so coins could be made up, a right order turned round, and Brazil's report stop with an error. Fixed as proposed, and run again with the reviewer's own programs: no
  record lost or doubled in 459,000 random days, no report stopped in 60,000 random histories, and the days left short without need fell from 2.7% to 1.4% of those that could be covered
  (most of them a move; there an order exists that the app doesn't find). That limit is stated.

What isn't proved, and is said so: moves between books, the time of each record, the UK's same-day rule, Japan's yearly average, and rounding.
