# Statement review: Australia (#64, and #62 for Australia), 24 December 2026

An independent reviewer (a separate AI session that had not seen the work) checked every statement in `KanonProofs/Australia.lean`, and
Australia's rows in `KanonProofs/FreeCoins.lean`, against the code they describe (`kanon-app/src/lib/engine/au.ts`,
`src/lib/report/report.ts`, `src/lib/exit/getout.ts`, `src/lib/money-map/labels.ts`), the Income Tax Assessment Act 1997 (compilation of
27 June 2026: s. 102-5, 102-10, 102-15, 104-20, 112-20, 115-25, 115-100, 115-115), the ATO's pages on the levy, the low income offset and the
rates, and the public sentences that rest on them.

20,000 random cases printed by Lean and run through the app (the report, the planner over two tax years, the tax for 2025, 2026 and 2027): no
difference; the report's rounded figures are within half a cent.

**Round 1: don't lock, until these are in as written. They are.**
- `wrap_once` was plain algebra, tied to nothing in the model, and its sentence ("nothing is added or lost") was untrue of what is taxed: the 12
  months start again. It is now about the report's own year, with an example of what a wrap can cost (`wrap_can_cost`).
- `two_numbers` was credited to "Get money out", which keeps earlier years' losses apart. It is now named for "Ways out" and the tax-loss finder, in
  any order of sales; `planner_two_years` is the statement for "Get money out", with the loss of the first year carried into the second.
- `lowest` gave 14% for years before 2025/26, where the app takes 16%.
- "The tax a gain adds is never more than the gain" isn't true with the Medicare levy surcharge, which KANON doesn't count: the public texts now say so.
- The texts said KANON doesn't work out years from 1 July 2027. A plan can reach 2027/28 with today's prices and the old steps: said so.
- In #62, Australia's gifts read as if one to a spouse weren't a sale: it is.

What isn't proved, and is said so: the law itself, which coins are sold and whether 12 months have passed (the lot ledger's proofs), the rules for
gains from 1 July 2027, a smaller half for foreign and temporary residents, the surcharge, other offsets, and rounding. Not opened by the
reviewer: s. 112-155, 112-160 and Division 119, the draft rulings TD 2026/D2 and TR 2026/D1, and TD 33.
