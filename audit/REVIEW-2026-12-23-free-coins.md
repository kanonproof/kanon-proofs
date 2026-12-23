# Statement review: coins that came for nothing, and coins given away (#62), 23 December 2026

An independent reviewer (a separate AI session that had not seen the work) checked every statement in
`KanonProofs/FreeCoins.lean` against the code it describes (`kanon-app/src/lib/money-map/labels.ts` and `map.ts`), the law read
at its source (HMRC CRYPTO21150, 21200, 21250 and 22300; Rev. Rul. 2019-24; Notice 2014-21; the NTA's crypto FAQ of 23
December 2026; the Finance Ministry's letter of 6 March 2025 and § 23 EStG; Circolare 30/E 2023; LIRPF 33 and 36; BOFiP
BOI-RPPM-PVBMC-30-20) and the public sentences that rest on it.

**Round 1: don't lock.**
- Wrong rules got past every theorem: income booked at 0 or at half its value, the giver's day ignored, a UK or Japanese gift no
  longer a sale, every answer refused, a French gift booked as income. Now caught by `at_income`, `held_from`, `is_used`,
  `sale_iff` and `gift_not_income`, added as the reviewer wrote them.
- One public sentence was false: a person isn't always taxed on exactly what the coins were sold for (in Germany a gain after a
  year is tax-free). It says now that the income and the later gain add up to that, and that how much is taxed is each country's
  rule.
- A fork in the UK and Germany: the law splits the old coins' cost between old and new. The app left it all with the old ones, so
  their gain could come out too low. It no longer offers the answer there, and the table here has none.

**Round 2: lock, once these were pasted in word for word, and they were.**
- `is_used` was too weak: it assumed the value and the giver's cost were both known, so an answer refused without a reason got
  past it. It now asks for each only where the label needs it.
- `no_price` (income in a coin with no price counts at 0) and `fork_where` (a fork is an answer in the US and Japan only) prove two
  things the public sentence said and nothing proved.

What isn't proved, and is said so: each country's choice in the two tables is read from the law, not proved. The tables here are
exported (`scripts/FreeCoinsTable.lean`) and are the app's own test.
