# Statement review: Canada (#63, and #62 for Canada), 24 December 2026

An independent reviewer (a separate AI session that had not seen the work) checked every statement in `KanonProofs/Canada.lean`, and
Canada's rows in `KanonProofs/FreeCoins.lean`, against the code they describe (`kanon-app/src/lib/engine/ca.ts`, `ca-tax.ts`,
`src/lib/report/report.ts`, `src/lib/exit/getout.ts`), the CRA's Guide T4037 and crypto-asset pages, and the public sentences that rest
on them. The text of the Income Tax Act itself couldn't be opened, so its sections were checked through the guide only.

**Round 1: don't lock.**
- `all_sold` said "once all is sold" but assumed that no cost is held, and a made-up history with no coins left still held one. The
  model now has the app's own rule (a loss put off joins coins only when some are left), and "no coins, no cost" is proved (`run_sound`).
- `app_tax_mono` had Ontario's surtax for every province. It now covers every place, with Ontario's premium and the shrinking basic amount
  defined and proved (`ontarioPremium_mono`, `shrinks_anti`), and Alberta and Ontario 2026 as real cases.
- "The coins left keep the same average" is true only before a loss put off is added to their cost: said so.
- It found a fault in the app: coins given to a spouse within the 30 days left a loss counted that the law denies. The engine now counts
  them, and so does the model (`given`, `put_off_more`).

**Round 2: lock, once these were pasted in word for word, and they were.**
- The comments on `run` and `run_total` left out the loss that goes into a spouse's cost.
- The header and the public text didn't say that coins given to a spouse count as bought and as left.
- 20,000 random histories (76,179 sales) through the app's engine and a copy of this model: no difference in what counts, in what goes to the
  spouse, or in the coins and cost left.

What isn't proved, and is said so: the law itself, which purchases fall in the 61 days, what a spouse or the person's company buys, a coin
that changes its name, losses taken back three years, rounding, and the alternative minimum tax.
