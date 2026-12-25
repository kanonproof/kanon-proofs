# Review of #69 (bets on a prediction market): 25 December 2026

File: `KanonProofs/Bets.lean`. Two independent agents with their own copies, read only. The second read the statements the first had added.

| Round | What it found | What was done |
|---|---|---|
| 1 | Shares given for other answers' shares, and a Yes and a No merged, weren't covered, and the app lost their cost | `turn_keeps`, `turn_once`, `merge_side`; the app follows them |
| 1 | `apart` sounded as if it proved how the app books both rules | The words say what is proved and that the shares are at average cost |
| 2 | Three limits weren't named: average cost, a value the person gives, a merge of shares that cost nothing | Named in the text. **OK to lock** |

Not proved here, checked by the reviewers' own models: the app. 1,500 and 600 made-up histories with purchases, sales, merges and shares turned into
others: won less lost is the dollars, in the bets table and in the ledger.
