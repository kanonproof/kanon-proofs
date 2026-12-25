# Review of #68 (coins given away, Spain and France) and of #62's table with them: 25 December 2026

Files: `KanonProofs/GiftsGiven.lean` (new) and the changed part of `KanonProofs/FreeCoins.lean`. Reviewer: an independent agent with its own
copies of the app and of the Lean files, read only. Three rounds.

| Round | What it found | What was done |
|---|---|---|
| 1 | `unknown_after` promised every later sale but proved only the moment after the gift | `unknown_from_then_on`: every sale after it, whatever comes between |
| 1 | "A gift never lowers the year's result" isn't true of a loss put off earlier that counts when those coins are given | The words say so (site, README, Lean comment); the theorem is about the gift itself |
| 1 | `at_least_net`'s words spoke of tax | They speak of the gain that counts |
| 2 | Nothing | All eleven statements of `GiftsGiven.lean` and `sale_iff` with the new table: **OK to lock**. Only Lean's standard axioms, none vacuous |

Not proved here, checked by the reviewer's own models instead: the app's engines. Spain, 12,000 random histories with gifts, sales, put-off
losses and losses carried on: no difference. France, 10,000 with everything at different moments: no difference; and 12,000 where several
things at one moment must give what the same steps give a second apart: 1,176 of 6,000 differed before the reviewer's fix, none after.

The law was read, not proved: `kanon-app/data/official/labels-more.md`, "Spain and France". Open there: which boxes of the Renta a gift of
crypto goes in (no official page found), and one coin bought at different times (KANON counts each purchase's coins on their own).
