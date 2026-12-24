# Statement review: South Africa, 45 days (#66), 24 December 2026

An independent reviewer (a separate AI session that had not seen the work) checked every statement in `KanonProofs/ZaWash.lean` against the law
(Eighth Schedule, paragraph 42; SARS's Comprehensive Guide to CGT, 9.6; its draft guide to crypto assets, 3.2.2 and 3.2.7), the code it describes
(`kanon-app/src/lib/engine/za.ts`, `baseCost` with `wash`) and the public sentences that rest on it. 60,000 random histories run through the app and through
the reviewer's own model: no difference in what counts, what is put off, or what is held.

**Round 1: don't lock, until these are in as written. They are.**
- "A gain is never touched" had no theorem: `gain_counts` says it, and the comment on `put_off_only_losses` now claims only what it proves.
- That a coin bought after a loss takes it and no other was only in the definition: `bought_after_takes_one` says it.
- SARS works its third example in three ways; only first in, first out is proved. The texts say so.

**Round 2: ready to lock** (all 14 theorems, only the usual three axioms).

What isn't proved, and is said so: that a day's sales are taken together and that a coin bought before must still be held at the end of that day are KANON's
readings; coins that change name, coins that left with no sale, amounts split between coins, purchases by connected persons, and rounding are left out.
