# Statement review, 23 December 2026: gifts and losses (#58), joined and split rows (#59)

Reviewer: an independent AI reviewer (a fresh agent, read-only, given `KanonProofs/Gifts.lean`, `KanonProofs/Joined.lean`
and README rows 58 and 59 on `claude/gifts-and-joins`), checking each of the 29 statements against kanon-app
(`src/lib/engine/lots.ts` `giftBasis`, `src/lib/money-map/labels.ts`, `src/lib/report/report.ts`, `src/lib/money-map/join.ts`,
`src/lib/money-map/edits.ts`, `restOf` in `src/app/money/Transactions.tsx`) and the law as read in kanon-app's
`data/official/gifts-losses.md`. The proofs were not judged (Lean checks them).

**Round 1.** 28 of 29 statements OK; changed since:
- `leaves_with_its_cost`: its first half was true of any numbers, and giving all the coins away was left out. Restated.
- Comments that claimed more than the statement: `in_parts` (only at the same price per coin), `apart_is_the_family_loss` (the
  day's family gifts taken together, not person by person), `still_theirs`, `moved_little` (coins given earlier that day
  count later than they left), `split_value` (unless a part has its own value), and a header line on nothing being sold before
  it is held. README rows 58 and 59 narrowed the same way.

**Round 2.** All 29 statements (22 in Gifts, 7 in Joined) OK to lock. Two header lines narrowed further to the README's wording.

**Law confirmed by the reviewer:** IRC 1015(a), 26 CFR 1.1015-1(a)(2) (its $95,000 example gives neither gain nor loss), IRS digital
asset FAQ 76 to 78, TCGA 1992 s.18(3), HMRC CG14561. **KANON's readings, not stated by a source:** the holding period from the
day of the gift when a loss counts from the value that day (consistent with IRC 1223(2)), and netting a day's gifts to several
relatives together.

**Limit of the lock:** it fingerprints theorem statements only. A later edit to a definition they use (`costUsed`, `day`,
`does`, `gave`, `fits`) isn't caught by it and needs its own review.
