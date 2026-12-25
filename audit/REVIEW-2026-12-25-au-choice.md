# Statement review: Australia, choosing which coins were sold (#67), 25 December 2026

Reviewed by an independent agent that didn't write the statements or the app's code, against the ATO's pages, the app
(`src/lib/engine/lots.ts`, `src/lib/report/au-choice.ts`) and its own ledger. One round on the statements.

## What was checked

- Each statement in `KanonProofs/AuChoice.lean` against its words: whether it says what they claim, whether any hypothesis can never
  hold, and whether the model matches the code (the list merged by what a coin adds, coins of unknown cost last at 0 with no half, the
  orders from each 1 July).
- The app against a ledger of the reviewer's own on 12,000 random histories, 13,304 figures on the buttons against the report after
  the choice, and 2,794 plans against the report.
- The law: the ATO's Guide to CGT ("Identifying shares or units sold") and its Tax Time sheet on shares. TD 33 and TD 33A were not read.
  The ATO's crypto pages say nothing of which coins count as sold: that coins follow the rule for shares is KANON's reading, and is said.

## Result

- `least_first_adds_least`, `dearest_first_is_least_first`, `queue_least_first`, `queue_perm`, `way_of_its_year`: they say what their words
  claim, none is vacuous, only Lean's three standard axioms. **OK to lock.**
- The reviewer added the end-to-end statement, `app_adds_least` (the app's list against any choice from the same lots, in any order), and
  proved it; it follows from the first four. The author of the rest read it against its words before it was taken in as written.
- Not claimed, and said on the page: that the least taxed coins give the smallest net gain for the year (losses come off other gains
  first: in 83 of 2,924 random years where the ways differ another way came to less), or the least tax over several years.

The words about the law on the site and in the PDF were corrected after this review; the statements didn't change.
