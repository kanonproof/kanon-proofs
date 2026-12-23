# Review of #44 after South Korea moved its tax to 2029 (23 December 2026)

Act No. 22151, published on 22 December 2026, moved the start of the virtual-asset income tax from 1 January 2027 to
1 January 2029, and the day a coin held before the start is valued from 31 December 2026 to 31 December 2028. The text was
read on the Korean government's law site (law.go.kr, Income Tax Act as amended by Act No. 22151): art. 37 (5) (the higher of
the value on 31 December 2028 and what was paid), art. 64-3 (2) (₩2.5 million off, 20%), art. 46-3 (a reported net loss made
from 2029 on comes off the next three years), and addenda art. 5 of Act No. 17757 as amended (sales from 1 January 2029).

What changed in `KanonProofs/Korea.lean`: `startYear` is 2029, `before_2027` and `from_2027` are now `before_2029` and
`from_2029`, and `deemedCost` is against the end-of-2028 value. No proof changed otherwise.

An independent agent, which had not written them, compared the six theorems with the README row, the app's public wording in
English and Portuguese, and the app's engine (`src/lib/engine/kr.ts`), and found them right to lock. It confirmed the act's
number and date and the 2029 start for itself; the articles above it took from the reading described here.

## The lock did not see definitions

The same review found that the statement lock fingerprinted only the theorems' own words. `startYear` went from 2027 to 2029
and `monotone`, `marginal` and `sale_tax` passed as unchanged, though they now say something else. `scripts/proofs.py` now
fingerprints every definition as well (`def`, `abbrev`, `structure`, `inductive`, `class`, `instance`, `variable` and the
like). The definitions locked today are the ones in the sources when their theorems were reviewed: apart from `Korea.lean`,
no Lean file has changed since the last lock.
