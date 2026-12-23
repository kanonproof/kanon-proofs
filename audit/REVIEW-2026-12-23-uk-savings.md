# Statement review: UK tax on savings interest (#61), 23 December 2026

Two independent reviewers (separate AI sessions that had not seen the work) checked the wording of every statement in
`KanonProofs/UkSavings.lean` against the code it describes (`kanon-app/src/lib/options/gb-interest.ts`), the law (ITA 2007
ss. 10, 12, 12A, 12B, 16, 25 and 35; GOV.UK, "Tax on savings interest") and the public sentences that rest on it.

**Round 1: don't lock.**
- The first theorems were true but too weak: a wrong band rate would have passed them.
- Above £100,000 interest also shrinks the Personal Allowance, so other income is taxed more. The app left that out, and
  showed too little tax. Now it is counted (`gbInterestCost` in the app, `cost` here), with `bill_cost`, `cost_mono`,
  `cost_eq_tax` and `cost_taper`.
- Added as the reviewer wrote them: `tax_zero_iff`, `tax_between`, `tax_basic`, `tax_higher`, `tax_additional`.

**Round 2 (another reviewer): lock, once these were made, and they were.**
- 34 wrong formulas were tried. Four got past every theorem: a Personal Allowance that shrinks from the wrong income or
  rounds the wrong way, and a Personal Savings Allowance lost only when other income alone is in the additional band. Now
  caught by `allowance_full`, `allowance_taper` and `tax_edge_top`.
- `tax_higher` covers every case where all that is taxed is in the higher band, as the public sentence says.
- The public sentences called this "the figure shown"; the screen shows the yearly rate left after it. They also say now
  whose other income it is: taxed at 20%, 40% and 45%, so not Scotland's bands, nor rent from April 2027.

The app's figures: 434 cases worked out by the Lean definitions are the app's own test, and a reviewer's own version,
written from the law, matched them and 200,000 more.

Not proved, and said so: the thresholds and rates (checked against GOV.UK; the 2027/28 savings rates are the Budget's, not
law yet), and that for 2026/27 the law's own order of allowances can give a little less tax.
