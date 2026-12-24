# Statement review: coins that came for nothing, and coins given away, in more countries (#62), 24 December 2026

The statements of #62 were first reviewed when they covered nine countries. They now cover fifteen: South Africa, Brazil, India, Nigeria, Thailand and
`other` (a country the app has no rules for) are new. An independent reviewer (a separate AI session that had not seen the work) checked every statement in
`KanonProofs/FreeCoins.lean` against the readings in `kanon-app/data/official/labels-more.md`, the app's own table
(`kanon-app/src/lib/money-map/labels.table.json`, equal to `scripts/FreeCoinsTable.lean` in all fifteen), and the public sentences that rest on it.

**Round 1: the code is right; don't lock until two sentences say what KANON books and what the law says apart. They do.**
- "A gift received is never income" isn't true of India's law for a gift over ₹50,000 from someone who isn't a relative: the comments and README row say that
  KANON books none and doesn't work that income out.
- "Coins given away are a sale only in ..." is the list of answers KANON offers: Nigeria, Spain and France can tax a gift given too, and the texts say so.

**Round 2: ready to lock** (`fork_where`, `sale_iff` and `loss_iff` changed with the new countries; the rest as before; only the usual three axioms).

Beside the proof, 30,000 random South African histories and 2,500 for each other new country, run through the app and through the reviewer's own model: no difference.
