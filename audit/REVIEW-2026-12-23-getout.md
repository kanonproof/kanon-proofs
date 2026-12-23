# Statement review: Get money out (#60), 23 December 2026

An independent reviewer (a separate AI session that had not seen the work) checked the wording of every statement in
`KanonProofs/GetOut.lean` against the code it describes (`kanon-app/src/lib/exit/getout.ts`) and against the public
sentences that rest on it. Two rounds.

**Round 1: don't lock.**
- "The money adds up" rested on `first + (amount - first) = amount`, true of any two numbers.
- "The second day only sells what the first left" was an assumption, not a conclusion.
- "Two sales in one year are taxed together" only said `a + b = b + a`.
- Now: each day's sale is modelled lot by lot in an order of its own (`sellDay`, `sellCoins`), and the claims are proved
  with nothing assumed of the plans but that a day names no lot twice.

**Round 2: lock.** Every statement approved. Two public sentences still said more than was proved:
- Brazil's page has the same name but runs other code (#32), so the text says it isn't covered here.
- The proofs of the money were in pieces that didn't join up, so `takes_all`, `last_raises`, `same_share_raises` and
  `two_days_left` were added, as the reviewer wrote them.

Not proved, and said so: that no cheaper plan exists, each country's tax rules (their own rows), the same income every
year, or tomorrow's prices. Two simplifications make the tax shown the higher: a German loss next year going back to this
one, and Italy's older losses next year, are left out.
