# Statement review, 30 November 2026: Spain permutas (PER-1 to PER-11)

Reviewer: an independent AI reviewer (a fresh agent, read-only, given `KanonProofs/SpainPermuta.lean` on
`claude/spain-permuta` at 01db4ab, and kanon-app at 40ed1db: `src/lib/money-map/map.ts`, `src/lib/engine/lots.ts`,
`src/lib/engine/es.ts`, `src/lib/report/es.ts`, `src/lib/report/es.test.ts`; sections 1-5 also against 5148f18, the
commit their line numbers cite), checking each of the 51 statements the lock lists as new against the code it cites
and the law: LIRPF art. 37.1.h (a permuta at the higher of the value given and the value received), art. 35 (costs
paid by the seller come off the sale value, acquisition costs go on the cost), art. 33.5.e (a loss put off only when
the same coin is bought again within the year after the sale), DGT V0612-26 (one token is one crypto, so a change of
token is a permuta). The proofs were not judged (Lean checks them); `proofs.py gate` passes (703 theorems, standard
axioms only).

## The modelling note for PER-11 (report/es.ts:293-323)

`esHeldLots` takes the holding's own token's lots while coins are needed (lines 313-314), then, each time, the other
token whose next lot has the oldest `acquired` (line 316: a stable `Array.sort` on the queue heads, so a tie goes to
the token listed first in `group`), and coins still needed arrive at cost 0 (line 320). Each queue comes from
`runLedger`'s `open`, `Book.live()`, already oldest first (`byFifo`), and a partial take leaves the head's day
unchanged, so every queue stays oldest first. A greedy k-way merge of sorted queues with ties to the earlier queue is
exactly the stable sort of their concatenation, which is `oldestFirst` (`List.mergeSort` with `≤` on `acquired`,
stable). The note matches. (The function is in `src/lib/report/es.ts`, not `src/lib/engine/es.ts`; the citations say
only "es.ts".)

## Each statement

PER-1 (map.ts permuta branch; LIRPF 37.1.h, 35)
- worth_both: OK (37.1.h, the higher of the two; map.ts:697 at 40ed1db).
- worth_from_only: OK.
- worth_to_only: OK.
- worth_none: OK as the app (sold for 0 and flagged "none", map.ts:706); the 0 is the app's flagged stand-in, not a
  value the law gives.
- getD_nonneg: OK (helper).
- worth_eq: OK.
- worth_ge: OK.
- fee_split: OK (art. 35: the fee once, part off the proceeds, the rest on the new cost; `offSale = min(fee × share, V)`).
- fee_spain: OK (Spain is the default rule, `share` 1, map.ts:387).
- proceeds_mono: OK.
- worth_mono: OK.
- run_append: OK (helper).
- sale_takes: OK (helper).
- permuta_spec: OK. `runLedger` runs a day's acquisitions before its disposals (lots.ts:141, 152); the model runs the
  disposal first, which changes nothing here since the two pools differ.
- permuta_no_fee: OK.
- permuta_sorted: OK.

PER-7
- gain_mono: OK.

PER-2 (map.ts same-token move)
- same_key_no_sale: OK (the gap is "f", or "u" with no price; never "s").
- same_key_keeps: OK (transfer of `min(toQty, qty)`, nothing in the same wallet; not vacuous, `Reach` and the bounds
  hold together).

PER-4 (art. 33.5.e)
- eligible_same_key: OK (same `esKey`, from the sale's day to the same day a year later; never before the sale's day;
  matches engine/es.ts:228-229 and the law's "año siguiente").
- matchLoss_other: OK (helper).
- other_key_defers_nothing: OK (WETH bought after an ETH loss puts nothing off, V0612-26 with 33.5.e).
- permuta_release_conserves: OK (engine/es.ts:246-260).
- permuta_release_share: OK (a permuta is a transmission, so the coins bought again count their share as they go).

PER-5
- whole_step: OK.
- chain_gains: OK. Checked against `runLedger`'s same-day order (acquisitions first): with `Whole` the FIFO picks and
  gains are the same.
- chainGains_sum: OK.

PER-6 (es.test.ts)
- eth_weth_wrap: OK (test 328-340: 3,000 / 1,000 / 2,000; WETH at 3,000).
- vault_deposit: OK (342-354: 950 × 1.06 = 1,007, gain 7).
- eth_reth_round_trip: OK (313-326: 2,000 and 680, ETH 1.15 at 3,680).
- one_side_priced: OK (375-399: 2,100 and -1,000).
- partial_wrap: OK (414-425: lots 1 and 0.5, gain 1,650, 500 counted, 500 waiting; the part is given, not built by
  `washLoss`, as the docstring says).

PER-8 (map.ts:460, 653, 684)
- swap_total_spain: OK (37.1.h; with no money, `max(inValue, outValue)` comes before the minted branch).
- swap_total_minted: OK.
- swap_priced: OK, though true by unfolding `pricedFlag`: its content is that the flag never reads `mintedFor`,
  which matches map.ts:684.
- lp_deposit: OK.
- same_tx_pair: OK.
- same_tx_iff: OK. Note: it models only the `else if` branch; a pair with different `assetKey`s is a swap in every
  country by the branch before. In Spain the two together are "some `esKey` differs", since `esKey` is never coarser.

PER-9 (map.ts:697-708)
- bridge_permuta: OK (sold on `day(h.from.time)`, bought on `day(h.to.time)`, both at `V`; `runLedger` sorts by date,
  so the sale runs on the day sent).
- bridge_no_gap: OK.
- bridge_same_day: OK.

PER-10 (map.ts:121-144, 861-877; lots.ts:190-232)
- keyAt_spec: OK (map.ts:144, `day < since` the old key; from the day, or no time, the coin).
- sell_whole: OK (helper).
- foldl_add_mem: OK (helper).
- upgrade_carry: OK in substance; wording. `carry` keeps each lot's `seq`, but `runLedger` gives a slice that arrives
  as another coin its lot's root and a new step (lots.ts:230-231). No FIFO order differs in any reachable book (in
  Spain's ledger only `esUpgrades` makes such transfers, so no lot of the coin shares a root with a lot carried over,
  and the new steps keep the carried lots' order), but "each lot arrives with its own ... place" and the `carry`
  docstring's "place" are not what the code does. Fix: say "day, coins and cost, and its place among the lots carried
  over" and add this to the header's departures. The carry's line is map.ts:876, not 880.

PER-11 (report/es.ts:293-323)
- takeL_cons: OK (helper).
- takeL_qty: OK.
- takeL_own: OK.
- takeL_then: OK.
- oldestFirst_spec: OK (see the note above).
- heldLots_spec: OK.

## Citations to refresh (docstrings only; the lock hashes statements without comments)

- Sections 1-5 cite map.ts lines at 5148f18 (607-629, 575); at 40ed1db they are 686-718 and 653. The logic is the same
  apart from the bridge dates, which section 7 covers.
- PER-11's "es.ts" is `src/lib/report/es.ts`.
- `carry`: map.ts:876.

No statement is vacuous; every hypothesis set is met by a case in section 5 or by a plain book. The problems are
wording only and do not change any statement.

OK to lock
