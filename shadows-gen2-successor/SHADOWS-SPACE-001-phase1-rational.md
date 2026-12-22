# SHADOWS-SPACE-001 — Phase 1 first deliverable

Rational-field Retain/certify checklist. Each supplied item below is either a partial recovery or a fiber counterexample. The arithmetic core is not derived.

This note does not close the unfinished-binary thirds item in `~/Documents/kanat-alexander-shadows-review.md`. It does not meet the Phase 1 acceptance criterion for a complete deriving construction.

## Sources

Retain and Guard text is the frozen elementary matrix in `Work/SHADOWS/kernel/frozen/build_shadow_matrix.py` and the same columns in `Work/shadow_ontology_replay/generated/operator_index.csv`. No separate whitepaper file with headings A.1–A.3 was found on disk. The diamond-audit contracts (handoff identity, distinct loan ownership, atomic unwind) live in `Work/shadow_ontology_replay/v2_composition.py` and stay in Phase 2.

Live catalog: `Work/shadow-prototype/data/Map.json`, 36 operators. Checked from `Work/shadow-prototype/backend` on 2026-12-21. For every lane of the ten operators below, the stored surface word, addressed wire, primitive op-string, and both ranks invert to the stored tree. That is a grammar and catalog match. It is not a C′ execution receipt.

The primitive op-string is not the whole history. Abstract `+`, `−`, `×`, and `/` share the frame `TDBRDBRBR`. The tag and arity bindings inside the addressed wire separate them.

## Checklist

Status is only for this deliverable. `open` means the item is still supplied at the interface.

| Tag | Entry | Retain | Guard | Catalog status |
|---|---|---|---|---|
| `RDDTDD` | `1` | Unit/seed identity | Declared seed | Supplied. No D/T word produces the first seed. See below. |
| `RDDDTT` | `−1` | Sign lane and unit identity | Declared signed ports | Same live receipt as `minus(1)`. The exchange is not recorded. See below. |
| `RDDTDT` | `2` | Binary source receipt when undo is wanted | One live seed | Named tag is a nullary call, frame `DBR`. The positive fan `D` then `R` is a separate live witness, not this surface word. |
| `RDTDTT` | `half` | Numerator, doubled denominator, phase scale when certified | Existing denominator nonzero | Open. Abstract word is one unary call. |
| `RDTTDD` | `minus` | Lane identities and phase sign when certified | Fixed sign interface | Fiber failure. `minus(1)` matches declared `−1`. See below. |
| `RDTTTD` | `sqr` | Shared input, sign lanes, product template | Typed template copies, not duplicate live ownership | See the fiber pair below. Not discharged. |
| `BD` | `+` | Both sources, sign lanes, common denominator | Nonzero input denominators | Numerator parents recovered. Right-denominator supplier is a fiber failure. See below. |
| `BT` | `−` | Operand order and cancelling contributions | Nonzero denominators | Open. Cancellation is visible in the word and invisible to the zero refusal. |
| `BB` | `×` | Template, fresh socket identities, signs | Dependent substitution, not a bounded fan word | Fiber failure. The receipt names one socket source. See below. |
| `BR` | `/` | Divisor identity and nonzero witness | Denominator or norm excludes zero | See the denominator fiber below. Not discharged. |

Inputs `x` (`RDDTTD`) and `y` (`RDDTTT`) stay supplied boundaries: exact port identity, typed input. They are called by the words below and are not derived here.

## Denominator guard — counterexample

Two different claims sit under one name.

**Packet cardinality is already in the grammar.** A parsed integer block is `DT*B`. `count_block` is `1 + (D count) + 2*(T count)`, so every block has cardinality at least 1. `surface("1/1")` is the packet `RBB` (denominator block `B`, count 1). `surface("2/2")` is `RDBDB` (denominator block `DB`, count 2). Both reduce to 1. The unreduced denominator is the block in the word. No extra guard bit separates them. `fan(0)` raises `ValueError` before any live split, and `install_bond` rejects an empty endpoint set. A zero-count denominator is not a live Return.

**The value-zero refusal is still supplied, and it drops retained history.** `engine.describe` rejects tag `BR` when the divisor value is 0. These three words all raise `ValueError: Division by zero` and produce no receipt:

| Divisor construction | Word for `1 / divisor` | What the word still contains |
|---|---|---|
| `1 − 1` | `BRBRRBTBB` | One binary cancellation of two unit packets |
| `2 − 2` | `BRBRRBTDBDB` | Cancellation of two binary fans |
| `(1 + 1) − (1 + 1)` | `BRBRRBTRRBDBBRRBDBB` | Cancellation of two sums |

The projected observable is the refusal. The three histories disagree on the cancelled word. The guard therefore does not restore operand order or the cancelling contributions that the `−` row retains. The same collapse is in the frozen quotient constructor: `Quotient(signed(1), signed(0))` and `Quotient(signed(1), Difference(fan(1), fan(1)))` both raise `ZeroDivisionError` on the integer readout, while `1/2 − 1/2` keeps numerator lanes `(2, 2)` and a nonzero denominator. Readout zero is not one construction.

No recovering D/T/B/R word is claimed for this guard.

## Shared input on `sqr` — unary word, and a fiber counterexample

**Recovering projection for one occurrence.** Abstract lane of `sqr`:

- Surface `RDTTTDRRRDDTTD`, cell `[5, 5, 0, 4]`, rank `195852`.
- Frame `DDBRBR`, cell `[2, 0, 2, 2]`, rank `1`.
- Addressed history: `D(0)`, `D(1)`, `B(owner 1, endpoints 3, 4)`, `R(1)`, `B(owner 0, endpoints 1, 2)`, `R(0)`.
- Restoration: one `sqr` call whose only argument is one `x` call. The kernel aliases that one binding into both product sockets (`c, d = a, b` in `kernels.kernel`).

That projection keeps a single operand occurrence. It does not keep sign lanes or the product template's constructor.

**Fiber counterexample inside the same catalog entry.** Geometric lane of `sqr`, formula `(x × x)`:

- Surface `BBRRRDDTTDRRRDDTTD`, cell `[6, 4, 2, 6]`, rank `161387652`.
- Frame `TDBRDBRBR`, cell `[2, 1, 3, 3]`, rank `1171`.
- Two `x` calls, targets 1 and 2, bonds `(4, 5)` and `(6, 7)`, then `×` at owner 0 with endpoints `(1, 2, 3)`.

On a positive rational `x` the two lanes name the same square. Occurrence count is 1 in the abstract word and 2 in the geometric word. A frame that keeps only the operator name and the numeric square does not recover shared-input identity.

**Template copy drops a second distinction.** `copy_plan` rebuilds nonempty branches as a D/T fan and keeps no operand identity. `fan(2)` is `D(unit, unit)`. `bind(unit, unit)` reads as 2 and is a `B` node. `copy_plan` sends both to the same `D(unit, unit)`, and `product` of either template with `fan(2)` is one cached recipe of readout 4. The product word does not say whether the second factor was a double or a bond. Separately, `Live.install_bond` accepts two owners on the same leaf set, so the guard text "not duplicate live ownership" is not the bond rule.

The v0.2 witness `native_complex_sqr` multiplies Python integers and assembles a fresh fan of the result. It does not replay the unary surface word. It is not evidence that the catalog history retains the shared input.

## Live bonds for `+` and `×`

Checked on 2026-12-21 in two carriers. No C′ compiler receipt was produced.

The shadows-v3 carrier is `history.replay` in `Work/shadow-prototype/backend/history.py`. It lowers a grammar term to a live seed-and-bond stream and checks the signed readback. The graph carrier is `run_scope` in `Work/shadow_ontology_replay/frozen/shadow_nested_word.py`, on the same `Live` rules. Inputs are the packets `1/2` (`Atom("B","DB")`) and, where order matters, `2/4` (`Atom("DB","TDB")`). Both reduce to 1/2.

`borrow` replays `right.template` on each vertex in `left.live`. It does not read `right.live`. Addition uses that borrow three times: left numerator against the right denominator template, right numerator against the left denominator template, and left denominator against the right denominator template. Multiplication uses it twice, both times with the left packet as the sockets and the right packet as the template.

Undo of a successful scope is `owner_cycle` on both result owners, `close_products`, then `return_plan` on every source root that still holds a fan. In every case below that returns `state(w)` to the six seeds from before `load_atom`. `state == loaded` is false. The bare restored terminals do not still display the two loaded packets. The distinction, when it exists, is in the bonded receipts.

### Addition keeps both numerator occurrences

Graph for `1/2 + 1/2`. Roots: left `(0, 1)`, right `(2, 3)`, result owners `(4, 5)`.

| Step | Address | What it owns |
|---|---|---|
| Load | left numerator `{0}`, left denominator `{6, 7}`, right numerator `{2}`, right denominator `{8, 9}` | Two packets, equal value, distinct vertices |
| Split | `D(0) → {10, 11}`, `D(2) → {12, 13}`, `D(6) → {14, 15}`, `D(7) → {16, 17}` | Receipt parents |
| Bond | owner `4` on `{10, 11, 12, 13}`; owner `5` on `{14, 15, 16, 17}` | Union of the new exits |
| Readout | `4/4 = 1` | Equal to `1/2 + 1/2` |

Restoration while the bond is held: receipt parent `0` is the left numerator root and its exits are `{10, 11}`; parent `2` is the right numerator root and its exits are `{12, 13}`. Those two parents differ even though both packets read as `1/2`. Owner `4` holds the union.

Swapping the two equal packets keeps the bond endpoint lists and changes the parents to `(2, {10, 11})`, `(0, {12, 13})`, `(8, {14, 15})`, `(9, {16, 17})`. The bond endpoints alone do not say which source is which. The receipt parents do.

The right denominator vertices `{8, 9}` are not product-receipt parents and are not bond endpoints. The full source role for `+` is not discharged. The next section isolates that lane.

The shadows-v3 stream for the same value agrees on the numerator count. `history.replay` of `BD` on two `1/2` packets returns seeds `[0, 0, 2]`, ports `(4, 4)`, word `DBDBBDDDB`, and events `D(0)`, `B(3 → 3, 4)`, `D(1)`, `B(5 → 5, 6)`, `B(3 → 3, 4, 5, 6)`, then one denominator seed. Two lane-0 seeds are present. One denominator seed is present. `1/2 + 2/4` and `2/4 + 1/2` produce different words (`TDBDDDBBDTDTDB` and `DDDBTDBBTDDDDDB`) and the same reduced value `1`.

### Multiplication does not keep both sources

Graph for `1/2 × 1/2`, same roots and owners.

| Step | Address | What it owns |
|---|---|---|
| Load | left `{0}` and `{6, 7}`; right `{2}` and `{8, 9}` | Two equal packets |
| Split | `D(6) → {10, 11}`, `D(7) → {12, 13}` | Only left denominator sockets |
| Bond | owner `4` on `{0}`; owner `5` on `{10, 11, 12, 13}` | Left numerator vertex, plus the new denominator exits |
| Readout | `1/4` | Equal to `1/2 × 1/2` |

Receipt parents are `6` and `7`. The right vertices `{2, 8, 9}` do not appear. Swapping the packets moves the socket side: numerator bond `{2}`, parents `8` and `9`. That records which packet was the socket. It still omits the other packet.

Fiber pair, same receipt. Retarget the right packet onto vertices `{4}` and `{5}` and keep templates `B` and `DB`. `run_scope` for `BB` returns the same value, the same bonds, and the same receipts as the untouched right packet:

- readout `1/4`
- numerator endpoints `{0}`
- denominator endpoints `{10, 11, 12, 13}`
- receipts `(6, {10, 11})`, `(7, {12, 13})`
- owners `4` and `5`

The two right-hand live sets are `{2, 8, 9}` and `{4, 5}`. The receipt matches. It does not determine the right occurrence.

The shadows-v3 stream matches this shape. `history.replay` of `BB` on two `1/2` packets returns seeds `[0, 2]`, ports `(1, 4)`, word `BDDDB`, and events `B(0 → 0)`, `D(1)`, `D(2)`, `D(3)`, `B(4 → 4, 5, 6, 7)`. One numerator seed. The recipe tree is `B(U, E)` on the positive numerator lane, not two source fans. `1/2 × 2/4` and `2/4 × 1/2` differ as words (`DBDTDTDB` and `DBTDDDDDB`) because the templates differ. Equal templates do not leave two occurrence ids.

Source-role and fresh occurrence for `×` stay supplied. The failure is the template borrow, which is the same distinction already seen for `sqr`.

### The right denominator under `+` is not recorded

`borrow` reads `right.template` and `left.live`. For the common denominator it replays the letters `DB` on vertices `{6, 7}`. It never reads the live set of the packet that supplied those letters.

The load of root `3` does leave a fan `(3, {8, 9})` in `w.fans`, and those vertices stay terminal. That fan is the earlier `load_atom` split. It is not a parent or an endpoint of the addition. Replacing the supplied right-denominator set with `{4}`, with `{5}`, with `{8}`, or with `{2}`, and keeping the template `DB`, leaves every product parent, every bond endpoint, and the whole fan table unchanged:

| Claimed right denominator | Product parents | Bond endpoints | Fans |
|---|---|---|---|
| `{8, 9}` | `(0,{10,11}), (2,{12,13}), (6,{14,15}), (7,{16,17})` | owner `4` on `{10,11,12,13}`; owner `5` on `{14,15,16,17}` | `(0,{10,11}), (1,{6,7}), (2,{12,13}), (3,{8,9}), (6,{14,15}), (7,{16,17})` |
| `{4}` | same | same | same |
| `{5}` | same | same | same |
| `{8}` | same | same | same |
| `{2}` | same | same | same |

A second loading makes the same point with two real `DB` fans. Roots `3` and `6` are both split by `DB` before the call, giving exits `{9, 10}` and `{11, 12}`. Passing either exit set as the right denominator, with the same template, yields one Live state:

- product parents `(0,{13,14}), (2,{15,16}), (7,{17,18}), (8,{19,20})`
- owner `4` on `{13,14,15,16}`, owner `5` on `{17,18,19,20}`
- fans `(0,{13,14}), (1,{7,8}), (2,{15,16}), (3,{9,10}), (6,{11,12}), (7,{17,18}), (8,{19,20})`

The two suppliers differ. Every receipt parent and every bond endpoint agrees. No extended field already kept by `Live` — product receipts, bonds, or the fan table — says which packet supplied the right denominator.

Swapping the equal packets does change the product parents of every loaded cohort. The denominator parents move from `{6, 7}` to `{8, 9}`, and the numerator parents exchange exits. The bond owners and the bond endpoints stay the same lists. That swap distinguishes which cohort was used as sockets. It does not record the template supplier, which is the cohort the swap leaves out of the product parents.

The same borrow is why `×` already fails. Its receipt names the left sockets only. Retargeting the right packet onto `{4}` and `{5}` left that receipt unchanged. The multiplication item stays the counterexample already recorded above.

No C′ receipt was produced for this check.

## Declared seed

Checked on 2026-12-21 with `Live.seed` / `Live.split` / `Live.return_fan` and with `history.replay`. No C′ receipt was produced.

`split` raises `ValueError: D/T need a live terminal parent` when no seed has been allocated. A binary round trip does not replace that seed. One seed, then `D` to exits `(1, 2)`, then `R` of that receipt, returns the snapshot `terminal {0}`, empty fans, empty bonds. That snapshot equals the snapshot of a world that only called `seed()`. The return deletes the receipt, so the final projection does not recover a prior D/T word.

While the fan is open, the exits are allocated by `seed()` inside `split`. They require the parent seed. They are not a unit constructed before any seed.

`history.replay` of the constant `1` returns seeds `[0, 2]`, ports `(1, 1)`, recipe `UEUE`, and an empty event list. The unit is two supplied lane labels. No D or T runs.

The addressed frames of `1` and `−1` are the same skeleton: `D(0)`, `B(0 → 1, 2)`, `R(0)`. The tag bindings are `RDDTDD` and `RDDDTT`. Dropping the tag leaves one frame. That smaller projection does not recover the unit.

Every use of the unit in these carriers still starts from a supplied seed.

## Signed-lane exchange

`minus` on a signed pair is `a[::-1]` in `history.ports`. `Difference.neg` swaps the two recipe fields. Neither call writes a fan, a bond, or an owner.

`history.replay` of declared `−1` and of `minus(1)` both return seeds `[1, 2]`, ports `(-1, 1)`, recipe `EUUE`, and no events. The streams match. The receipt does not say that a positive occurrence was exchanged, and the positive lane is not present to recover.

The same collapse happens for a fan. Declared `2` has seeds `[0, 2]` and one event `D(0)`. `minus(2)` has seeds `[1, 2]` and the same event `D(0)`. The seed vector names the lane the fan sits on after the rewrite. It does not name the lane it left, and it does not add an exchange owner.

A mixed pair separates the recipe from the live receipt. `minus(2 − 1)` and `minus(2) + 1` both return seeds `[0, 1, 2]`, word `BBDBBB`, ports `(-1, 1)`, and the events `B(0 → 0)`, `B(0 → 0)`, `D(1)`, `B(3 → 3, 4)`, `B(3 → 3, 4)`, `B(2 → 2)`. The recipe bytes differ (`BBEEBEUBBDUUEBEEBUEBEE` and `BBEEBUEBBEDUUBEEBUEBEE`). One tree is the lane swap of a sum whose double sits on the positive side. The other builds the double on the negative side and adds a positive unit. Every live receipt field agrees. The receipts do not say which lane was exchanged.

On the graph, relabeling the lanes leaves `state(w)` unchanged. A bond installed on the positive exits stays on those vertices. Post-exchange ownership is the old owner. The original lane is only the caller's claim.

Signed-lane exchange stays supplied.

## Phase 1 checklist

Every Retain/Guard item in the ten-operator table now has a recorded result. None of the supplied items is fully discharged:

| Item | Result |
|---|---|
| Declared seed | Supplied. Return erases the only D/T receipt, and the bare seed matches that projection. |
| Signed lanes and lane exchange | Supplied. `minus(1)` and declared `−1` have one receipt. |
| Denominator guard | Fiber. Three cancelled words, one refusal. |
| Shared input on `sqr` | Fiber. One occurrence versus two, and the template copier. |
| Both numerator sources under `+` | Recovered by receipt parents when the values match. Bond endpoints do not carry the distinction. |
| Right-denominator supplier under `+` | Fiber. Distinct suppliers, one Live state. |
| Source role and fresh sockets under `×` | Fiber. The receipt names the left sockets only. |
| Template versus clone | Open for the binary operators in the same sense as `sqr` and `×`: borrow copies letters and drops the supplier's vertices. |

Phase 1 is exhausted as an inventory. It is not closed as a derivation. Phase 2 can open on the diamond contracts. It was not run here.
