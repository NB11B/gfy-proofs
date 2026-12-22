# SHADOWS-SPACE-001 — Phase 4 regime classification

Phases 1, 2, and 3 are closed as inventories and open as derivations. This note reads the locked 11-component vector in `SHADOWS-SPACE-001-phase3-analytic.md`. It does not edit that file, the five supplied seeds, the `H0`/`H1` pointers, or the vector. It does not add a D/T/B/R word, a C′ receipt, a stage table, a retained-receipt map, or an owner-to-stage index. No seed is discharged here.

The vector, in name order, is

`(1/162, 1/18, -2/45, 1/180, 4061/6432, 667717159/1020366720, 4, 17/18, 1303/1206, 289/324, 42436/40401)`.

## Three channels

Width and norm stay off the Hausdorff channel. A negative width component meets its tolerance. A positive width component misses it. A positive norm component is the passing `norm.lo`. The paired failing history on that component is `0`.

| Channel | Components | What the two histories separate | Gate question answered by the record |
|---|---|---|---|
| Hausdorff (6) | `E1.sine`, `E1.cosine`, `E2.order`, `E3.sign`, `E4.cosine`, `E4.cosh` | Endpoint gap between `H0` and `H1` | `E1` is a next-term bracket shift. `E2` and `E3.sign` are order and sign translations. `E4.cosine` and `E4.cosh` are the gaps between a separated enclosure and one that meets zero. |
| Width, tested − threshold (2) | `E1.width.loose` (`-2/45`), `E1.width.strict` (`1/180`) | One fixed cosine width against two thresholds | The proof stays the bracket `[17/18, 1]`, width `1/18`. Only the threshold moves: `1/10` meets, `1/20` misses. |
| Norm, tested − threshold (3) | `E3.norm` (`4`), `E4.norm.cosine` (`289/324`), `E4.norm.cosh` (`42436/40401`) | A positive norm against `0` | `> 0` is the passing history. `0` is the failing history: `DomainError: zero divisor` for `E3.norm`, and `Unresolved` with `norm.lo <= 0` for the two `E4` norm components. |

## The eleven components

Each class name cites the `H0`/`H1` pair already written under that component in the Phase 3 note.

| Component | Channel | Class | `H0` | `H1` |
|---|---|---|---|---|
| `E1.sine` | Hausdorff | Bracket remainder | Sine `[53/162, 1/3]`, next term `-1/162`. `verify_trig` accepts it. | `[26/81, 1/3]`, next term `-1/81`. `CertificateError: incorrect trig sums or tails`. |
| `E1.cosine` | Hausdorff | Bracket remainder | Cosine `[17/18, 1]`, next term `-1/18`. Accepted with the sine above. | `[8/9, 1]`, next term `-1/9`. The same `CertificateError`. |
| `E1.width.loose` | Width | Tolerance comparison | Width `1/18` of `[17/18, 1]`. | Threshold `1/10`. Difference `-2/45`. The fixed proof meets it. |
| `E1.width.strict` | Width | Tolerance comparison | The same width `1/18`. | Threshold `1/20`. Difference `1/180`. The fixed proof misses it. |
| `E2.order` | Hausdorff | Sign translation | `sinh(1/3)` at 4 bits returns `[7/24, 2185/6432]` from `exp(1/3) = [4/3, 67/48]` minus `exp(-1/3) = [48/67, 3/4]`. | The same two proofs swapped return `[-2185/6432, -7/24]`. The original output on that tree raises `CertificateError: changed interval or phase receipt`. |
| `E3.sign` | Hausdorff | Sign translation | Real part after division by `2i`: `[3606497/11022480, 2337010057/7142567040]`. | The same difference divided by `-2i`: `[-2337010057/7142567040, -3606497/11022480]`. Both share `exp(0) = [1, 1]`. |
| `E3.norm` | Norm | Zero guard | Divisor `2i`, norm `4`. | Divisor `0`, norm `0`. `DomainError: zero divisor`. |
| `E4.cosine` | Hausdorff | Guard-truncation gap | Cosine `[17/18, 1]`. `over` of sine `[53/162, 1/3]` returns `[901/2916, 108/289]`. | Cosine `[0, 1]`. `Unresolved: division enclosure does not separate the divisor from zero`. |
| `E4.cosh` | Hausdorff | Guard-truncation gap | Cosh `[206/201, 103/96]`. `over` of `[7/24, 2185/6432]` returns `[1792/6901, 146395/421888]`. | Cosh `[-1/18, 103/96]`. The same `Unresolved`. |
| `E4.norm.cosine` | Norm | Zero guard | `norm.lo` of `[17/18, 1]` is `289/324`. | `norm.lo` of `[0, 1]` is `0`. |
| `E4.norm.cosh` | Norm | Zero guard | `norm.lo` of `[206/201, 103/96]` is `42436/40401`. | `norm.lo` of `[-1/18, 103/96]` is `0`. |

`E2.order` and `E3.sign` are translations by the negative of the endpoint sum: `4061/6432` and `667717159/1020366720`. Those two rationals stay on the Hausdorff channel. They are not width readings and they are not norms.

## What sits upstream

A downstream seed stays supplied while an upstream seed is open. The order below is read off the Phase 3 witnesses and the Phase 1 and Phase 2 fibers. It is not a derivation order.

Phase 1 constraints sit in front of any later analytic extension:

- Signed lanes and lane exchange are one receipt for `minus(1)` and declared `-1`. The branch test `y < 0` and the sign of `i` in `E3.sign` call a sign the receipt does not store.
- The denominator guard is one refusal for three cancelled words. `E3.norm` is that zero test on a divisor norm.
- Operand order and the right-denominator supplier are not in the Live receipt. `E2.order` is that missing order on two exp proofs.

Phase 2 constraints sit in front of any proposal that adds storage:

- Handoff identity, owner isolation, and atomic refusal are host tables, not fan receipts.
- `return_fan` deletes the receipt. No table the success path updates still holds it.
- A stage table, a retained-receipt map, or an owner-to-stage index was not opened.

Inside Phase 3, upstream runs toward the trig vector:

1. Series tail. `exp_tail` and `ln_tail` build the intervals on the shared magnitude proofs. The branch proofs `exp(0) = [1, 1]` and `ln(1) = [0, 0]`, the `LogProof` moduli, and the exp bounds inside `E2.order` all use that formula. The width channel is the same stop bit: a fixed proof, two thresholds. `exp(1)` at 3 terms has width `5/96`, which meets `1/10` and misses `1/1000`.
2. Alternating arctan remainder. The 1-term bracket `[505/162, 10/3]` is the π slot on the negative branch and inside `make_log` at tolerance `1`. The `E1` pair is the same next-term bracket on sine and cosine. The tail formula does not call `atan_bound`, and `atan_bound` does not call `exp_tail`. Each is a root. Both are upstream of the branch bit and of the bracket class.
3. Separation from zero. The decision is the host comparison, made before the series object is read. It is upstream of the branch refusal at `y = 0`, of `E3.norm`, and of both `E4` guards. The `LogProof` carried beside that decision already contains the arctan π seed. The separation bit does not.
4. Branch bit. It is downstream of the tail (the shared exp and ln proofs), the arctan remainder (`π` is present only for `y < 0`), separation (`y = 0` is refused first), and the Phase 1 sign.
5. Trig certificate. `E1` is downstream of the arctan bracket and of the tail's stop bit. `E2` is downstream of the tail (the two exp intervals) and of the Phase 1 order gap; its trig field is `None` because phase `0` selects the quarter-turn table. `E3.sign` is downstream of that same magnitude proof and of the Phase 1 sign. `E3.norm` and `E4` are downstream of separation and of the Phase 1 denominator guard.

The positive-quadrant sentence on `pi_bound` stays the comment recorded with the arctan remainder. It is not a sixth seed.

## Extension gate

A later note may propose one extension. This file does not propose one. The proposal is outside the frozen D/T/B/R set only when all six of the following hold:

1. It is labeled an extension. It does not edit the Phase 1–3 notes, the locked vector, or the frozen carriers.
2. It names exactly one seed. Every other seed stays supplied.
3. Every upstream seed it reads is passed in as a named host input. The proposal does not claim to derive that input.
4. The extended receipt separates the recorded `H0` from `H1` on the retained distinction. A receipt that matches only the value fails the gate. Width and norm stay off the Hausdorff channel.
5. It does not add a stage table, a retained-receipt map, or an owner-to-stage index.
6. The named seed is a root in the order above, or every root it depends on is an explicit host input in the same proposal.

A seed that has no such proposal is retained as host input.

| Seed | Verdict | Why the gate does not open it here |
|---|---|---|
| Series tail | Retained as host seed | Root. The diverging piece is the closed formula and the width comparison. No upstream word produces either. |
| Alternating arctan remainder | Retained as host seed | Root. The diverging piece is the next term. `E1` uses that shape and does not derive it. |
| Separation from zero | Retained as host seed | Root. The diverging piece is the comparison with zero. The Phase 1 denominator guard is the same comparison on cancelled words. |
| Branch bit | Retained as host seed | Downstream of the tail, the arctan remainder, separation, and signed lanes. Those are open. |
| Trig certificate | Retained as host seed | Downstream of all three roots and of the Phase 1 order and sign fibers. The eleven components classify that dependence. They do not remove it. |

No seed in this table is a candidate for an extension. A candidate would be a later proposal that meets the six-point gate for exactly one root. Branch and trig are not that target while the three roots and the Phase 1 and Phase 2 constraints are open.

## Phase 4 close

The classification record is complete: three channels, eleven components, the seed order, and one verdict per seed. Phase 4 does not close any derivation. The frozen-rule ledger is unchanged. The five Phase 3 seeds stay supplied. The extension ticket is not opened.
