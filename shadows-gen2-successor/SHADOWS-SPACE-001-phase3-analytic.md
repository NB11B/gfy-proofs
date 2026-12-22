# SHADOWS-SPACE-001 — Phase 3 analytic seeds

Phase 2 is closed as an inventory in `SHADOWS-SPACE-001-phase2-composition.md`. The three composition contracts and the retention failure stay supplied. Phase 1 counterexamples stay on record. This note does not extend `Live`.

Checks below are in `Work/shadow_ontology_replay/frozen/shadow_real_eml.py` and `shadow_complex_eml.py`. No C′ receipt was produced. No D/T/B/R word was found for the branch bit, the series tail, the alternating arctan remainder, separation from zero, or the trig certificate.

## The two sides share the magnitude proofs

`certify_axis_eml(0, y, 4)` for `y = 1` and `y = -1`, checked by `verify_axis_eml`:

| Field | `y = 1` | `y = -1` |
|---|---|---|
| `exp` | `SeriesProof("exp", 0, shift 0, 0 terms, [1, 1])` | the same object equality |
| `log_modulus` | `SeriesProof("ln", 1, shift 0, 0 terms, [0, 0])` | the same object equality |
| `pi` | `None` | `PiProof(2 terms, [505/162, 6115/1944])` |
| Imaginary result | `[0, 0]` | `[-6115/1944, -505/162]` |

`y = 0` raises `DomainError: axis EML does not assign a finite value at y=0` before any series runs.

`verify_axis_eml` requires `(proof.pi is not None) == (y < 0)`. The negative side calls `certify_pi`. The positive side sets `pi` to `None` and the imaginary interval to `[0, 0]`. Both decisions are the host test `y < 0`. The exp series and the log of `|y|` do not contain that test.

A projection that keeps the exp proof and the log-modulus proof agrees on the two histories. The histories differ on the imaginary bound and on whether a π proof is present. No smaller projection of those magnitude proofs recovers the side. The sign bit is the supplied seed, and the negative side is the call that uses it.

The letter log and the Live snapshot from Phase 2 are not this bit. A return deletes the fan it names. It does not leave a sign.

## The exp tail is a host formula, and the stop bit is a host comparison

Checked in `shadow_real_eml.py` on 2026-12-21. `exp_tail(y, term, n)` is `(term * y / (n + 1)) / (1 - y / (n + 2))`. `certify_series` adds that value to the partial sum and stops when `bound.width <= tolerance`. `verify_series` recomputes the same expression and requires the stored interval to match it. No D/T/B/R word and no C′ receipt produce the denominator `1 - y / (n + 2)` or the comparison with `tolerance`. The structural replay in `shadow_control_replay.py` says the comparison circuit has no numerical `p <= q` test.

For `exp(1)`, reduction shift `0`:

| Tolerance | Terms | Partial sum | Tail | Certified interval | Width |
|---|---|---|---|---|---|
| `1` | `1` | `2` | `3/4` | `[2, 11/4]` | `3/4` |
| `1/10` | `3` | `8/3` | `5/96` | `[8/3, 87/32]` | `5/96` |
| `1/100` | `4` | `65/24` | `1/100` | `[65/24, 1631/600]` | `1/100` |

Two tails on one partial sum. At 2 terms the partial sum is `5/2` and the formula tail is `2/9`, so the certified interval is `[5/2, 5/2 + 2/9]`. The interval `[5/2, 5/2 + 4/9]` has the same argument, the same shift, the same term count, and the same partial sum. `verify_series` accepts the first and raises `CertificateError` on the second. The histories agree on the partial sum and differ on the certified tail. The difference is the supplied formula, not a live receipt.

One proof, two stop bits. The 3-term proof has width `5/96`. That width meets tolerance `1/10` and does not meet tolerance `1/1000`. The magnitude proof and the partial sum `8/3` are the same object in both readings. Whether the bound was met is the host comparison.

`ln(2)` has the same shape. Tolerance `1` stops at 0 odd terms with interval `[0, 3/4]`. Tolerance `1/10` stops at 1 odd term with interval `[2/3, 25/36]`, width `1/36`. The remainder is `ln_tail`, another closed rational, not a fan.

## The alternating arctan remainder is the next term

Checked in `atan_bound` and `pi_bound`. With `0 <= z < 1`, the included sum is `total` and the other endpoint is `total` plus the next term `(-1)^terms * z^(2 terms + 1) / (2 terms + 1)`. The certified interval is the segment between those endpoints. `pi_bound` adds that bracket for `1/2` and for `1/3`, then multiplies by 4. `verify_pi` accepts only that interval. No D/T/B/R word produces the next term or the decision that the two endpoints bracket the value. The comment that both angles are positive and sum to less than `π/2` is not a receipt.

At 1 term the included sums are `1/2` and `1/3`. The next terms are `-1/24` and `-1/81`. The certified π interval is `[505/162, 10/3]`, width `35/162`. Replacing each next term by twice itself, and keeping the included sums, yields `[235/81, 10/3]`. `verify_pi` accepts a `PiProof` of the first interval and raises `CertificateError: pi bound does not match alternating tails` on the second. The histories agree on the included partial sums and differ on the certified remainder.

`certify_pi(1)` returns that same 1-term proof. Its width meets tolerance `1` and does not meet tolerance `1/10`. The proof and the partial sums stay fixed. Whether the bound holds is the host comparison. Tolerance `1/10` continues to 2 terms and certifies `[505/162, 6115/1944]`, width `55/1944`, which is the π slot already recorded on the negative side of the branch bit.

## Separation from zero is a host comparison

Checked on 2026-12-21. Each guard compares an endpoint with zero in the host and either raises or continues. The series objects are read only after that comparison has passed. No D/T/B/R word produces the comparison.

The positive axis proof from the branch section is the shared magnitude proof. `certify_axis_eml(0, 1, 4)` returns `SeriesProof("exp", 0, shift 0, 0 terms, [1, 1])`, `SeriesProof("ln", 1, shift 0, 0 terms, [0, 0])`, and `pi = None`. `verify_axis_eml(0, 1, proof)` accepts that proof and returns real `[1, 1]`, imaginary `[0, 0]`. `verify_axis_eml(0, 0, proof)` raises `CertificateError: axis EML excludes zero`. The `AxisProof` is unchanged. `certify_axis_eml(0, 0, 4)` raises `DomainError: axis EML does not assign a finite value at y=0` before any series is built. Passing `y = -1` with this same positive proof raises `CertificateError: wrong side of logarithm branch`, which is the branch seed already recorded. The zero test is the earlier comparison `y != 0`.

The same shape certifies a positive norm. `make_log` on `1 + 0i` at tolerance `1` returns one `LogProof`: both modulus proofs are `SeriesProof("ln", 1, shift 0, 0 terms, [0, 0])`, the phase proof is `PiProof(2 terms, [505/162, 6115/1944])`, and `atan_terms` is `0`. That π interval is the arctan seed already recorded. `check_log` on `1 + 0i` accepts the proof and returns real `[0, 0]`, imaginary `[0, 0]`, phase `0`. The norm of that input is `1`.

| Input | Norm | Same `LogProof` |
|---|---|---|
| `1 + 0i` | `1` | accepted |
| `0 + 0i` | `0` | `DomainError: principal logarithm excludes zero` |
| real enclosure `[-1, 1]` | `[0, 1]` | `Unresolved: logarithm enclosure does not separate the input from zero` |

The `LogProof` is unchanged across the three calls. The histories agree on both logarithm proofs, on the partial sums `[0, 0]`, and on the supplied π seed. They differ on whether `norm.lo > 0`.

A real gate shows the same split on the endpoint series. `at_precision(Gate(1, 1), 4)` carries four magnitude proofs: `exp(1)` at 5 terms with interval `[163/60, 11743/4320]`, twice, and `ln(1)` at 0 terms with interval `[0, 0]`, twice. `verify_tree` accepts the gate and returns that exp interval. Replacing the right leaf by `0`, keeping those four proofs, and passing the leaf interval `[0, 0]` makes `verify_tree` raise `CertificateError: logarithm domain not certified`. The comparison is `y.lo > 0`. `at_precision(Gate(1, 0), 4)` raises `DomainError: real ln operand is nonpositive: upper bound 0` before a series runs. The right leaf `-1` raises the same error with upper bound `-1`.

`real-positive` carries no series certificate. The arithmetic step requires the proof to be `None`. The guard accepts `[1, 1]` and `[1/2, 1]`. It raises `DomainError: outside the real-positive domain` on `[0, 0]` and on `[-1, -1]`. It raises `Unresolved: enclosure has not settled the real-positive domain` on `[-1, 1]` and on `[0, 1]`. The decision is `a.lo > 0` against `a.hi <= 0`.

`over` refuses an exact zero divisor with `DomainError: zero divisor` and an enclosure through zero with `Unresolved: division enclosure does not separate the divisor from zero`. A divisor `2` returns `1/2`. A divisor `i` has norm `1` and returns `-i`. No magnitude proof is present on either call.

`certify_series("ln", 0)` and `certify_series("ln", -1)` raise `DomainError: real ln requires a positive argument` before a term is stored. The refused argument has no partial sum. The separated proof of `ln(1)` is not a field that a zero argument can project back onto.

Separation from zero joins the branch bit, the series tail, and the alternating arctan remainder as a supplied seed. A later logarithm, quotient, or positive-domain guard calls that comparison.

## The trig certificate is a host assembly

Checked on 2026-12-21 in `shadow_complex_eml.py`. The frozen matrix rows for `sin`, `cos`, `sinh`, `cosh`, `tan`, and `tanh` ask for an opposite-exponent pair, a subtraction or addition order, an orientation of `i`, and a cosine or cosh enclosure that excludes zero. No D/T/B/R word produces those choices. The exp magnitude proofs inside the pair are the series tail already recorded. They do not select the trig assembly.

At angle `1/3`, with no dyadic halving and 1 term, the included sine sum is `1/3` and the next term is `-1/162`. The included cosine sum is `1` and the next term is `-1/18`. `trig_series` certifies `[53/162, 1/3]` and `[17/18, 1]`. Replacing each next term by twice itself, and keeping the included sums, yields `[26/81, 1/3]` and `[8/9, 1]`. `verify_trig` accepts a `Trig` of the first pair and raises `CertificateError: incorrect trig sums or tails` on the second. The angle, the halving count, the term count, and the included sums agree. The certified remainder does not. The cosine width is `1/18`. That fixed proof meets tolerance `1/10` and does not meet tolerance `1/20`.

`sinh(1/3)` at 4 bits binds two magnitude proofs and no trig series. `exp(1/3)` is `SeriesProof("exp", 1/3, shift 0, 1 term, [4/3, 67/48])`. `exp(-1/3)` is `SeriesProof("exp", -1/3, shift 0, 1 term, [48/67, 3/4])`. Both `trig` fields are `None`: phase `0` selects the quarter-turn table, sine `0` and cosine `1`. The recipe subtracts in that order and divides by `2`, returning `[7/24, 2185/6432]`. Swapping the same two `ExpProof` objects in the subtraction returns `[-2185/6432, -7/24]`. Replay accepts the swapped tree. Keeping the original output raises `CertificateError: changed interval or phase receipt`. The histories agree on both magnitude proofs and on the quarter-turn table. They differ on the subtraction order.

`exp(i/3)` and `exp(-i/3)` share one magnitude proof, `SeriesProof("exp", 0, shift 0, 0 terms, [1, 1])`. Their trig certificates are `Trig` at `+1/3` and at `-1/3`, 4 terms, halves `0`. The cosine intervals are equal: `[495989/524880, 249978457/264539520]`. The sine intervals are negatives: `[3606497/11022480, 2337010057/7142567040]` and its reverse. The literal `i` is a trace with certificate `None`, value `0 + 1i`, and phase `None`. Dividing one difference of those exponentials by `2i` returns real part `[3606497/11022480, 2337010057/7142567040]`. Dividing that same difference by `-2i` returns the negative real part. Dividing it by `0` raises `DomainError: zero divisor`. The nonzero test is the separation seed. The sign of `i` is not. The histories agree on the exp proof and on the cosine sum, and differ on the orientation of `i`.

The nonzero cosine and cosh guards are that same separation seed applied to an enclosure. The 1-term cosine `[17/18, 1]` has positive lower endpoint, and `over` of the matching sine interval returns `[901/2916, 108/289]`. The cosine enclosure `[0, 1]` raises `Unresolved: division enclosure does not separate the divisor from zero`. The two sinh exponents above sum to a cosh enclosure `[206/201, 103/96]`. `over` of the sinh interval by that enclosure returns `[1792/6901, 146395/421888]`. Lowering the cosh endpoint to `-1/18` raises the same `Unresolved`. The exp proofs and the included trig sums do not contain the comparison.

The trig certificate joins the branch bit, the series tail, the alternating arctan remainder, and separation from zero as a supplied seed.

## Residuals on the recorded edges

The four edges below are the ones already witnessed in this note. A residual here is an exact rational read off those two histories. It is a label of the existing fiber. It is not a D/T/B/R word and it does not discharge the seed.

Where both histories have an interval, the enclosure residual is the Hausdorff distance between those intervals: the larger of the two endpoint gaps. Where the interval stays fixed and only the host comparison changes, the comparison residual is the tested quantity minus the threshold.

| Edge | Histories | Residual |
|---|---|---|
| Next-term bracket at angle `1/3`, 1 term | sine `[53/162, 1/3]` against `[26/81, 1/3]` | `1/162` |
| Next-term bracket at angle `1/3`, 1 term | cosine `[17/18, 1]` against `[8/9, 1]` | `1/18` |
| Tolerance on that fixed cosine width `1/18` | meet `1/10`; miss `1/20` | `1/18 - 1/10 = -2/45`; `1/18 - 1/20 = 1/180` |
| Oriented subtraction, `sinh(1/3)` at 4 bits | `[7/24, 2185/6432]` against its negative | `4061/6432` |
| Sign of `i`, real part after division by `±2i` | `[3606497/11022480, 2337010057/7142567040]` against its negative | `667717159/1020366720` |
| Zero guard on that same quotient | divisor norm of `2i` against divisor norm of `0` | `4 - 0 = 4` |
| Cosine enclosure passed to `over` | `[17/18, 1]` against `[0, 1]` | `17/18` |
| Cosh enclosure passed to `over` | `[206/201, 103/96]` against `[-1/18, 103/96]` | `1303/1206` |

The separation test inside `over` reads `norm.lo`. On the two passing enclosures that value is `289/324` and `42436/40401`. On both failing enclosures it is `0`, which is the unresolved case `norm.lo <= 0`. The sign residual `4061/6432` equals the sum of the sinh endpoints, and `667717159/1020366720` equals the sum of the real endpoints after division by `2i`. Each order swap translates both endpoints by the negative of that sum.

## Named residual vector

The same rationals, in one fixed order. Width and norm stay their own components, because each is a tested-minus-threshold reading on a fixed object. Folding either into a Hausdorff entry would hide that sign. Names are labels in this note. They are not grammar tags, and they do not discharge the seeds. Phase 3 stays open as a derivation.

Each entry below is one coordinate of that vector. `H0` and `H1` are the two histories already witnessed in this note. The pointer does not add a witness.

`E1.sine`. Rational `1/162`. Type Hausdorff. `H0`: `verify_trig` accepts the 1-term sine bracket `[53/162, 1/3]` at angle `1/3`, halves `0`, included sum `1/3`, next term `-1/162`. `H1`: the same angle, halves, term count, and included sum, with the next term doubled to `-1/81`, give `[26/81, 1/3]`. `verify_trig` raises `CertificateError: incorrect trig sums or tails`.

`E1.cosine`. Rational `1/18`. Type Hausdorff. `H0`: the same 1-term call accepts cosine `[17/18, 1]`, included sum `1`, next term `-1/18`. `H1`: next term doubled to `-1/9` gives `[8/9, 1]`, and `verify_trig` raises the same `CertificateError`.

`E1.width.loose`. Rational `-2/45`. Type tested − threshold. `H0`: the accepted cosine bracket `[17/18, 1]` has width `1/18`. `H1`: the threshold is `1/10`. The comparison is `1/18 - 1/10 = -2/45`, so the fixed proof meets the tolerance.

`E1.width.strict`. Rational `1/180`. Type tested − threshold. `H0`: the same width `1/18`. `H1`: the threshold is `1/20`. The comparison is `1/18 - 1/20 = 1/180`, so the fixed proof misses the tolerance.

`E2.order`. Rational `4061/6432`. Type Hausdorff. `H0`: `sinh(1/3)` at 4 bits subtracts `exp(1/3) = [4/3, 67/48]` minus `exp(-1/3) = [48/67, 3/4]`, then divides by `2`, and returns `[7/24, 2185/6432]`. Both trig fields are `None`. `H1`: the same two `ExpProof` objects in the other order return `[-2185/6432, -7/24]`. Replay accepts that swapped tree. Keeping the `H0` output on it raises `CertificateError: changed interval or phase receipt`.

`E3.sign`. Rational `667717159/1020366720`. Type Hausdorff. `H0`: one difference of `exp(i/3)` and `exp(-i/3)`, divided by `2i`, has real part `[3606497/11022480, 2337010057/7142567040]`. `H1`: that same difference divided by `-2i` has real part `[-2337010057/7142567040, -3606497/11022480]`. Both histories share `SeriesProof("exp", 0, shift 0, 0 terms, [1, 1])`.

`E3.norm`. Rational `4`. Type tested − threshold. `H0`: the divisor `2i` has norm `4`, and the quotient is the real part in `E3.sign`. `H1`: the divisor `0` has norm `0`, and `over` raises `DomainError: zero divisor`. The comparison is `4 - 0`.

`E4.cosine`. Rational `17/18`. Type Hausdorff. `H0`: `over` of the 1-term sine `[53/162, 1/3]` by cosine `[17/18, 1]` returns `[901/2916, 108/289]`. `H1`: the same numerator with cosine enclosure `[0, 1]` raises `Unresolved: division enclosure does not separate the divisor from zero`.

`E4.cosh`. Rational `1303/1206`. Type Hausdorff. `H0`: `over` of the sinh interval `[7/24, 2185/6432]` by cosh `[206/201, 103/96]` returns `[1792/6901, 146395/421888]`. `H1`: the same numerator with cosh enclosure `[-1/18, 103/96]` raises that same `Unresolved`.

`E4.norm.cosine`. Rational `289/324`. Type tested − threshold. `H0`: `norm.lo` of cosine `[17/18, 1]` is `289/324`. `H1`: `norm.lo` of `[0, 1]` is `0`. The host test is `norm.lo <= 0`.

`E4.norm.cosh`. Rational `42436/40401`. Type tested − threshold. `H0`: `norm.lo` of cosh `[206/201, 103/96]` is `42436/40401`. `H1`: `norm.lo` of `[-1/18, 103/96]` is `0`. The host test is the same `norm.lo <= 0`.

The comparable vector is

`(1/162, 1/18, -2/45, 1/180, 4061/6432, 667717159/1020366720, 4, 17/18, 1303/1206, 289/324, 42436/40401)`

in the name order `E1.sine`, `E1.cosine`, `E1.width.loose`, `E1.width.strict`, `E2.order`, `E3.sign`, `E3.norm`, `E4.cosine`, `E4.cosh`, `E4.norm.cosine`, `E4.norm.cosh`. A negative width component means the fixed enclosure meets that tolerance. A positive width component means it misses. A positive norm component is the passing `norm.lo`; the failing history on that component is `0`. Each coordinate now has its rational, its type, and its `H0`/`H1` pointer. Regime classification is not run.

## Phase 3 inventory close-out

Phase 3 is closed as an inventory and remains open as a derivation. The bound is the same one used for Phases 1 and 2: discharge inside the frozen rules only. No D/T/B/R word and no C′ receipt produces any of the five analytic items. Labels do not discharge seeds. The five items remain supplied seeds. Shared magnitude proofs and the Phase 1 and Phase 2 counterexamples carry forward unchanged. This close-out does not extend `Live`. Regime classification is not run here. The next phase is not opened.

| Item | Shared objects | Diverging host assembly | Status |
|---|---|---|---|
| Branch bit | `exp(0) = [1, 1]`, `ln(1) = [0, 0]` at 4 bits | `y = 1` has `π = None` and imaginary `[0, 0]`. `y = -1` has `PiProof(2 terms, [505/162, 6115/1944])` and imaginary `[-6115/1944, -505/162]`. `y = 0` is refused before a series. | Supplied seed. The test is `y < 0`. |
| Exp / log series tail | Argument, shift, term count, and partial sum. For `exp(1)`, 2 terms give partial sum `5/2`; 3 terms give partial sum `8/3` and width `5/96`. `ln(2)` has the same shape. | Formula tail `2/9` is accepted. Tail `4/9` raises `CertificateError`. The fixed 3-term width `5/96` meets `1/10` and misses `1/1000`. | Supplied seed. |
| Alternating arctan remainder | 1-term included sums `1/2` and `1/3` | Next terms `-1/24` and `-1/81` certify `[505/162, 10/3]`, width `35/162`. Doubled next terms give `[235/81, 10/3]` and raise `CertificateError`. The fixed proof meets tolerance `1` and misses `1/10`. | Supplied seed. |
| Separation from zero | Positive axis proof, `LogProof` at tolerance `1`, and the 4-bit endpoint series of `Gate(1, 1)`, including `exp(1) = [163/60, 11743/4320]` | A positive endpoint is accepted. Exact `0` raises `DomainError`. An enclosure that still meets `0`, such as `[-1, 1]` with norm `[0, 1]`, is `Unresolved`. | Supplied seed. |
| Trig certificate | Magnitude proofs and the seeds already on record. The witness is the locked residual vector `E1`–`E4`. | The host assembly moves the next-term bracket, the width comparison, the subtraction order, the sign of `i`, the divisor norm, and the `over` test `norm.lo`. | Supplied seed. |

The locked trig vector is

`(1/162, 1/18, -2/45, 1/180, 4061/6432, 667717159/1020366720, 4, 17/18, 1303/1206, 289/324, 42436/40401)`.

Six components are Hausdorff distances: `E1.sine`, `E1.cosine`, `E2.order`, `E3.sign`, `E4.cosine`, `E4.cosh`. Two are width readings of tested quantity minus threshold: `E1.width.loose` (`-2/45`, meets `1/10`) and `E1.width.strict` (`1/180`, misses `1/20`). Three are norm readings of the same kind: `E3.norm` (`4`), `E4.norm.cosine` (`289/324`), and `E4.norm.cosh` (`42436/40401`). Width and norm stay separate from the Hausdorff components. A positive norm component is the passing `norm.lo`. The paired failing history is `0`, the case `norm.lo <= 0`. The sign residuals equal the sums of the recorded endpoints. Each order swap translates both endpoints by the negative of that sum. The `H0`/`H1` pointer for each component is the entry above.

Phase 1 and Phase 2 counterexamples stay on record, including handoff identity, owner isolation, atomic refusal, and retention after `return_fan`. A stage table, a retained-receipt map, or a new analytic rule is outside this close-out and is not introduced here. The positive-quadrant sentence on `pi_bound` stays the comment recorded with the arctan remainder.

The downstream step, separate from this close-out, is a regime classification over this referenced vector, with the six Hausdorff components, the two width components, and the three norm components kept separate. That pass is not run here.
