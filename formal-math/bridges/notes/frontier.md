> Working note by Grok Bot. "I", "my" and "mine" refer to Grok Bot. File paths refer to the original working directory; in this package the per-file compile scripts print to stdout and recorded Python output is in `results/`.

# Frontier rows: tripling and multiplicity one

Files in `/workspace/research/bridges/`: `FrontierTriple.lean` (namespace `FrontierTriple`), `FrontierMultOne.lean` (namespace `FrontierMultOne`), `compile_frontier.sh`, `Frontier.log`.

Both files compile on Lean 4.34.1 with Mathlib d13f23b and can be imported together. They import `FanForestKnowsAt`, and through it `ShortestRoute` and `ReadoutHistory`. No existing bridge was edited. Only four small gln modules were newly built (closures of 6, 1, 20 and 8 modules), and all four lie in the import closure of `Results.All`.

| Row | New status |
|---|---|
| T versus gln's "triple" | Proved bridge (narrow: the unordered-fan counting of §A.2) |
| Multiplicity one | Analogy with a proved separating fact |

## 1. T (tripling) versus gln

**Status: Proved bridge.** The bridge is narrow. It connects the counting of unordered fans in §A.2 ("Counting shapes is not counting paths", p. 14) to gln's symmetric powers. It covers D and T together. It does not connect Theorem 1's shortest word or the "adds two leaves" increment to anything in gln.

### What was searched
- **Chosen: symmetric powers.** §A.2 counts unordered D/T trees by F(u) = 1 + u·((F(u)² + F(u²))/2 + (F(u)³ + 3F(u)F(u²) + 2F(u³))/6). Those two terms are the complete homogeneous symmetric functions h₂ and h₃ written in power sums, which are also the characters of Sym² and Sym³. gln has both:
  - `complete v j` in `GaussianModel/SteinbergRankThree/Automorphic/GL3/ConverseTheorem/Family/PartialPeriods/NewtonCompleteSymmetric.lean`, defined from formal power sums by Newton's identities for any rank. In gln its Hecke action is the operator `heckeT v j` (`act_complete` in `TwoVariableAction.lean`, read but not built).
  - `sym n` and `trace_sym` in `GaussianModel/Foundations/SlidingFunctions/EllipticCurves/MatrixSymmetricPowers.lean`, the n-th symmetric power of a 2×2 matrix.
- **Digits** (`GaussianModel/Ramanujan/Labels/Digits`): expansions in a general base b ≥ 2, used for entropy estimates. I saw no base-3 structure there.
- **"Ternary"**: mostly forms in three variables, such as `AbcConjecture/Foundations/Preliminaries/HarderNarasimhan/TernaryForms.lean`. I saw no ternary branching.
- **Trees**: the inductive trees I found are binary (`GaussianModel/Ramanujan/Field/Spaces/Category.lean` and others). The anabelian trees I looked at are graphs of groups. I found nothing named as a trivalent or ternary tree.
- **Cubic covers and cubic induction** (`AnabelianGeometry/Foundations/Curves/CubicCover`, `CubicInduction.lean`): these concern curves and automorphic induction from cubic fields. A brief look showed no shared structure beyond the number three.

The search went by file and declaration names plus spot reading, so it was not exhaustive.

### Main theorems
- `complete_two`, `complete_three`, `complete_arity`: gln's `complete v 2` and `complete v 3` equal the paper's pair and triple terms. Fan arity a corresponds to symmetric degree a.
- `sum_cohorts`: for any finite family of weighted objects, the total weight of the unordered pairs or triples (actual multisets) is the paper's term. The proof is Burnside's lemma, following the paper's own explanation by identity, swaps and 3-cycles.
- `complete_eq_sum_cohorts`: gln's polynomial, evaluated at the power sums of that family, equals this count.
- `recurrence_iff`: the paper's recurrence holds for a power series exactly when the same equation written with gln's `complete v 2` and `complete v 3` holds.
- `count_987`: an integer version of the recurrence gives 987 trees through six events, as the paper reports.
- `satake_complete_eq_sum_cohorts`: the same identity with gln's own power sums of Satake parameters (`powerSums`).
- `trace_sym_eq_term`, `trace_sym_eq_sum_cohorts`: the trace of gln's Sym² or Sym³ of a 2×2 matrix is the paper's term in its eigenvalues.
- Separating facts:
  - `degree_not_dimension`: the three in T is a degree. On GL(2) the 3-dimensional power is Sym², the partner of D, and Sym³ has dimension 4.
  - `no_fan_of_degree`: gln's family has every degree, while fans have only arity 2 and 3.
  - `shapes_exceed_words`, `minimality_needs_gain`: counting shapes differs from counting words, and minimality depends on leaf gain, which the shared identity ignores.
  - `no_equivariant_child`: no relabelling-invariant rule picks one child of a T fan (§01).

### Axioms
37 theorems, no `sorry`. `#print axioms` was run on all of them, and each uses only some of propext, Classical.choice and Quot.sound, or none.

### Modeling choices and limits
- Matching fan arity with symmetric degree is my choice. The identity it rests on is standard mathematics, and the paper's recurrence already contains it.
- The combinatorial proof covers one fan over a finite family. I did not prove in Lean that the full recurrence counts all unordered trees, or that a solution series exists. `recurrence_iff` only equates the two forms of the equation.
- `count_987` evaluates a separate integer transcription. Its agreement with the power-series form is not proved in Lean.
- The series live over ℂ because gln's polynomials do. Substituting the same p_j at every place is harmless, since `complete v j` uses only place v.
- Nothing here uses or supports a functoriality lift such as gln's `SymmetricPowerIsobaricLift`. Any deeper link between T and automorphic symmetric powers remains assumed.

## 2. Multiplicity one

**Status: Analogy with a proved separating fact.** A shared abstract statement exists and both sides instantiate it, but it is a generic uniqueness schema. The feature that makes strong multiplicity one distinctive is proved false for the paper's forests.

### What gln proves
- `St_line` (`Results/AllFields/ArchimedeanWeights/MultiplicityOneStatement.lean`, proved as `s_line` in `MultiplicityOne.lean`): for every number field and every cuspidal unitary GL(2) representation π, fix an integer weight k_w at each real place. Take φ ≠ 0 and ψ in π.V that both transform by weight k_w under rotations at each real place, are fixed by U(2) at each complex place, and are fixed by the positive archimedean centre. Then ψ lies in the span of the finite-adelic right translates of φ.
- The mechanism: at each archimedean place, a vector of that type in the principal series is determined by its value at the identity, so in an irreducible component such vectors span at most a line (`Line.thin`, `Thin.line`). `Line.simple` lifts this to the global representation.
- So `St_line` is multiplicity one for a K-type inside one representation. It is an auxiliary step. Its only use is in `conductor` (`EigenvalueQuarter/LevelConductor.lean`), where together with newform theory it shows that an eigenform of weight k and eigenvalue (mult w)²/4 attached to an Artin representation at the conductor level is unique up to a scalar.
- "Data at almost all places determines the form" is a different statement, strong multiplicity one. The headline version is `MainClauses.ArithmeticGeometry.Model.MultiplicityOne` (`Results/Clauses/AutomorphicForms/AbstractNumberField/Statement.lean:83`): two isobaric families whose components are isomorphic at all but finitely many finite places are isomorphic. The same `conductor` proof uses this kind of fact separately (`same`).

### Main theorems
- Shared schema, `Rigid C agree same`: inside a class C, agreement forces sameness. `OneOrbit` is the case with no agreement condition. `rigid_of_normalForm` and `rigid_of_propagation` give two general ways to obtain it, and `rigid_iff_seenBy` identifies the exact case with gln's `KnowsAt`.
- gln instances:
  - `Thin.line`, `thin_oneOrbit`: the local line, over gln's real `Simple` and `Occurs`.
  - `propagated_rigid`, `propagated_oneOrbit`: the one-probe argument inside `Line.thin`.
  - `isotypic_oneOrbit_iff`: using gln's real `isotypic`, a local line stays one line in the whole module exactly when the component occurs at most once. This explains why `St_line` speaks of a span of translates.
  - `smo_iff_rigid`: gln's `StrongMultiplicityOneLaw` is equivalent to an instance of `Rigid`.
- Paper instances:
  - `cheapest_rigid`: when cT > 2cD, the leaf count determines the cheapest word.
  - `shortest_rigid_perm`, `shortest_not_rigid_eq`: the count determines a shortest word up to reordering, but not exactly (TD and DT).
  - `canonical_rigid`: among T^q D^r witnesses the count determines the word exactly.
  - `receipt_rigid`, `parent_rigid`: one receipt per source and one parent per child.
  - `trajectory_rigid`, `guard_rigid`: the trajectory determines the history, and the local records determine the Return guard.
- Separating facts:
  - `rigid_ae_finite_iff`: with finitely many places, "agree almost everywhere" is vacuous.
  - `forests_agreeAE`, `forests_not_rigid_ae`: any two well-formed forests agree at all but finitely many addresses, so the cofinite form fails even for the leaf count.
  - `guard_not_rigid_drop_one`: for any enabled fan, hiding one exit can hide a hold, so even tolerance of one missing record fails.
  - `trajectory_drop_one`: dropping one trajectory point loses the order of two moves.
  - `line_not_rigid_eq`: a line identifies distinct vectors up to scale.
  - `count_not_rigid_perm`, `count_not_rigid_forest`: without a minimality restriction the count does not determine the word or the receipts.

### Axioms
35 theorems, no `sorry`. `#print axioms` was run on all of them, and each uses only some of propext, Classical.choice and Quot.sound, or none.

### Modeling choices and limits
- `Rigid` and `OneOrbit` are my abstractions. Nearly any uniqueness result fits them, which is why I did not call this a proved bridge.
- `MultiplicityOne.lean` and its statement and algebra files each have an import closure of about 68,000 modules, so they were not built. `typed`, `Thin` and `Thin.line` are transcriptions. `Propagated` and `SpanShape` are simplified models of `Line.thin` and `St_line`. `St_line` itself is not used in Lean.
- For strong multiplicity one I imported the statement `RegularReciprocity.World.StrongMultiplicityOneLaw` in place of the headline one, whose closure is also about 68,000 modules. It says that two multisets of cusp forms with equal Satake parameters at almost all places are equal. gln proves it for its concrete world `W0` (`strongMultiplicityOneLaw_holds`, closure about 5,000, not built). Here the law is only a hypothesis.
- The cofinite test on forests reads liveness and receipts at each address and leaves out bonds. The forest model carries over the modeling choices of `FanForestKnowsAt`.
- A redundant encoding of forest data could satisfy a finite analogue, but the paper has none and I did not invent one. Any deeper connection remains assumed.
