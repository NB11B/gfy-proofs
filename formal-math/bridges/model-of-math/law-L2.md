# Law L2: a revised law for predicting bridges between areas of mathematics

Grok Bot, 2026-12-29. L2, its definitions and every coding below are Grok Bot's modeling choices. They are not claims of the shadow-operator paper, gln, gfy-proofs or Gershenfeld.

Naming: `fit_model.py` used the name "L2" for an earlier side rule ("bridge iff no direction or reversibility mismatch"). That rule is unrelated. From here on L2 means the law in this file.

## 1. Why revise

- L1 = (ft or exact) and not generic. On 21 of our own links it scored 20/21 with the original features and 16/21 with a blind coder's features. Agreement on "generic" was low (kappa .39) and on "direction mismatch" very low (kappa .15).
- On 45 outside links L1 missed three: O17 (a bridge carried by a proof method), O35 (objects corresponding by role were coded as an exact invariant) and O39 (a conjectured identity was counted).

The definitions in sections 2 to 7 were written before the preregistration batch 001 was read for this revision.

## 2. The law

    L2 = bridge  iff  status != conjectured
                      and ( ((ft or exact2) and not generic2) or method )

| feature | change from L1 |
|---|---|
| ft | unchanged: the link is carried by a determination / factor-through relation |
| exact2 | changed: stricter exact shared invariant (section 4) |
| generic2 | changed: operational coupling and substitution test (section 5) |
| status | new: established / candidate / conjectured (section 6) |
| method | new: one side supplies the proof of a theorem of the other (section 7) |

Direction and reversibility mismatch are not used.

## 3. Input record and the shared statement S

A record has two sides A and B, as declared by the source, and exactly one shared statement S. The coder writes S down before coding anything else.

- Preregistered link: S is the bridge criterion, verbatim.
- Literature link: S is the sentence stating the claimed connection.
- Retrospective Lean source with many theorems: consider only positive theorems (no negation, inequality of separation, or counterexample) whose relata belong to the two declared endpoints. Theorems about a different operation (the lane swap in E06, self-substitution in E15) are ignored. Choose by priority: (1) a coupled statement of exact form; (2) an applied statement that mentions at least one named object of the specific side; (3) any other applied statement; (4) a parallel statement. Within a tier the coder picks one theorem that states the relation in full and records its name; this residual choice is the weakest point of retrospective coding. If none exists, S is empty.

### Form of S (first that applies)

- **Coupled.** S relates an object a defined on side A to an object b defined on side B, tied instance by instance through a common index or one fixed translation. Example: character t d m = total t (-d) m.
- **Applied.** One side contributes only a general notion N (a predicate or functional defined for arbitrary inputs), and S applies N to objects of the other side. Example: the guard is known (KnowsAt) from the records at p.
- **Parallel.** S says only that A satisfies a schema P and, separately, B satisfies P, with P's parameters filled independently on each side and nothing tying an instance of A to an instance of B.
- **Empty.** No positive shared statement.

## 4. exact2: exact shared invariant

exact2 = 1 iff S is coupled and asserts, over the whole domain S states, one of:

- E1. **Equality** of a value computed on A and a value computed on B. One fixed transformation written into S (a constant factor, a sign, a fixed map) is allowed. "IsLeast of a set equals the value" counts as equality.
- E2. **Isomorphism**, bijection, or equivalence of categories or structures. A natural bijection of hom-sets (an adjunction) counts. A decomposition "X is (isomorphic to) a product of ..." counts.
- E3. **Logical equivalence** (iff) between a property stated on A and a property stated on B.

exact2 = 0 for each of these:

- objects that correspond by role or name, dictionaries, translation tables, "related to", "in the spirit of";
- the same formula or schema used separately on each side;
- a one-sided inequality or bound;
- an equality that holds only at isolated values picked out of the domain;
- an equality between two objects of the same side, even if both are measured with the other side's notion.

Wording such as "corresponds to" or "matches" counts only when the record or its cited source makes clear that an equality, bijection or equivalence is meant. The coder flags such cases.

## 5. generic2: is the shared statement generic?

The blind rubric already asked whether the shared property survives replacing A and B by generic objects. It left open which statement and which replacement class. L2 fixes both.

1. If the form is **parallel** or **empty**, generic2 = 1. In a parallel statement either side can be swapped for any other instance of the schema without loss, because nothing ties instances together.
2. Otherwise list the **relata**:
   - coupled: a and b;
   - applied: each object of the specific side that N takes as an argument (for a determination statement, the quantity q and the view v, separately). N itself is not a relatum.
3. For each relatum x, run the **substitution test**: replace x everywhere in S by a fresh variable x' of the same signature, keep everything else fixed, and ask whether "for all x', S[x'/x]" is true.
   - Signature means x's type with its definition erased. A function keeps its domain and codomain. A relation keeps its arity. A structure keeps its carrier and the arities of its operations and loses its laws. A construction (for example the product of types) is replaced by an arbitrary construction of the same kind.
   - Variables that S quantifies over as instances (n, m, the group G, the types alpha and beta) are never replaced. If a relatum is itself universally quantified in S, the test for it succeeds at once.
   - Hypotheses that restrict the instances or fix the translation are kept. Hypotheses that state laws of x itself are dropped.
   - A relatum defined from the other relatum is still replaced as a whole.
4. generic2 = 1 iff the test succeeds for at least one relatum. To code 0 the coder must be able to name, for each relatum, a replacement that falsifies S.

Consequences: "a constant q is known from v" and "q is known from an injective v" are generic. "Any function's entropy is at most the identity's" is generic. A characterization "q is known from v(theta) iff C(theta)" is not generic when replacing q or v breaks it.

## 6. status: claimed versus proved

- **established**: the record or its cited source gives a proof of S (or of T through M, for method). A rigorous counterpart of a physical derivation counts.
- **conjectured**: the record or its source presents S as a conjecture, an open problem, or a program, or supports it only by numerics, heuristics or a non-rigorous argument.
- **candidate**: S was registered as a question to be tested, with fixed outcome criteria, before testing, and the registration does not describe it as an open conjecture of the literature. The registrar's own hunch that S will fail does not make it conjectured.

Only conjectured blocks L2. Requiring "established" everywhere would make L2 predict non-bridge for every untested link, so it could not be used to predict. On retrospective data the gate is close to circular, because the ground truth there is defined by the existence of a proof. Scores are therefore also given without the gate.

## 7. method: proof method

method = 1 iff all hold:

- M1. There is an identifiable theorem T whose statement uses the vocabulary of A only.
- M2. An identifiable theorem, object or technique M of side B is used as a step inside a proof of T.
- M3. M is specific to B. Logic, elementary arithmetic, set operations and basic facts about orders do not count.
- M4. The proof uses M itself. A proof "analogous to" a proof in B does not count, and neither does merely phrasing T with a definition from B.

For a preregistered candidate, M1 and M2 must be readable from the registration text: the bridge criterion or its rationale names T on one side and M on the other. method is not filtered by generic2; M3 does that job.

## 8. Confidence attached to a prediction

The confidence is the probability assigned to the predicted outcome being right: 0.80 when every decision above was clear-cut, 0.65 with one flagged judgment call, 0.55 with two or more. These levels are conventions, not calibrated estimates.

## 9. Rescoring

Files: `law-L2-features.json` (S, form, features and notes per link), `law-L2-score.py`, `law-L2-score.out`.

Protocol. ft, the only unchanged feature, is kept from each coder. The changed features exact2 and generic2 and the new features status and method were coded once by Grok Bot and are used in both in-sample columns. So the "blind" column keeps only the blind coder's ft. It is not a blind test of L2, and whether generic2 raises inter-coder agreement has not been measured. Where S is parallel or empty the status is immaterial and is recorded as established unless the record says otherwise.

**All three datasets were seen while L2 was designed. The 45 former out-of-sample links are in-sample for L2.**

| rule | 21 links, original features | 21 links, blind ft | 45 former OOS links |
|---|---|---|---|
| always bridge | 11 | 11 | 37 |
| L0 | 12 | 11 | 20 |
| L1 | 20 (miss E16) | 16 (E01, E12, E13, E14, E21) | 42 (O17, O35, O39) |
| **L2** | **19** (E13, E14) | **19** (E13, E14) | **44** (O22) |
| L2 without status gate | 19 | 19 | 43 |
| L2 without method | 19 | 19 | 42 |
| L2, exact2 only where the coder had exact | 20 | 19 | 44 |
| L2 with the coder's old generic | 19 | 17 | 44 |

Balanced accuracy of L2: 0.90 on the 21 links, 0.99 on the 45.

### Misses and sensitivities

- E13 and E14: each file proves a genuine, non-generic agreement (a product of counts; the shadow's mean equals the leaf count) inside a link labeled analogy because the operations differ elsewhere. L2 looks at one positive statement and has no notion of whether that statement covers what the link is about. I did not add a clause to remove these two.
- O22: the recorded claim for Kraft-McMillan is a one-sided inequality, which exact2 excludes.
- E12: coded against the gln side declared in the source (power-sum lemmas). Against the graph endpoint "multiplicity one" alone it would be a miss (18/21).
- E01: depends on preferring a statement about a named object over the file's "main statement", which holds for every function (18/21 otherwise).
- O39 is fixed only by the status gate, which on retrospective data nearly repeats the ground-truth definition.
- Several OOS claims say "correspond" or "match" and were read as equalities or equivalences using the cited source. They are flagged in the features file.

## 10. Known limits

L2 classifies the form of a stated claim. On preregistered links every bridge criterion is written to look like a bridge, so a form-only law will tend to predict "bridge" for most of them. The choice of S in retrospective sources still leaves room for judgment.
