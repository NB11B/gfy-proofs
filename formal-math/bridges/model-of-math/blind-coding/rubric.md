# Blind-coding rubric (fixed before any edge was inspected)

Author: independent blind checker (Grok Bot executor), 2026-12-29.
This file is written before the stripped edge list is read and is not changed afterwards.

## Inputs allowed per edge
Edge id, the two endpoint node names/descriptions, and the source Lean file name(s),
taken only from edges_stripped.json. Then the Lean source file(s) named, and
/workspace/research/shadow.txt. Judgement is based on theorem statements (and definitions
they refer to). Docstrings are read only as far as needed to find what a theorem says;
if a docstring or comment states a label/category for the link, "contaminated": true is
recorded and the label is ignored as evidence.

## Categories (exactly one per edge)

Let A and B be the two endpoints of the edge.

1. **Proved bridge.** A theorem in the source file(s) formally identifies a structure or
   quantity of A with a structure or quantity of B, and both sides of the identification
   are stated in their own native vocabulary. "Identifies" means: an equivalence (iff),
   an equality of quantities, an isomorphism/bijection, or a theorem that one side's
   object is exactly the other side's object under a dictionary that is just renaming.
   Decision: find such a theorem -> Proved bridge (unless the translation test below fails).

2. **Created bridge.** An identification that is true and proved, but one side does not
   natively have the other side's structure: the correspondence needs a translation,
   encoding, or construction introduced by the bridge work (e.g. defining a quantum
   estimator in terms of the paper's counts, or defining a route distance as a
   knowledge quantity). Decision: an identification theorem exists, but at least one
   side of it is an object constructed for the bridge rather than taken from that side's
   own definitions -> Created bridge.
   Also Created bridge: a proved correspondence that holds only after restricting or
   re-parameterising one side in a way that side does not state.

3. **Analogy with proved separating fact.** The two sides resemble each other (similar
   form, similar role, similar name), but a proved theorem in the source shows they
   differ in a relevant way (a counterexample, a separation, an inequality that one
   satisfies and the other does not, non-equivalence). Decision: resemblance is stated or
   evident from the endpoints AND a separation theorem is present -> this category.
   If a separation is proved but there is no resemblance at all, still use this category
   only if the edge was posed as a candidate link; otherwise note it.

4. **Assumed.** The link is posited without a proof of either identification or
   separation in the source files (the source may formalise pieces of each side but
   proves neither a correspondence nor a difference between them).

5. **Frontier.** The link concerns an open problem or a statement not settled by the
   source (neither proved nor refuted), or the source only sets up the question.

Tie-breaks:
- If both an identification and a separation are proved, use the separation only if it
  concerns the same correspondence that the resemblance claims; if the identification
  holds for a restricted/modified version and the separation for the unmodified one,
  code Created bridge if the modified version is the link claimed, else Analogy.
- If the source proves a correspondence and also shows a difference that is irrelevant
  to the claimed correspondence, code the bridge.
- "Frontier" in a file name does not decide the category; the theorems do.

## Binary features (each true/false, decided independently of the category)

(a) **Uses a factor-through / "known from a view" relation.**
    True iff some theorem relevant to the link states that a quantity/function/predicate
    is determined by, factors through, or is recoverable from another map/view/observable
    (e.g. f = g ∘ v, "KnowsAt", "FactorsThrough", conditional-entropy-zero, an estimator
    that is a function of the measurement outcome), OR the link's identification is
    itself such a statement. False if factor-through language appears only in unrelated
    theorems of the same file.

(b) **Asserts an exact shared invariant.**
    True iff a theorem relevant to the link states an equality (or exact equivalence)
    between a count, value, polynomial, or identity computed on side A and one computed
    on side B (e.g. number of X on A = number of Y on B; two recursions give the same
    sequence). A factor-through iff can also be an exact equivalence; if the equality is
    between quantities of the two sides, mark (b) true as well.

(c) **The shared shape is generic.**
    True iff the common structure the link relies on holds for arbitrary structures of
    that type (e.g. any two functions, any partial order, any monoid), so the match does
    not depend on the specific mathematics of A and B. Decision: if the shared property
    could be re-proved verbatim with A and B replaced by generic objects of the same
    kind, (c) is true. If the match uses specific constants, specific recursions, or
    specific objects of A and B, (c) is false. If the link is a separation with no shared
    structure beyond a vague resemblance, (c) is false unless the resemblance itself is
    generic.

(d) **Direction mismatch.**
    True iff the two sides have an inherent direction (order of operations, source vs
    target, forward vs inverse, time/causality, inclusion order of views) and the
    correspondence would require matching them in opposite directions, or a proved
    statement shows the correspondence holds one way but not the other.

(e) **Reversibility mismatch.**
    True iff one side has an inverse/undo/recovery operation (or is an involution,
    bijection, or reversible process) while the corresponding operation on the other side
    is proved not to be invertible/recoverable.

## Confidence
"high" = theorem statements decide the category directly; "medium" = judgement needed
about native vocabulary or relevance; "low" = source unclear or endpoints ambiguous.

## Output record per edge
{id, endpoints, sources, category, features:{a,b,c,d,e}, justification, theorems:[...],
 confidence, contaminated}
