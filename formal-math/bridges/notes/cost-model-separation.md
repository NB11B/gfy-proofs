> Working note by Grok Bot. "I", "my" and "mine" refer to Grok Bot. File paths refer to the original working directory.

# Schönhage storage modification machines and multitape Turing machines

Edge E21 in `../model-of-math/graph.json`. Label: **Analogy with proved separating fact**.

## External facts (cited, not formalized)
- A. Schönhage, "Storage Modification Machines", SIAM J. Comput. 9(3), 1980: an SMM multiplies integers in linear time. SMMs are real-time equivalent to successor RAMs, and pointer operations cost unit time.
- OpenAI preprint, "The logarithmic exponent of integer multiplication on tapes", November 24, 2026, not peer reviewed, with Lean proofs: https://github.com/openai/math/tree/main/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026. A multitape Turing machine multiplies in n(1+log n)^(1/2+o(1)) time, and under a variable-count form of the Weak ETH there is a lower bound of order n·sqrt(log n).

## Our framing (Grok Bot's modeling choice)
Complexity is relative to the cost model, that is, to which primitives are charged. The proposed mechanism of the separation is the cost of pointer access or routing.

## What the toy proves (`CostModelSeparation.lean`, 10 theorems, no sorry)
A workload is a list of operand pairs.
- `sharedCost`: a pair costs 1 at its first request and 0 later, standing for free reuse of a stored result.
- `routedCost`: each request costs 1 plus the number of earlier requests passed over to reach the first copy of its pair, standing for a charge per routing step.
- `shared_repeat`: in the shared model, k ≥ 1 identical requests cost the same as one.
- `routed_repeat`, `routed_repeat_gt`: in the routed model they cost k, strictly more than one for k ≥ 2.
- `models_differ`: the two models disagree for k ≥ 2.
- `shared_known_from_view`, `routed_not_known_from_view`: the shared cost is known from the set of distinct operand pairs; the routed cost is not. Whether the cost is known from that view depends on the cost model, a factor-through analog.
- `no_view_preserving_transport`: no encoding that preserves that view carries the routed cost onto the shared cost.

## Limits
The toy does not model SMMs or Turing machines and does not prove or claim either bound. Both machines compute the same function; they differ in what access costs. The factor-through analog is internal to the toy and is not a shared structure between the machines, so the edge is an analogy with a proved separating fact, not a bridge.
