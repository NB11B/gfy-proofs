#!/usr/bin/env python3
# Strips graph.json to edge id, endpoint node names/descriptions, and source Lean file names.
# Never prints the original. Prints only the KEY NAMES (structure), never values.
import json, re, sys
SRC = "/workspace/research/bridges/model-of-math/graph.json"
OUT = "/workspace/research/blind-coding/edges_stripped.json"
BAD = ["label", "relation", "feature", "direction", "reversib", "bridge", "analogy", "kind", "class"]
def bad(k):
    k = k.lower()
    return any(b in k for b in BAD)
g = json.load(open(SRC))
def shape(o, depth=0):
    if isinstance(o, dict):
        return {k: ("<dropped>" if bad(k) else shape(v, depth+1)) for k, v in o.items()}
    if isinstance(o, list):
        return [shape(o[0], depth+1), f"...len={len(o)}"] if o else []
    return type(o).__name__
print(json.dumps(shape(g), indent=1))
