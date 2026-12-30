#!/usr/bin/env python3
import json
SRC = "/workspace/research/bridges/model-of-math/graph.json"
OUT = "/workspace/research/blind-coding/edges_stripped.json"
BAD = ["label", "relation", "feature", "direction", "reversib", "bridge", "analogy", "kind", "class"]
def bad(k):
    return any(b in k.lower() for b in BAD)
g = json.load(open(SRC))
nodes = {n["id"]: {k: v for k, v in n.items() if not bad(k)} for n in g["nodes"]}
edges = []
for e in g["edges"]:
    edges.append({
        "id": e["id"],
        "a": nodes.get(e["source"], {"id": e["source"]}),
        "b": nodes.get(e["target"], {"id": e["target"]}),
        "file": e.get("file"),
    })
json.dump({"edges": edges}, open(OUT, "w"), indent=1)
print("wrote", len(edges), "edges")
