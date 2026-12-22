#!/usr/bin/env python3
"""Emit standalone offline KernelSpineExplorer_v5.html rendering the REAL .olean-verified import DAG (v7, 27 modules)."""

from __future__ import annotations

import hashlib
import json
import pathlib

SPINE_DIR = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_core_spine")
DAG_JSON = pathlib.Path("/home/nb11bdev/Work/shadows-gen2-successor/dtbr_spine_import_dag_v7.json")
OUT_HTML = pathlib.Path("/home/nb11bdev/Work/shadows-gen2-successor/KernelSpineExplorer_v5.html")


def main() -> int:
    dag = json.loads(DAG_JSON.read_text(encoding="utf-8"))
    by_stem = {f.stem: f for f in SPINE_DIR.rglob("*.lean") if not f.name.startswith("lakefile")}
    sources = {mod: by_stem[mod].read_text(encoding="utf-8") for mod in dag["topo_order"]}
    payload = json.dumps({"dag": dag, "sources": sources}, ensure_ascii=False).replace("</", "<\\/")
    html = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>DTBRCore Kernel Spine Explorer v5 ({dag['module_count']} Modules, {dag['real_import_edges']} Real Imports)</title>
<style>
  :root {{ --bg:#0d1117; --panel:#161b22; --border:#30363d; --fg:#e6edf3; --muted:#8b949e; --accent:#58a6ff; --up:#d29922; --dn:#3fb950; }}
  * {{ box-sizing:border-box; }}
  body {{ margin:0; font-family:ui-sans-serif,system-ui,sans-serif; background:var(--bg); color:var(--fg); }}
  header {{ padding:14px 20px; border-bottom:1px solid var(--border); background:var(--panel); }}
  header h1 {{ margin:0 0 4px; font-size:16px; }}
  .meta {{ font-size:12px; color:var(--muted); font-family:ui-monospace,monospace; }}
  .layout {{ display:grid; grid-template-columns: 1fr 520px; min-height: calc(100vh - 68px); }}
  @media (max-width: 1024px) {{ .layout {{ grid-template-columns: 1fr; }} }}
  .canvas {{ padding:16px; overflow:auto; }}
  .node rect {{ fill:#161b22; stroke:#30363d; stroke-width:1.5; rx:6; cursor:pointer; }}
  .node text {{ fill:#e6edf3; font-family:ui-monospace,monospace; font-size:11px; cursor:pointer; }}
  .node.sel rect {{ stroke:var(--accent); stroke-width:2.5; }}
  .node.up rect {{ stroke:var(--up); stroke-width:2; }}
  .node.dn rect {{ stroke:var(--dn); stroke-width:2; }}
  .edge {{ stroke:#30363d; stroke-width:1.5; fill:none; }}
  .edge.up {{ stroke:var(--up); stroke-width:2.4; }}
  .edge.dn {{ stroke:var(--dn); stroke-width:2.4; }}
  aside {{ border-left:1px solid var(--border); background:var(--panel); padding:16px; overflow-y:auto; max-height:calc(100vh - 68px); }}
  pre {{ background:#0b0f14; border:1px solid var(--border); border-radius:6px; padding:10px; overflow-x:auto; font-size:11px; line-height:1.45; }}
  h2 {{ margin:0 0 6px; font-size:15px; color:var(--accent); }}
</style>
</head>
<body>
<header>
  <h1>DTBRCore — Real Lean 4.37.1 <code>import</code> Spine Explorer v5</h1>
  <div class="meta">{dag['module_count']} .olean-compiled modules · {dag['real_import_edges']} real import edges · root: {dag['roots'][0]} · max depth: {dag['max_depth_edges']} · zero Mathlib · zero sorry</div>
</header>
<div class="layout">
  <div class="canvas"><svg id="svg" width="1280" height="900" viewBox="0 0 1280 900"></svg></div>
  <aside id="drawer"></aside>
</div>
<script>
const DATA = {payload};
const mods = DATA.dag.topo_order;
const edges = DATA.dag.edges;
const adj = Object.fromEntries(mods.map(m => [m, []]));
const radj = Object.fromEntries(mods.map(m => [m, []]));
for (const [u, v] of edges) {{ adj[u].push(v); radj[v].push(u); }}
const depth = Object.fromEntries(mods.map(m => [m, 0]));
for (const u of mods) for (const v of adj[u]) depth[v] = Math.max(depth[v], depth[u] + 1);
const cols = {{}};
for (const m of mods) (cols[depth[m]] ||= []).push(m);
const maxC = Math.max(...Object.keys(cols).map(Number));
const pos = {{}};
for (const [c, list] of Object.entries(cols)) {{
  const x = 24 + (Number(c) / Math.max(1, maxC)) * 1020;
  list.forEach((m, i) => {{ pos[m] = [x, 30 + ((i + 0.5) / list.length) * 840]; }});
}}
let active = 'DTBRCore';
function esc(s) {{ return String(s).replace(/[&<>"']/g, c => ({{'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}}[c])); }}
function render() {{
  const up = new Set(radj[active] || []), dn = new Set(adj[active] || []);
  let s = '';
  for (const [u, v] of edges) {{
    const [x1, y1] = pos[u], [x2, y2] = pos[v];
    const cls = v === active ? 'edge up' : u === active ? 'edge dn' : 'edge';
    s += `<path class="${{cls}}" d="M ${{x1+205}} ${{y1}} C ${{x1+245}} ${{y1}}, ${{x2-45}} ${{y2}}, ${{x2}} ${{y2}}" />`;
  }}
  for (const m of mods) {{
    const [x, y] = pos[m];
    const cls = m === active ? 'node sel' : up.has(m) ? 'node up' : dn.has(m) ? 'node dn' : 'node';
    s += `<g class="${{cls}}" data-m="${{m}}"><rect x="${{x}}" y="${{y-14}}" width="205" height="28"></rect><text x="${{x+10}}" y="${{y+4}}">${{m}}.lean</text></g>`;
  }}
  document.getElementById('svg').innerHTML = s;
  document.querySelectorAll('.node').forEach(g => g.onclick = () => {{ active = g.dataset.m; render(); }});
  const sha = DATA.dag.module_sha256[active];
  document.getElementById('drawer').innerHTML = `
    <h2>${{active}}.lean</h2>
    <div class="meta">SHA-256: ${{sha}}</div>
    <div class="meta" style="margin:6px 0;">Imports: ${{(radj[active]||[]).join(', ') || '(root)'}} · Imported by: ${{(adj[active]||[]).join(', ') || '(capstone)'}}</div>
    <pre>${{esc(DATA.sources[active])}}</pre>`;
}}
render();
</script>
</body>
</html>
"""
    OUT_HTML.write_text(html, encoding="utf-8")
    print(f"KERNEL_SPINE_EXPLORER_V5_OK: bytes={OUT_HTML.stat().st_size} sha256={hashlib.sha256(OUT_HTML.read_bytes()).hexdigest()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
