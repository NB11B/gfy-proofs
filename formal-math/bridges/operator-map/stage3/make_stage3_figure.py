#!/usr/bin/env python3
"""Render Stage 3 Longer-Route & Minimal Generating Set Figure (Pass 2 — Antichain, Strict vs Domain-Restricted)."""
import csv
import json
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

S3 = Path(__file__).resolve().parent
rows = list(csv.DictReader((S3 / "longer_routes.csv").open(encoding="utf-8")))
analysis = json.loads((S3 / "stage3_analysis.json").read_text(encoding="utf-8"))

ALL_OPS = [
    "inv", "half", "minus", "sqr", "exp", "ln", "sqrt", "sigma",
    "sin", "cos", "tan", "arcsin", "arccos", "arctan",
    "sinh", "cosh", "tanh", "arsinh", "arcosh", "artanh",
    "add", "sub", "mul", "div", "avg", "logx", "pow", "hypot",
]
REDISCOVERED = {r["target"] for r in analysis["rediscovery"] if r["exact_rediscovered"]}

counts_proved = {op: 0 for op in ALL_OPS}
counts_grid = {op: 0 for op in ALL_OPS}
for r in rows:
    op = r["target"]
    if r["evidence_level"] == "proved_lean":
        counts_proved[op] += 1
    else:
        counts_grid[op] += 1

def load_font(size: int, bold: bool = False, mono: bool = False):
    if mono:
        paths = ["/usr/share/fonts/truetype/dejavu/DejaVuSansMono-Bold.ttf" if bold else "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"]
    else:
        paths = [
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf" if bold else "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf" if bold else "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
        ]
    for p in paths:
        try:
            return ImageFont.truetype(p, size)
        except Exception:
            pass
    return ImageFont.load_default()

W, H = 1780, 1080
img = Image.new("RGB", (W, H), (252, 253, 254))
d = ImageDraw.Draw(img)

f_title = load_font(27, bold=True)
f_sub = load_font(15)
f_panel = load_font(19, bold=True)
f_pnote = load_font(14)
f_mono = load_font(14, mono=True)
f_mono_b = load_font(14, bold=True, mono=True)
f_small = load_font(14)
f_small_b = load_font(14, bold=True)
f_num = load_font(15, bold=True)

# Header
d.text((40, 20), "Stage 3 Operator Map — Antichain Longer-Route Enumeration & Minimal Generating Sets", fill=(20, 28, 38), font=f_title)
d.text((40, 56), "28 real catalog ops  |  Pruned search (sizes 1–3 + size-4 u(b(u(x),u(y))), no route cap)  |  e ← exp, π ← arctan, −1 ← minus  |  22 Stage-3 + 12 domain Lean theorems", fill=(80, 92, 104), font=f_sub)
d.line([(40, 86), (W - 40, 86)], fill=(215, 222, 230), width=2)

# ================= LEFT PANEL: MINIMAL ROUTES PER OPERATOR =================
lx0, ly0, lx1, ly1 = 40, 104, 920, 1040
d.rounded_rectangle([lx0, ly0, lx1, ly1], radius=10, fill=(255, 255, 255), outline=(215, 222, 230), width=2)
d.text((lx0 + 20, ly0 + 14), f"A. Recorded Minimal Dependency Routes per Operator ({len(rows)} total)", fill=(20, 28, 38), font=f_panel)
d.text((lx0 + 20, ly0 + 40), "[R] exact Stage-2 recipe rediscovered (8/8 size ≤ 4)   |   [0] size-7 recipe beyond bound", fill=(95, 105, 118), font=f_pnote)

# Legend
d.rectangle([lx0 + 20, ly0 + 66, lx0 + 38, ly0 + 82], fill=(27, 120, 55))
d.text((lx0 + 46, ly0 + 65), f"proved_lean ({sum(counts_proved.values())} CSV routes + catalog sigma)", fill=(30, 40, 50), font=f_small)
d.rectangle([lx0 + 390, ly0 + 66, lx0 + 408, ly0 + 82], fill=(67, 147, 195))
d.text((lx0 + 416, ly0 + 65), "numerical_grid (uncapped antichain)", fill=(30, 40, 50), font=f_small)

bar_x0 = lx0 + 150
bar_max_w = 670
max_k = 2 * ((max(counts_proved[o] + counts_grid[o] for o in ALL_OPS) + 1) // 2)
row_h = 28
top_y = ly0 + 96

for tick in range(0, max_k + 1, 2):
    gx = bar_x0 + int(bar_max_w * tick / max_k)
    d.line([(gx, top_y - 6), (gx, top_y + len(ALL_OPS) * row_h + 6)], fill=(235, 240, 245), width=1)
    d.text((gx - 5, top_y + len(ALL_OPS) * row_h + 12), str(tick), fill=(95, 105, 118), font=f_small)

for idx, op in enumerate(ALL_OPS):
    ry = top_y + idx * row_h
    if idx == 20:
        d.line([(lx0 + 16, ry - 3), (lx1 - 16, ry - 3)], fill=(150, 160, 172), width=2)
        d.text((lx1 - 135, ry - 21), "Unary (20)", fill=(100, 110, 122), font=f_small_b)
        d.text((lx1 - 135, ry + 2), "Binary (8)", fill=(100, 110, 122), font=f_small_b)
    p = counts_proved[op]
    g = counts_grid[op]
    tot = p + g
    tag = " [R]" if op in REDISCOVERED else (" [0]" if tot == 0 else "")
    lbl_col = (178, 24, 43) if tot == 0 else ((20, 100, 45) if p > 0 else (30, 40, 50))
    d.text((lx0 + 18, ry + 4), f"{op}{tag}", fill=lbl_col, font=f_mono_b if p > 0 or tot == 0 else f_mono)
    pw = int(bar_max_w * p / max_k)
    gw = int(bar_max_w * g / max_k)
    if pw > 0:
        d.rectangle([bar_x0, ry + 4, bar_x0 + pw, ry + 20], fill=(27, 120, 55))
    if gw > 0:
        d.rectangle([bar_x0 + pw, ry + 4, bar_x0 + pw + gw, ry + 20], fill=(67, 147, 195))
    d.text((bar_x0 + pw + gw + 8, ry + 4), str(tot), fill=(40, 50, 60), font=f_small_b)

d.text((bar_x0 + 155, top_y + len(ALL_OPS) * row_h + 34), "Minimal genuine dep_ops routes recorded (zero route cap)", fill=(70, 80, 92), font=f_small)

# ================= RIGHT PANEL: MINIMAL GENERATING SETS =================
rx0, ry0, rx1, ry1 = 950, 104, W - 40, 1040
d.rounded_rectangle([rx0, ry0, rx1, ry1], radius=10, fill=(255, 255, 255), outline=(215, 222, 230), width=2)
d.text((rx0 + 20, ry0 + 14), "B. Minimal Generating Sets Over Recorded Routes", fill=(20, 28, 38), font=f_panel)
d.text((rx0 + 20, ry0 + 40), "Strict (exact real domain match) vs. Domain-Restricted  |  e←exp, π←arctan, −1←minus", fill=(95, 105, 118), font=f_pnote)

# Legend
d.rectangle([rx0 + 20, ry0 + 66, rx0 + 38, ry0 + 82], fill=(27, 120, 55))
d.text((rx0 + 46, ry0 + 65), "Strict (exact real domain match)", fill=(30, 40, 50), font=f_small)
d.rectangle([rx0 + 335, ry0 + 66, rx0 + 353, ry0 + 82], fill=(118, 42, 131))
d.text((rx0 + 361, ry0 + 65), "All equiv. (incl. domain-restricted)", fill=(30, 40, 50), font=f_small)

regimes = [
    ("S1_stage2_proved_strict", ["S1: Stage 2", "Lean only", "Strict"], (27, 120, 55)),
    ("S2_stage2_proved_all_equiv", ["S2: Stage 2", "Lean only", "All Equiv."], (118, 42, 131)),
    ("S3_stage2_plus_stage3_proved_strict", ["S3: Stg 2+3", "Lean only", "Strict"], (27, 120, 55)),
    ("S4_all_recorded_strict", ["S4: All Rec.", "Symb. + grid", "Strict"], (67, 147, 195)),
    ("D1_stage2_plus_stage3_proved_all_equiv", ["D1: Stg 2+3", "Lean only", "All Equiv."], (118, 42, 131)),
    ("D2_all_recorded_all_equiv", ["D2: All Rec.", "Symb. + grid", "All Equiv."], (153, 112, 171)),
]

chart_x0 = rx0 + 68
chart_x1 = rx1 - 30
chart_y0 = ry0 + 118
chart_y1 = ry0 + 475
max_ops = 15

for val in range(0, 16, 3):
    gy = chart_y1 - int((chart_y1 - chart_y0) * val / max_ops)
    d.line([(chart_x0, gy), (chart_x1, gy)], fill=(235, 240, 245), width=1)
    d.text((rx0 + 30, gy - 8), f"{val:2d}", fill=(95, 105, 118), font=f_small)

d.line([(chart_x0, chart_y1), (chart_x1, chart_y1)], fill=(120, 130, 142), width=2)
d.line([(chart_x0, chart_y0), (chart_x0, chart_y1)], fill=(120, 130, 142), width=2)

slot_w = (chart_x1 - chart_x0) // len(regimes)
bar_w = 68
for i, (k, lbl_lines, col) in enumerate(regimes):
    ms = analysis["generating_sets"][k]["min_size"]
    cx = chart_x0 + i * slot_w + slot_w // 2
    bx0, bx1 = cx - bar_w // 2, cx + bar_w // 2
    h_tot = int((chart_y1 - chart_y0) * ms / max_ops)
    d.rectangle([bx0, chart_y1 - h_tot, bx1, chart_y1], fill=col, outline=(40, 40, 40), width=1)
    d.text((cx - 24, chart_y1 - h_tot - 24), f"{ms} ops", fill=(20, 28, 38), font=f_num)
    for li, line in enumerate(lbl_lines):
        d.text((cx - 42, chart_y1 + 10 + li * 18), line, fill=(35, 45, 55), font=f_small_b if li == 0 else f_small)

# Summary box
bx0, by0, bx1, by1 = rx0 + 20, ry0 + 558, rx1 - 20, ry1 - 18
d.rounded_rectangle([bx0, by0, bx1, by1], radius=8, fill=(246, 248, 251), outline=(210, 218, 226), width=1)

lines = [
    ("Minimal Generating Sets (minimal over recorded routes only):", True, (20, 28, 38)),
    ("S1 (13, strict):  Stage 2 proved only (needs mul, sqrt, sigma, 6 trig)", False, (40, 50, 62)),
    ("S2 (11, all eq):  Stage 2 proved (+ domain-restricted mul, sqrt)", False, (40, 50, 62)),
    ("S3 = S4 (6, STRICT PROVED): {arcsin, exp, logx, mul, sin, sqrt}", False, (20, 100, 45)),
    ("D1 = D2 (4, ALL-EQ PROVED): {arcsin, exp, logx, sin}", False, (100, 30, 115)),
    ("", False, (0, 0, 0)),
    ("Selected strict routes; 11 Stage-2 recipes have explicit domain proofs:", True, (20, 28, 38)),
    ("• div(x, y)   = logx(exp(y), exp(x))      [Real.logb; dom <-> y != 0]", False, (20, 100, 45)),
    ("• ln(x)       = logx(exp(1), x)           [Real.logb; dom <-> x > 0]", False, (20, 100, 45)),
    ("• minus(x)    = ln(inv(exp(x)))           [strict on R, no -1 needed]", False, (40, 50, 62)),
    ("• sub(x, y)   = ln(div(exp(x), exp(y)))   [strict on R^2]", False, (40, 50, 62)),
    ("• mul(x, y)   = ln(pow(exp(x), y))        [strict on R^2]", False, (40, 50, 62)),
    ("• arctan(x)   = arcsin(div(x, hypot(x,1)))[strict on R, |x/hypot|<=1]", False, (20, 100, 45)),
    ("• arccos(x)   = sub(arcsin(1), arcsin(x)) [strict on [-1,1], no pi!]", False, (40, 50, 62)),
    ("• artanh(x)   = half(ln((1+x)/(1-x)))     [same domain: -1 < x < 1]", False, (40, 50, 62)),
]

ty = by0 + 14
for text, is_bold, col in lines:
    if text == "":
        ty += 6
        continue
    d.text((bx0 + 14, ty), text, fill=col, font=f_small_b if is_bold else f_mono)
    ty += 23

out_path = S3 / "stage3_operator_map.png"
img.save(out_path)
print("Saved:", out_path)
