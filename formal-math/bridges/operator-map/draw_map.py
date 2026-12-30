from pathlib import Path
#!/usr/bin/env python3
"""Render Stage 1 Catalog Rebuild Map PNG using PIL (v2: zero label overlaps)."""
import math
from PIL import Image, ImageDraw, ImageFont

W, H = 1600, 980
img = Image.new("RGB", (W, H), (250, 251, 253))
draw = ImageDraw.Draw(img)

def load_font(size: int, bold: bool = False):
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

f_title = load_font(30, bold=True)
f_sub = load_font(18, bold=False)
f_sec = load_font(20, bold=True)
f_node = load_font(24, bold=True)
f_meta = load_font(15, bold=False)
f_edge = load_font(14, bold=True)
f_leg = load_font(16, bold=False)
f_leg_b = load_font(16, bold=True)

# Header
draw.rectangle([0, 0, W, 96], fill=(24, 38, 61))
draw.text((36, 16), "Stage 1 Rational Operator Map: Size ≤ 2 Catalog Rebuild Graph", font=f_title, fill=(255, 255, 255))
draw.text((36, 58), "Exact symbolic equivalence over Q(x, y) + guard-line refusals  •  9 rational catalog operators  •  43 templates, 639 fillings", font=f_sub, fill=(195, 212, 235))

# Family cluster panels
draw.rounded_rectangle([32, 118, 804, 790], radius=16, fill=(242, 246, 252), outline=(185, 202, 226), width=2)
draw.text((54, 132), "ADDITIVE / AVERAGING COMPONENT  (all total)", font=f_sec, fill=(38, 68, 110))

draw.rounded_rectangle([832, 118, 1568, 790], radius=16, fill=(244, 248, 245), outline=(182, 212, 194), width=2)
draw.text((854, 132), "MULTIPLICATIVE / RECIPROCAL COMPONENT", font=f_sec, fill=(32, 92, 68))

NODES = {
    "sub":   (185, 255, 164, 80, "sub  (-)",   "BT • total",        "core3"),
    "avg":   (565, 255, 164, 80, "avg",        "RTTTTD • total",    "core3"),
    "minus": (185, 485, 164, 80, "minus (-x)", "RDTTDD • total",    "derived"),
    "half":  (565, 485, 164, 80, "half (x/2)", "RDTDTT • total",    "derived"),
    "add":   (375, 695, 164, 80, "add  (+)",   "BD • total",        "derived"),

    "mul":   (990, 275, 184, 84, "mul  (×)",   "BB • total",        "strict_only"),
    "div":   (1410, 275, 174, 80, "div  (/)",  "BR • ref: y=0",     "core3"),
    "sqr":   (990, 585, 174, 80, "sqr (x²)",   "RDTTTD • total",    "derived"),
    "inv":   (1410, 585, 174, 80, "inv (1/x)", "RDTDTD • ref: x=0", "derived"),
}

STYLES = {
    "core3":       ((224, 238, 255), (34, 92, 178), (20, 48, 92)),
    "strict_only": ((255, 240, 224), (196, 86, 18), (120, 42, 8)),
    "derived":     ((255, 255, 255), (96, 114, 138), (35, 45, 58)),
}

labels_to_draw = []

def draw_arrow(p1, p2, color, width=3, dashed=False, label="", label_pos=None, curve=0.0):
    x1, y1 = p1
    x2, y2 = p2
    mx, my = (x1 + x2) / 2, (y1 + y2) / 2
    dx, dy = x2 - x1, y2 - y1
    dist = math.hypot(dx, dy)
    nx, ny = -dy / dist, dx / dist
    cx, cy = mx + nx * curve, my + ny * curve

    steps = 56
    pts = []
    for i in range(steps + 1):
        t = i / steps
        px = (1 - t)**2 * x1 + 2 * (1 - t) * t * cx + t**2 * x2
        py = (1 - t)**2 * y1 + 2 * (1 - t) * t * cy + t**2 * y2
        pts.append((px, py))

    if not dashed:
        draw.line(pts, fill=color, width=width)
    else:
        for i in range(0, steps, 4):
            seg = pts[i:min(i + 3, steps + 1)]
            if len(seg) >= 2:
                draw.line(seg, fill=color, width=width)

    ex, ey = pts[-1]
    bx, by = pts[-4]
    ang = math.atan2(ey - by, ex - bx)
    ah = 13
    a1 = (ex - ah * math.cos(ang - 0.42), ey - ah * math.sin(ang - 0.42))
    a2 = (ex - ah * math.cos(ang + 0.42), ey - ah * math.sin(ang + 0.42))
    draw.polygon([(ex, ey), a1, a2], fill=color)

    if label:
        if label_pos is None:
            lx = 0.25 * x1 + 0.5 * cx + 0.25 * x2
            ly = 0.25 * y1 + 0.5 * cy + 0.25 * y2
        else:
            lx, ly = label_pos
        labels_to_draw.append((lx, ly, label, color))

def edge_pt(node_key, side):
    cx, cy, w, h = NODES[node_key][:4]
    if side == "top": return (cx, cy - h/2 - 2)
    if side == "bot": return (cx, cy + h/2 + 2)
    if side == "left": return (cx - w/2 - 2, cy)
    if side == "right": return (cx + w/2 + 2, cy)
    return (cx, cy)

STRICT_COL = (26, 98, 168)
VALUE_COL  = (204, 78, 20)

# Additive/Averaging strict edges
draw_arrow(edge_pt("sub", "bot"), edge_pt("minus", "top"), STRICT_COL, 3, False, "LeftSelfDiag(sub)", (148, 370), curve=0)
draw_arrow(edge_pt("sub", "right"), edge_pt("half", "left"), STRICT_COL, 3, False, "DiagFeed(avg, sub)", (375, 345), curve=-20)
draw_arrow(edge_pt("avg", "bot"), edge_pt("half", "top"), STRICT_COL, 3, False, "with sub", (612, 370), curve=0)
draw_arrow(edge_pt("minus", "bot"), edge_pt("add", "left"), STRICT_COL, 3, False, "RightTwist(sub, minus)", (190, 625), curve=28)
draw_arrow(edge_pt("add", "right"), edge_pt("avg", "right"), STRICT_COL, 3, False, "PostComp(half, add)", (712, 608), curve=210)
draw_arrow(edge_pt("add", "top"), edge_pt("sub", "bot"), STRICT_COL, 2, False, "RightTwist(add, minus)", (375, 515), curve=-40)

# Multiplicative/Reciprocal edges
draw_arrow(edge_pt("mul", "bot"), edge_pt("sqr", "top"), STRICT_COL, 3, False, "Diag(mul)", (942, 430), curve=0)
draw_arrow(edge_pt("div", "bot"), edge_pt("inv", "top"), STRICT_COL, 3, False, "LeftSelfDiag(div)", (1465, 430), curve=0)
draw_arrow(edge_pt("mul", "right"), edge_pt("div", "left"), STRICT_COL, 3, False, "RightTwist(mul, inv)", (1205, 212), curve=-45)

# Value-only (refusal-splitting!) edges
draw_arrow(edge_pt("div", "left"), edge_pt("mul", "right"), VALUE_COL, 3, True, "RightTwist(div, inv)  [ref: y=0]", (1205, 340), curve=-45)
draw_arrow(edge_pt("inv", "left"), edge_pt("sqr", "right"), VALUE_COL, 3, True, "div(x, inv(x))  [ref: x=0]", (1200, 662), curve=48)

# Draw nodes
for key, (cx, cy, w, h, name, meta, style) in NODES.items():
    fill, border, tcol = STYLES[style]
    bw = 4 if style in ("core3", "strict_only") else 2
    draw.rounded_rectangle([cx - w/2, cy - h/2, cx + w/2, cy + h/2], radius=12, fill=fill, outline=border, width=bw)
    nb = draw.textbbox((0, 0), name, font=f_node)
    nw = nb[2] - nb[0]
    draw.text((cx - nw/2, cy - h/2 + 12), name, font=f_node, fill=tcol)
    mb = draw.textbbox((0, 0), meta, font=f_meta)
    mw = mb[2] - mb[0]
    draw.text((cx - mw/2, cy + 10), meta, font=f_meta, fill=(80, 92, 108))

# Draw edge labels on top so none are clipped
for lx, ly, label, color in labels_to_draw:
    bbox = draw.textbbox((0, 0), label, font=f_edge)
    tw, th = bbox[2] - bbox[0], bbox[3] - bbox[1]
    pad = 5
    draw.rounded_rectangle([lx - tw/2 - pad, ly - th/2 - pad, lx + tw/2 + pad, ly + th/2 + pad],
                           radius=6, fill=(255, 255, 255), outline=color, width=1)
    draw.text((lx - tw/2, ly - th/2 - 1), label, font=f_edge, fill=color)

# Callout badge above mul (cleanly left of RightTwist arrow)
draw.rounded_rectangle([866, 178, 1096, 212], radius=8, fill=(255, 240, 224), outline=VALUE_COL, width=2)
draw.text((878, 187), "Only strict unrebuildable op", font=f_edge, fill=VALUE_COL)

# Footer legend & summary strip
draw.rounded_rectangle([32, 812, 1568, 954], radius=12, fill=(255, 255, 255), outline=(190, 200, 214), width=2)

draw.line([(58, 845), (118, 845)], fill=STRICT_COL, width=4)
draw.text((130, 835), "Strict rebuild edge (same value AND same refusal domain)", font=f_leg, fill=(30, 40, 55))

draw.line([(620, 845), (642, 845)], fill=VALUE_COL, width=4)
draw.line([(652, 845), (674, 845)], fill=VALUE_COL, width=4)
draw.text((688, 835), "Value-only rebuild edge (agrees where defined, adds refusal guard)", font=f_leg, fill=VALUE_COL)

draw.rounded_rectangle([58, 876, 86, 898], radius=4, fill=(224, 238, 255), outline=(34, 92, 178), width=3)
draw.text((98, 877), "Value-only 3-op closure basis: {avg, div, sub}  (or {div, half, sub})", font=f_leg_b, fill=(24, 62, 120))

draw.rounded_rectangle([720, 876, 748, 898], radius=4, fill=(255, 240, 224), outline=VALUE_COL, width=3)
draw.text((760, 877), "Strict 4-op closure basis adds mul: {avg, div, mul, sub}  (4 total of size 4)", font=f_leg_b, fill=(140, 52, 10))

draw.text((58, 916), "Stage 1 exact totals (size ≤ 2):  43 templates (all distinct)  •  639 concrete fillings  •  194 strict behaviors  •  179 value classes  •  11 refusal splits  •  21 Lean 4 theorems (0 sorry)", font=f_leg, fill=(75, 86, 100))

out_path = str(Path(__file__).resolve().parent / "catalog_rebuild_map.png")
img.save(out_path)
print("Saved", out_path)
