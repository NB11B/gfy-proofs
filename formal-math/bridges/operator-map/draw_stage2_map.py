#!/usr/bin/env python3
"""Render Stage 2 Full 36-Tag Catalog Operator Map PNG (plain, legible labels)."""
import math
from PIL import Image, ImageDraw, ImageFont

W, H = 1680, 1020
img = Image.new("RGB", (W, H), (251, 252, 253))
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
f_sub = load_font(17, bold=False)
f_sec = load_font(18, bold=True)
f_node = load_font(20, bold=True)
f_meta = load_font(14, bold=False)
f_edge = load_font(14, bold=True)
f_leg = load_font(15, bold=False)
f_leg_b = load_font(15, bold=True)

# Header
draw.rectangle([0, 0, W, 92], fill=(28, 39, 54))
draw.text((34, 15), "Stage 2 Operator Map: Full 36-Tag Catalog (Real Main Map + Complex Chart)", font=f_title, fill=(255, 255, 255))
draw.text((34, 56), "20 unary + 8 binary recipes + 6 constants (2 ports)  •  Evidence levels separated: Proved in Lean vs. Catalog complex lowering", font=f_sub, fill=(198, 212, 230))

# Group boxes (4 clean tiers/regions)
# 1. Stage 1 Rational Core (top-left)
draw.rounded_rectangle([32, 114, 560, 495], radius=14, fill=(242, 246, 252), outline=(140, 168, 206), width=2)
draw.text((50, 128), "STAGE 1 RATIONAL CORE (9 ops, exact Q(x,y))", font=f_sec, fill=(32, 62, 108))

# 2. exp / ln Bridge Hub (top-center)
draw.rounded_rectangle([590, 114, 1040, 495], radius=14, fill=(242, 250, 245), outline=(92, 156, 116), width=2)
draw.text((608, 128), "EXP / LN BRIDGE HUB (2 ops + const 1)", font=f_sec, fill=(24, 92, 56))

# 3. Real Analytic & Hyperbolic Closure (top-right + bottom-right)
draw.rounded_rectangle([1070, 114, 1648, 845], radius=14, fill=(247, 249, 252), outline=(148, 164, 184), width=2)
draw.text((1088, 128), "REAL CLOSURE FROM RATIONAL + EXP/LN (11 ops)", font=f_sec, fill=(44, 58, 78))

# 4. Circular Trig & Inverse Trig (bottom-left + bottom-center)
draw.rounded_rectangle([32, 520, 1040, 845], radius=14, fill=(254, 248, 242), outline=(206, 146, 98), width=2)
draw.text((50, 534), "CIRCULAR TRIG & INVERSE TRIG (6 ops — outside real exp/ln; lowered via complex i)", font=f_sec, fill=(146, 68, 20))

def draw_box(cx, cy, w, h, title, sub, fill, border, tcol=(25, 35, 48)):
    draw.rounded_rectangle([cx - w/2, cy - h/2, cx + w/2, cy + h/2], radius=10, fill=fill, outline=border, width=3)
    tb = draw.textbbox((0, 0), title, font=f_node)
    draw.text((cx - (tb[2]-tb[0])/2, cy - h/2 + 9), title, font=f_node, fill=tcol)
    sb = draw.textbbox((0, 0), sub, font=f_meta)
    draw.text((cx - (sb[2]-sb[0])/2, cy + 7), sub, font=f_meta, fill=(80, 92, 106))

def draw_arrow(p1, p2, color, width=3, dashed=False, label="", lpos=None):
    x1, y1 = p1; x2, y2 = p2
    if not dashed:
        draw.line([(x1, y1), (x2, y2)], fill=color, width=width)
    else:
        dist = math.hypot(x2 - x1, y2 - y1)
        steps = max(2, int(dist / 12))
        for i in range(0, steps, 2):
            t0 = i / steps; t1 = min(1.0, (i + 1.2) / steps)
            draw.line([(x1 + (x2-x1)*t0, y1 + (y2-y1)*t0), (x1 + (x2-x1)*t1, y1 + (y2-y1)*t1)], fill=color, width=width)
    ang = math.atan2(y2 - y1, x2 - x1)
    ah = 12
    draw.polygon([(x2, y2), (x2 - ah*math.cos(ang-0.42), y2 - ah*math.sin(ang-0.42)),
                  (x2 - ah*math.cos(ang+0.42), y2 - ah*math.sin(ang+0.42))], fill=color)
    if label:
        lx, ly = lpos if lpos else ((x1+x2)/2, (y1+y2)/2)
        bb = draw.textbbox((0, 0), label, font=f_edge)
        tw, th = bb[2]-bb[0], bb[3]-bb[1]
        draw.rounded_rectangle([lx-tw/2-5, ly-th/2-4, lx+tw/2+5, ly+th/2+4], radius=5, fill=(255,255,255), outline=color, width=1)
        draw.text((lx-tw/2, ly-th/2-1), label, font=f_edge, fill=color)

# Stage 1 two groups
draw_box(296, 230, 460, 82, "Additive / Averaging Group (5 ops)", "sub, avg, add, minus, half  •  all total", (226, 239, 255), (36, 94, 174), (20, 48, 92))
draw_box(296, 405, 460, 82, "Multiplicative / Reciprocal Group (4 ops)", "mul (strict core), div (y≠0), inv (x≠0), sqr", (255, 242, 228), (190, 86, 24), (112, 42, 10))

# exp / ln hub
draw_box(815, 230, 340, 82, "exp  (RDTDDD)", "all R  •  e = exp(1)", (226, 247, 233), (32, 128, 72), (18, 72, 42))
draw_box(815, 405, 340, 82, "ln  (RDTDDT)", "x > 0  •  inverse of exp", (226, 247, 233), (32, 128, 72), (18, 72, 42))

# Arrows bridging Stage 1 via exp/ln
PROVED_COL = (26, 102, 168)
COMPLEX_COL = (188, 78, 22)

draw_arrow((526, 230), (645, 230), PROVED_COL, 3, False, "ln(exp x · exp y) = x+y", (586, 308))
draw_arrow((645, 405), (526, 405), PROVED_COL, 3, False, "exp(ln x + ln y) = x·y (x,y>0)", (586, 344))
draw_arrow((815, 272), (815, 363), PROVED_COL, 2, False, "inverse pair", (815, 318))
draw_arrow((815, 363), (815, 272), PROVED_COL, 2, False)

# Real closure nodes (right panel, 3 clean sub-groups)
draw_box(1359, 240, 510, 128, "Powers, Roots & Logistic (5 ops)",
         "sqrt = exp(half(ln x))  [x>0]  •  pow = exp(y·ln x)  [x>0]\nlogx = ln(y)/ln(x)  •  hypot = sqrt(x²+y²)  •  sigma = 1/(1+exp(-x))",
         (255, 255, 255), (84, 110, 144))

draw_box(1359, 445, 510, 110, "Hyperbolic Functions (3 ops)",
         "sinh = (exp x - exp(-x))/2  •  cosh = (exp x + exp(-x))/2\ntanh = sinh / cosh   (all R)",
         (255, 255, 255), (84, 110, 144))

draw_box(1359, 645, 510, 128, "Inverse Hyperbolic Functions (3 ops)",
         "arsinh = ln(x + sqrt(x²+1))  [all R]\narcosh = ln(x + sqrt(x-1)·sqrt(x+1))  [x≥1]\nartanh = half(ln((1+x)/(1-x)))  [-1<x<1]",
         (255, 255, 255), (84, 110, 144))

draw_arrow((985, 230), (1103, 240), PROVED_COL, 3, False)
draw_arrow((985, 405), (1103, 445), PROVED_COL, 3, False)
draw_arrow((985, 425), (1103, 645), PROVED_COL, 3, False, "proved in Lean (22/28 ops)", (1048, 560))

# Circular trig panel (bottom-left)
draw_box(270, 645, 390, 96, "sin, cos  (RTDDDD, RTDDDT)", "all R  •  real primitives without complex i", (255, 255, 255), (190, 96, 36), (116, 48, 12))
draw_box(760, 645, 360, 96, "tan  (RTDDTD)", "cos(x) ≠ 0  •  tan = sin / cos (proved)", (255, 255, 255), (190, 96, 36), (116, 48, 12))
draw_box(535, 780, 920, 82, "arcsin, arccos, arctan  (RTDDTT, RTDTDD, RTDTDT)",
         "real inverse charts [-1,1] / R  •  complex lowering via IM(ln(... + i·...))  •  pi = 4·(arctan(1/2)+arctan(1/3))",
         (255, 255, 255), (190, 96, 36), (116, 48, 12))

draw_arrow((466, 645), (579, 645), PROVED_COL, 3, False, "sin / cos", (522, 620))
draw_arrow((815, 448), (400, 595), COMPLEX_COL, 3, True, "catalog complex lowering (+ i)", (610, 512))

# Footer legend
draw.rounded_rectangle([32, 868, 1648, 996], radius=12, fill=(255, 255, 255), outline=(188, 198, 212), width=2)
draw.line([(56, 898), (116, 898)], fill=PROVED_COL, width=4)
draw.text((128, 888), "Proved in Lean 4 over R (OperatorMap + Stage2: 56 theorems, 0 sorry)", font=f_leg_b, fill=(24, 62, 112))

draw.line([(960, 898), (982, 898)], fill=COMPLEX_COL, width=4)
draw.line([(992, 898), (1014, 898)], fill=COMPLEX_COL, width=4)
draw.text((1026, 888), "Catalog complex-chart lowering (requires i, IM; not proved over R)", font=f_leg_b, fill=COMPLEX_COL)

draw.text((56, 926), "Real proved closure from {avg, div, mul, sub, exp, ln} (+ const 1): 22 / 28 ops  •  Adding {sin, cos}: 25 / 28 ops  •  Complex catalog (+ i): 28 / 28 ops", font=f_leg, fill=(55, 65, 78))
draw.text((56, 956), "Stage 2 size ≤ 2 enumeration: 2,912 fillings across 43 templates  •  19 non-rational genuine hits (incl. logx(pow(x,x), x) = 1/x, proved in Lean)  •  36 numerical-grid edges labeled separately", font=f_leg, fill=(75, 86, 100))

out = str(Path(__file__).resolve().parent / "full_catalog_map.png")
img.save(out)
print("Saved", out)
