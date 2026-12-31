// Quick numerical probe of Direction 3 (rational mean compounds) and Direction 1 (Riccati)
function compoundMean(
  m1: (a: number, b: number) => number,
  m2: (a: number, b: number) => number,
  a0: number,
  b0: number,
  steps = 60
) {
  let a = a0, b = b0;
  for (let i = 0; i < steps; i++) {
    const na = m1(a, b);
    const nb = m2(a, b);
    a = na; b = nb;
  }
  return { a, b, diff: Math.abs(a - b) };
}

const A = (a: number, b: number) => (a + b) / 2;
const H = (a: number, b: number) => (2 * a * b) / (a + b);
const C = (a: number, b: number) => (a * a + b * b) / (a + b);
const Lm1 = (a: number, b: number) => (a * b * (a + b)) / (a * a + b * b);
const L3 = (a: number, b: number) => (a ** 3 + b ** 3) / (a * a + b * b);

for (const [name, f1, f2] of [
  ["(A, C)", A, C],
  ["(H, C)", H, C],
  ["(A, Lm1)", A, Lm1],
  ["(A, L3)", A, L3],
  ["(H, L3)", H, L3],
] as const) {
  const vals = [2, 3, 4].map(x => {
    const r = compoundMean(f1, f2, 1, x);
    return `x=${x}: ${r.a.toFixed(10)} (diff=${r.diff.toExponential(1)})`;
  });
  console.log(name, "|", vals.join(" | "));
}

// Check if (A, C) at (1, x) matches any simple function of x (e.g. (x-1)/ln(x), sqrt, etc.)
for (const x of [2, 3, 4]) {
  const ac = compoundMean(A, C, 1, x).a;
  console.log(`x=${x}: AC=${ac.toFixed(10)}, logMean=${((x-1)/Math.log(x)).toFixed(10)}, sqrt((1+x^2)/2)=${Math.sqrt((1+x*x)/2).toFixed(10)}, (1+x)/2=${((1+x)/2).toFixed(10)}`);
}


// ---- next cell ----

// Fast numerical probe (~2s) for m=2 rational systems targeting exp, ln, sin, cos, arctan
const targets: Record<string, { xs: number[]; fn: (x: number) => number }> = {
  exp:    { xs: [0.3, 0.7, 1.1, 1.5, -0.5], fn: Math.exp },
  ln:     { xs: [0.5, 1.3, 2.0, 3.0, 4.5],  fn: Math.log },
  sin:    { xs: [0.3, 0.7, 1.1, 1.5, -0.5], fn: Math.sin },
  cos:    { xs: [0.3, 0.7, 1.1, 1.5, -0.5], fn: Math.cos },
  arctan: { xs: [0.3, 0.7, 1.1, 2.0, -0.5], fn: Math.atan },
};

function testSystem(
  name: string,
  step: (a: number, b: number, x: number) => [number, number],
  s0: (x: number) => [number, number],
  steps = 200
) {
  for (const [tname, t] of Object.entries(targets)) {
    let maxErr = 0;
    let ok = true;
    for (const x of t.xs) {
      let [a, b] = s0(x);
      let prev = a;
      for (let i = 0; i < steps; i++) {
        prev = a;
        [a, b] = step(a, b, x);
        if (!Number.isFinite(a) || !Number.isFinite(b) || Math.abs(a) > 1e12) {
          ok = false; break;
        }
      }
      if (!ok) break;
      const err = Math.abs(a - t.fn(x));
      if (err > 1e-4 || Math.abs(a - prev) > 1e-4) { ok = false; break; }
      if (err > maxErr) maxErr = err;
    }
    if (ok) console.log(`HIT! ${tname} <- ${name} (maxErr=${maxErr.toExponential(2)})`);
  }
}

// 1. Counter-driven Riccati: a' = (a * (b^2 + c1*x*b + c2*x^2) + (c3*x + c4*x^2)) / (c5*x*a + (b^2 + c6*x*b + c7*x^2))
const coeffs = [-2, -1, 0, 1, 2];
let tested = 0;
// Test diagonal/upper/lower/general small Riccati forms with b' = b + 1
for (const c1 of [-1, 0, 1]) {
  for (const c2 of [-1, 0, 1]) {
    for (const c3 of [-1, 0, 1]) {
      for (const c5 of [-1, 0, 1]) {
        for (const c6 of [-1, 0, 1]) {
          for (const c7 of [-1, 0, 1]) {
            if (c1 === c6 && c2 === c7 && c3 === 0 && c5 === 0) continue;
            tested++;
            testSystem(
              `riccati(${c1},${c2},${c3},${c5},${c6},${c7})`,
              (a, b, x) => {
                const num = a * (b * b + c1 * x * b + c2 * x * x) + c3 * x;
                const den = c5 * x * a + (b * b + c6 * x * b + c7 * x * x);
                return [num / den, b + 1];
              },
              (x) => [1, 1],
              150
            );
            testSystem(
              `riccati_a0x(${c1},${c2},${c3},${c5},${c6},${c7})`,
              (a, b, x) => {
                const num = a * (b * b + c1 * x * b + c2 * x * x) + c3 * x;
                const den = c5 * x * a + (b * b + c6 * x * b + c7 * x * x);
                return [num / den, b + 1];
              },
              (x) => [x, 1],
              150
            );
          }
        }
      }
    }
  }
}

// 2. Halving / doubling / coth-duplication b' maps
const bMaps: [string, (b: number, x: number) => number, (x: number) => number][] = [
  ["b/2", (b) => b / 2, (x) => x],
  ["2b", (b) => 2 * b, () => 1],
  ["(b+1/b)/2", (b) => (b + 1 / b) / 2, (x) => x],
  ["2b/(1+b^2)", (b) => (2 * b) / (1 + b * b), (x) => x],
  ["2b^2-1", (b) => 2 * b * b - 1, (x) => x],
];
for (const [bname, bfn, b0] of bMaps) {
  for (const c1 of [-1, 0, 1]) {
    for (const c2 of [-1, 0, 1]) {
      for (const c3 of [-1, 0, 1]) {
        for (const a0Mode of [0, 1, 2]) {
          tested++;
          testSystem(
            `b=${bname},a0=${a0Mode},(${c1},${c2},${c3})`,
            (a, b, x) => [a * (1 + c1 * b) + c2 * b + c3 * b * b, bfn(b, x)],
            (x) => [a0Mode === 0 ? 0 : a0Mode === 1 ? 1 : x, b0(x)],
            120
          );
        }
      }
    }
  }
}

console.log(`Tested ${tested} candidate systems.`);
