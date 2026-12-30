#!/usr/bin/env python3
import json, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.abspath(__file__))
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN_PATTERNS = [
    (r'\bsorry\b', 'sorry'),
    (r'\badmit\b', 'admit'),
    (r'\bnative_decide\b', 'native_decide'),
    (r'^\s*axiom\b', 'custom axiom'),
    (r'\bunsafe\b', 'unsafe'),
]

def run_compile(rel_path, force=False):
    cmd = [os.path.join(ROOT, 'compile.sh')] + (['--force'] if force else []) + [rel_path]
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        print(f'FAIL: compile {rel_path}\n{p.stdout}\n{p.stderr}')
        sys.exit(1)
    return p.stdout

def main():
    lean_files = [
        'SubspaceBridge2/Base.lean',
        'SubspaceBridge2/PowerSubspaceIter.lean',
        'SubspaceBridge2/Perturbation.lean',
        'SubspaceBridge2/GeometricPhase.lean',
        'SubspaceBridge2/ComplexShadows.lean',
        'SubspaceBridge2.lean',
    ]
    for rf in lean_files:
        txt = open(os.path.join(ROOT, rf)).read()
        # Strip line comments for forbidden-word check
        cleaned = re.sub(r'--.*', '', txt)
        for pat, name in FORBIDDEN_PATTERNS:
            if re.search(pat, cleaned, flags=re.MULTILINE):
                print(f'FAIL: found forbidden {name} in {rf}')
                sys.exit(1)
    print('[ok] Zero sorry / admit / native_decide / custom axiom / unsafe')

    # Build all modules in dependency order, including on a fresh checkout.
    full = subprocess.run([os.path.join(ROOT, 'compile.sh')], capture_output=True, text=True)
    if full.returncode != 0:
        print(f'FAIL: compile SubspaceBridge2\n{full.stdout}\n{full.stderr}')
        sys.exit(1)
    print('[ok] SubspaceBridge2.lean compiled cleanly')

    out = run_compile('AuditAxioms.lean', force=True)
    # Parse multiline #print axioms output
    audited = {}
    for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, flags=re.DOTALL):
        name = m.group(1).strip()
        axs = {a.strip() for a in m.group(2).split(',') if a.strip()}
        audited[name] = axs
    for m in re.finditer(r"'([^']+)'\s+does not depend on any axioms", out):
        audited[m.group(1).strip()] = set()

    if not audited:
        print('FAIL: no theorems parsed from AuditAxioms.lean output')
        sys.exit(1)

    bad = {k: v - ALLOWED_AXIOMS for k, v in audited.items() if not v.issubset(ALLOWED_AXIOMS)}
    if bad:
        print('FAIL: non-standard axioms found:', bad)
        sys.exit(1)
    print(f'[ok] All {len(audited)} audited theorems use only standard axioms {sorted(ALLOWED_AXIOMS)}')

    manifest = json.load(open(os.path.join(ROOT, 'bridge_links.json')))
    missing = []
    checked_links = 0
    for link in manifest['links']:
        if link['label'] in ('Proved bridge', 'Created bridge'):
            if not link['theorems']:
                print(f"FAIL: link {link['id']} has label {link['label']} but no theorems")
                sys.exit(1)
            for t in link['theorems']:
                checked_links += 1
                if t not in audited:
                    missing.append((link['id'], t))
    if missing:
        print('FAIL: manifest theorems not in audited set:', missing)
        sys.exit(1)
    print(f'[ok] All {checked_links} theorem references across bridge_links.json verified against compiled Lean theorems')
    print('PASS: subspace-bridge-2 verification complete.')

if __name__ == '__main__':
    main()
