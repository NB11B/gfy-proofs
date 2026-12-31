import sys, subprocess
from concurrent.futures import ThreadPoolExecutor
h, out, jobs = sys.argv[1], sys.argv[2], int(sys.argv[3])
specs = [s.split(":") for s in sys.argv[4:]]
def go(sp):
    n, k = sp
    p = subprocess.run(["timeout", "220", "python3", "worker.py", n, k, h, "400", "150", out], capture_output=True, text=True)
    return (p.stdout + p.stderr).strip() + ("" if p.returncode == 0 else f" FAIL rc={p.returncode} {n} {k} {h}")
with ThreadPoolExecutor(jobs) as ex:
    for line in ex.map(go, specs):
        print(line, flush=True)
print("DONE", h, out, flush=True)
