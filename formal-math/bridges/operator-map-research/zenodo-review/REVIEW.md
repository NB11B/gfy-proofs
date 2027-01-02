# Critical Review: Zenodo Record 25858620 (Henry, Kias, v2, Jan 1 2027)

**Paper:** *Exact Asymptotic Tensor Rank, Border Rank, and Formal Arithmetic Circuit Lower Bounds for Hypergraph and Block-Design Contractions* — Kias Henry (Independent researcher), v2, January 1, 2027 (CC-BY 4.0).  
**Files reviewed:**
- PDF: `/workspace/research/refs-public/zenodo-25858620/hypergraph_tensor_rank.pdf`
- Extracted text: `/workspace/research/refs-public/zenodo-25858620/hypergraph_tensor_rank.txt`
- Verification archive unpacked to: `/workspace/research/zenodo-review/verification/`
- Independent exact-arithmetic check: `/workspace/research/zenodo-review/independent_verify.py`

**Claim-label legend:** `[verified-by-me]`, `[paper-claims]`, `[literature]`, `[conditional]`, `[suspicious]`, `[interpretation]`. All numerical values are exact integers, rational fractions, or symbolic expressions (no decimals).

---

## 1. Executive Summary & Bottom Line

1. **Internal math and code are clean, honest about dependencies, and pass exact checks** `[verified-by-me]`: Within its stated axioms, the paper's algebra, combinatorial designs, $\F_2$ polynomial degenerations, quarter-integer routing, and Tables 1, 2, and 4 all check out with zero arithmetic errors and zero floating-point operations.
2. **Every "exact" asymptotic exponent and every super-input-size circuit lower bound is conditional on unrefereed late-2026 preprints** `[conditional]` `[suspicious]`:
   - All super-Max-Cut lower bounds (odd $2$-$(v,3,\lambda)$ designs, odd $K_{2k+1}^{(r)}$, the $9/8$ bracket, and all super-input-size circuit bounds $\tau_{\F} > D$) depend explicitly on **External Input 1**: OpenAI's unrefereed Nov 24, 2026 preprint claiming $\omega_{\F} = 9/4$ and $\widetilde{R}_{\F}(T_{n^x,n^y,n^z}) = n^{U(x,y,z)}$ via Contact Tripods.
   - Crucially, even the paper's **"even-order exact law"** (including the headline $\Gamma_{\F}(K_{100}^{(3)}) = 122{,}500$) is **NOT** proved from classical peer-reviewed math `[verified-by-me]` `[conditional]`: its lower bound ($\ge 122{,}500$) is elementary flattening, but its upper bound ($\le 122{,}500$) relies on **External Input 2** ($\Gamma_{\F}(K_v) \le v^2/4$ from Zhou `arXiv:2610.34273` and Khoruzhii `Lemmata 2610.00005`, both unrefereed Oct 2026 preprints). Moreover, Zhou `2610.34273` itself extends OpenAI's polynomial-multiplication method and gives $\Gamma_{\F}(K_3) = \omega_{\F} \le 9/4$ `[verified-by-me]` `[suspicious]`—which already beats the peer-reviewed record $\omega < 2371339/1000000$ (Alman, Duan, Wu, Xu, Xu, Zhou 2024 `[literature]`).
3. **What stands unconditionally (classical peer-reviewed math only)** `[verified-by-me]`:
   - An elementary all-field (including $\F_2$) degeneration proof of Strassen's $\Delta_3(3m^2) \trianglelefteq_{\F} T_{2m}$, giving $\delta_F(\{i,j,k\}) \le \frac{1}{2}(d_F(i,j)+d_F(j,k)+d_F(k,i))$ and $\MaxCut(H,w) \le \Gamma_{\F}(H,w) \le \frac{1}{2}\Gamma_{\F}(\partial H, \partial w)$ (Theorem 1(1)–(2)).
   - The universal Max-Cut formula $\MaxCut(\mathcal{D}) = \frac{\lambda}{2}\lfloor v^2/4 \rfloor$ for $2$-$(v,3,\lambda)$ designs (Theorem 2(1)).
   - Unconditional $100\%$-saturated reductions from $M \times M$ (or $n$-batched) matrix multiplication to formal contraction circuits for every $\STS(v)$ ($v \ge 7$) and $K_m^{(3)}$ ($m \ge 4$) over every field $\F$, giving $\tau_{\F}(\mathcal{D}) \ge \frac{\omega_{\F}}{2}D$ and $\tau_{\F}(K_m^{(3)}) \ge 1 + \frac{\omega_{\F}}{2}\frac{m(m-3)}{2}$ (Theorem 5). However, if $\omega_{\F} = 2$, both bounds collapse to the trivial input-size bound $\tau_{\F} \ge D$ `[verified-by-me]`.

---

## 2. Verification of Cited Preprints & "Contact Tripod" Literature

All five external late-2026 citations actually exist online `[verified-by-me]`, with one server correction (`2610.00005` is **Lemmata**, not arXiv):

| Citation in Paper | Identifier / URL | Status | Verified Title, Author(s), Date |
|---|---|---|---|
| `OpenAI2026` | `github.com/openai/math` (`preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026`) | **Exists (unrefereed)** `[verified-by-me]` | *The matrix multiplication exponent is nine fourths* (+ companion *Euclidean geometry in the asymptotic spectrum of tensors*), OpenAI, Nov 24, 2026. Claims $\omega_{\F} = 9/4$ (both upper and lower bounds) and Lean formalization. |
| `Zhou2026a` | `arXiv:2610.34273` | **Exists (unrefereed)** `[verified-by-me]` | *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*, Huanyi Zhou, Oct 25, 2026. Proves $\lfloor n^2/4\rfloor \le \Gamma_{\F}(K_n) \le n^2/4$; abstract explicitly states it extends OpenAI's polynomial multiplication method and yields value $9/4$ on the unweighted triangle $K_3$. |
| `Zhou2026b` | `arXiv:2611.38525` | **Exists (unrefereed)** `[verified-by-me]` | *Asymptotic Spectral Geometry and the Complexity of Tensors*, Huanyi Zhou, Nov 28, 2026. |
| `Khoruzhii2026` | **Lemmata** `2610.00005` (NOT arXiv!) | **Exists on Lemmata (cited by Zhou `2610.34273v2`)** `[verified-by-me]` | *A Square-Root Bound for Asymptotic Tensor Rank*, K. Khoruzhii, Oct 2026. Note: `arXiv:2610.00005` is an unrelated Solana/DeFi dataset paper by A. U. Kamat; Henry's bibliography correctly cites **Lemmata 2610.00005**, not arXiv. |
| `Anand2026` | `arXiv:2611.36285` | **Exists (unrefereed)** `[verified-by-me]` | *The Asymptotic Rank of the Five-Cycle Tensor*, Emile Anand, Nov 26, 2026. |
| `Wang2026` | `arXiv:2611.37796` | **Exists (unrefereed)** `[verified-by-me]` | *Three-Block Bounds for the Asymptotic Rank of Weighted Graph Tensors*, Zhengyang Wang, Yichuan Cao, Hongbo Li, Xiao-Shan Gao, Nov 27, 2026. |

**Red flag on "Contact Tripod" & $\omega_{\F} = 9/4$** `[suspicious]`: "Contact Tripod" does not appear in classical peer-reviewed complexity theory; it originates solely in OpenAI's unrefereed Nov 24, 2026 preprint cluster. Both the upper bound ($\omega_{\F} \le 9/4$, already implied by Zhou `2610.34273` at $v=3$) and the lower bound ($\omega_{\F} \ge 9/4$, disproving the $\omega = 2$ conjecture) are unrefereed claims that far exceed the peer-reviewed record $\omega < 2371339/1000000$ (Alman, Duan, Wu, Xu, Xu, Zhou 2024 `[literature]`).

---

## 3. Exact Summary of Main Theorems (Unconditional vs. Conditional)

For an $r$-uniform hypergraph $H = (V,E)$ with weights $w: E \to \R_{\ge 0}$, define the hypergraph tensor $\HT_n(H,w) := \bigotimes_{e \in E} \Delta_e(\lfloor n^{w_e} \rfloor)$ and its **asymptotic rank exponent**
$$\Gamma_{\F}(H,w) := \lim_{n \to \infty} \frac{\log \widetilde{R}_{\F}(\HT_n(H,w))}{\log n} = \max_{F \in \Delta(S_V^{\F})} \sum_{e \in E} w_e \delta_F(e).$$

| Theorem | Statement | Dependency Status |
|---|---|---|
| **Thm 1(1)** | $\Delta_3(3m^2) \trianglelefteq_{\F} T_{2m}$ over every field $\F$ (incl. $\F_2$), giving $\delta_F(\{i,j,k\}) \le \frac{1}{2}(d_F(i,j)+d_F(j,k)+d_F(k,i))$. | **Unconditional** (classical Strassen `[literature]` + elementary $\Z[\varepsilon]$ degeneration) `[verified-by-me]`. |
| **Thm 1(2)** | $\MaxCut(H,w) \le \Lhyp(H,w) \le \Gamma_{\F}(H,w) \le \frac{1}{2}\Gamma_{\F}(\partial H, \partial w)$. | $\MaxCut \le \Gamma_{\F} \le \frac{1}{2}\Gamma_{\F}(\partial H,\partial w)$ is **unconditional** `[verified-by-me]`; $\Lhyp \le \Gamma_{\F}$ is **conditional on `OpenAI2026`** `[conditional]`. |
| **Thm 1(3)** | Cubic Mass Inequality $\sum_{i<j<k}\alpha_i\alpha_j\alpha_k \delta_F(\{i,j,k\}) \le \frac{1}{8}(\sum_i \alpha_i)^3$, and uniform bound $\le \frac{v^2(v-2)}{8}$. | **Conditional on External Input 2** (Zhou `2610.34273`/`2611.38525` quadratic mass inequality) `[conditional]`. |
| **Thm 2(1)** | Every $2$-$(v,3,\lambda)$ design satisfies $\MaxCut(\mathcal{D}) = \frac{\lambda}{2}\lfloor v^2/4 \rfloor$. | **Unconditional** (elementary double-counting) `[verified-by-me]`. |
| **Thm 2(2)** | Even $v = 2k \ge 4$: $\Gamma_{\F}(\mathcal{D}) = \frac{\lambda k^2}{2} = \frac{\lambda v^2}{8}$, $\Gamma_{\F}(K_{2k}^{(3)}) = k^2(k-1)$, $\Gamma_{\F}(\RP^2_6) = 9$, and $\Gamma_{\F}(\GDD(3,\lambda;m^{2k})) = \frac{\lambda k^2 m^2}{2}$. | Lower bound ($\ge$) is **unconditional** (flattening); upper bound ($\le$) is **conditional on External Input 2** (Zhou `2610.34273` / Khoruzhii `Lemmata 2610.00005`) `[conditional]`. |
| **Thm 2(3)–(4)** | Odd $v = 2k+1$: zero-cut link bisection ($b=0$) forces $k \ge 4$ ($v \ge 9$), holds for all $\STS(4t+1)$ ($t \ge 2$) giving $\Gamma_{\F} = \frac{\lambda v^2}{8}$; for all odd $2$-$(2k+1,3,\lambda)$ ($k \ge 2$), $\MaxCut + \frac{\lambda(k-1)}{16(2k-1)} \le \MaxCut + \frac{(\lambda k-b)^2}{8(\lambda k^2-b)} \le \Gamma_{\F} \le \MaxCut + \frac{\lambda}{8}$. | Lower bounds **conditional on `OpenAI2026`**; upper bound $\le \MaxCut + \frac{\lambda}{8}$ **conditional on External Input 2** `[conditional]`. |
| **Thm 3** | Odd $K_{2k+1}^{(r)}$ ($r \ge 2$, $k \ge r-1$): $\Gamma_{\F}(K_{2k+1}^{(r)}) \ge \MaxCut + \binom{k}{r-1}^2 / \bigl(4(\binom{2k}{r} - 2\binom{k}{r})\bigr) > \MaxCut$. | **Conditional on `OpenAI2026`** `[conditional]`. |
| **Thm 4** | Sharp $9/8$ shadow bracket: $\Lhyp \le \Gamma_{\F} \le \frac{1}{2}L_3(\partial H,\partial w) \le \Lhyp + \frac{1}{8}R^* \le \frac{9}{8}\Lhyp$ whenever $\Gamma_{\F}(\partial H,\partial w) = L_3(\partial H,\partial w)$. | **Conditional on `OpenAI2026`** (plus Wang et al. `2611.37796` or Zhou `2610.34273` for the hypothesis) `[conditional]`. |
| **Thm 5** | Unconditional reductions $R_{\F}(T_{n^{D/2}}) \le 6 L_{\times}(C_{\mathcal{D},n})$ ($\STS(v)$, $v \ge 7$, $n=q^4$) and $R_{\F}(\bigoplus_{d=1}^n T_{n^{m(m-3)/4}}) \le 6 L_{\times}(C_{K_m^{(3)},n})$ ($m \ge 4$, $n=q^2$); conditional circuit lower bounds $\tau_{\F}(\mathcal{D}) \ge \frac{9}{8}D > D$ and $\tau_{\F}(K_m^{(3)}) \ge 1 + \frac{9m(m-3)}{16} > D$. | Reductions are **unconditional** (Baur–Strassen 1983, Strassen 1973 `[literature]`) `[verified-by-me]`; all $\tau_{\F} > D$ bounds are **conditional on `OpenAI2026`** `[conditional]`. |

---

## 4. Independent Exact-Arithmetic Verification

Implemented from scratch in `/workspace/research/zenodo-review/independent_verify.py` using Python `fractions.Fraction` and exact integer arithmetic (zero floats, zero code copied from the archive). All checks passed `[verified-by-me]`:

### 4.1 The $n = 100$ Headline Claim (`@AxionProofs`)
- **What "asymptotic tensor-rank exponent" means** `[verified-by-me]`: $\Gamma_{\F}(K_{100}^{(3)}) = 122{,}500$ is **not** a finite tensor rank; it is the **log-asymptotic-rank exponent** $\lim_{m \to \infty} \frac{\log \widetilde{R}_{\F}(\HT_m(K_{100}^{(3)}))}{\log m}$, meaning $\widetilde{R}_{\F}(\HT_m(K_{100}^{(3)})) = m^{122500 + o(1)}$ as the per-triple bond dimension $m \to \infty$.
- **Exact formula check** `[verified-by-me]`: For any even $n = 2k \ge 4$,
  $$|E(K_n^{(3)})| = \binom{n}{3} = \frac{n(n-1)(n-2)}{6}, \qquad k^2(k-1) = \frac{n^2(n-2)}{8}, \qquad \frac{k^2(k-1)}{\binom{n}{3}} = \frac{3n}{4(n-1)} \xrightarrow{n \to \infty} \frac{3}{4}.$$
  At $n = 100$ ($k = 50$): $\binom{100}{3} = 161{,}700$, $50^2 \cdot 49 = 122{,}500$, exact ratio $\frac{122500}{161700} = \frac{25}{33}$, exact reduction $\frac{8}{33}$ (approaching $\frac{1}{4}$ as $n \to \infty$, not literally $\frac{1}{4}$ at $n=100$). The earlier fit $n^2(n-2)/8$ matches Theorem 2(2) identically.
- **Dependency reality check** `[verified-by-me]` `[conditional]`: The lower bound $\Gamma_{\F}(K_{100}^{(3)}) \ge 122{,}500$ is unconditional (balanced $(50,50)$ flattening equals $\MaxCut(K_{100}^{(3)}) = 161{,}700 - 2\binom{50}{3} = 122{,}500$). The upper bound $\Gamma_{\F}(K_{100}^{(3)}) \le 122{,}500$ is **NOT** unconditional: it comes from Theorem 1(2) ($\le 49\,\Gamma_{\F}(K_{100})$) combined with Zhou `2610.34273` / Khoruzhii `Lemmata 2610.00005` ($\Gamma_{\F}(K_{100}) \le 100^2/4 = 2{,}500$).

### 4.2 Tables 1, 2, and 4 Exact Verification
All checked independently with `fractions.Fraction` `[verified-by-me]`:
- **Table 2 (odd $K_{2k+1}^{(r)}$):**
  - $K_5^{(3)}$: $|E|=10$, $\MaxCut=9$, wires $(4,1,1)$, rainbow $4$, $\Gamma_{\mathrm{LB}} = 9 + \frac{1}{16} = \frac{145}{16}$.
  - $K_7^{(3)}$: $|E|=35$, $\MaxCut=30$, wires $(18,3,3)$, rainbow $9$, $\Gamma_{\mathrm{LB}} = 30 + \frac{1}{8} = \frac{241}{8}$.
  - $K_7^{(4)}$: $|E|=35$, $\MaxCut=34$, wires $(15,1,1)$, rainbow $18$, $\Gamma_{\mathrm{LB}} = 34 + \frac{1}{60} = \frac{2041}{60}$.
  - $K_9^{(4)}$: $|E|=126$, $\MaxCut=120$, wires $(68,4,4)$, rainbow $48$, $\Gamma_{\mathrm{LB}} = 120 + \frac{1}{17} = \frac{2041}{17}$.
  - $K_9^{(5)}$: $|E|=126$, $\MaxCut=125$, wires $(56,1,1)$, rainbow $68$, $\Gamma_{\mathrm{LB}} = 125 + \frac{1}{224} = \frac{28001}{224}$.
- **Table 1 (designs, STS, hypercliques, circuit exponents):**
  - $\PG(2,2) = \STS(7)$: $\MaxCut = 6$, bracket $[\frac{97}{16}, \frac{49}{8}]$, $D=3$, $\tau_{\F} \ge \frac{27}{8} > 3$.
  - $\AG(2,3) = \STS(9)$: $\MaxCut = 10$, exact $\frac{81}{8}$, $D=4$, $\tau_{\F} \ge \frac{9}{2} > 4$.
  - Both $\STS(13)$: $\MaxCut = 21$, exact $\frac{169}{8}$, $D=6$, $\tau_{\F} \ge \frac{27}{4} > 6$.
  - $\PG(3,2) = \STS(15)$: $\MaxCut = 28$, bracket $[\frac{899}{32}, \frac{225}{8}]$, $D=7$, $\tau_{\F} \ge \frac{63}{8} > 7$.
  - $\AG(3,3) = \STS(27)$: $\MaxCut = 91$, bracket $[\frac{2551}{28}, \frac{729}{8}]$, $D=13$, $\tau_{\F} \ge \frac{117}{8} > 13$.
  - $K_4^{(3)}$: $\MaxCut = \Gamma_{\F} = 4$, $D=3$, $\tau_{\F} \ge \frac{13}{4} > 3$; $K_5^{(3)}$: $[\frac{145}{16}, \frac{75}{8}]$, $D=6$, $\tau_{\F} \ge \frac{53}{8} > 6$; $K_7^{(3)}$: $[\frac{241}{8}, \frac{245}{8}]$, $D=15$, $\tau_{\F} \ge \frac{67}{4} > 15$.
  - $\RP^2_6$ ($2$-$(6,3,2)$): $|E|=10$, $\MaxCut = \Gamma_{\F} = 9$, $D=5$.
- **Table 4 (SHA-256 prefixes):** All 4 `.fxcert.json` files match their Table 4 12-hex-char SHA-256 prefixes identically.
- **Degeneration & $\F_2$ contraction checks:** Verified $|S_m| = 3m^2$, injectivity of all three pairwise projections, and nonnegativity of shifted exponents for $m = 1, 2, 3$; verified $K_4^{(3)}$ contraction over $\F_2$ ($n=2$) matches $\sum_{d=0}^1 \tr(A^{(d)} B^{(d)} C^{(d)})$ on $5/5$ random active tensors.

---

## 5. Audit of Verification Archive Scripts & Lean File

Every script in `/workspace/research/zenodo-review/verification/` was read before executing anything `[verified-by-me]`:

| File | Audit Result | Executed? | Outcome / What It Checks |
|---|---|---|---|
| `code/verify_fxcert_sdp_standalone.py` (405 lines) | Pure Python stdlib (`fractions`, `hashlib`, `json`, `sys`); read-only file open; no network, no subprocess, no writes. | **Yes** (`ulimit -v 3000000`, timeout 60s) | **PASS (4/4 certs, exit 0):** Exact rational LDL^T PSD & polynomial-identity verification of all 4 FacetEx SOS certificates (`cert_01` 1 sq, `cert_02` 1 sq, `cert_03` 2 sq, `cert_04` 2 sq). |
| `code/hostile_audit.py` (363 lines) | Pure Python stdlib (`os`, `re`, `json`, `hashlib`, `itertools`, `math`, `random`, `fractions`); read-only opens of certs and `.tex`; no network, no subprocess, no writes. | **Yes** (`ulimit -v 3000000`, timeout 120s) | **PASS (7/7 audits, exit 0):** GF(2) bit-bijections for $K_m^{(3)}$ ($m=4..8$, up to 112 bits) and $\STS(13)$ (both) / $\PG(3,2)$ (140 bits); exhaustive 3-partitions of $K_5^{(3)}$ ($41/41$) & Fano ($365/365$); $b$-defect monotonicity; cert SHA-256 & target scores; $5{,}000$ exact rational stress trials; direct LaTeX parity checks on Tables 1, 2, 4. |
| `code/certify_hypergraph_tensor_rank.py` (918 lines) | Contains `import subprocess` and calls `subprocess.run([sys.executable, STANDALONE_REF, cp], ...)` at line 913; optionally adds `FACETEX_ROOT` to `sys.path` and imports external `facetex`. | **No** (excluded per no-subprocess rule) | Code inspection shows it builds designs ($\AG(2,3)$, both $\STS(13)$, $\PG(2,2)$, $\PG(3,2)$, $\AG(3,3)$, GDDs, $K_m^{(r)}$), runs full $\F_2$ vertex contractions (Fano $4^7$ terms, $K_5^{(3)}$, sparse $\AG(2,3)$), checks SOS polynomial targets, and shells out to `verify_fxcert_sdp_standalone.py`. |
| `lean/HypergraphTensorRank.lean` (746 lines) | Zero imports, zero `sorry`, zero custom `axiom`, zero `native_decide`, 34 `#print axioms` checks, 32 theorems on elementary `Int`/`Nat` identities/inequalities. | **Attempted under `ulimit -v 3000000`** | Lean 4.37.1 aborted with exit 134 (`failed to create thread: Resource temporarily unavailable`) because Lean's runtime reserves $> 3\,\mathrm{GB}$ virtual address space even with `-j 1`. Note (per paper's own Remark 2): the Lean file formalizes ONLY elementary `Int`/`Nat` algebraic/combinatorial inequalities—NOT Strassen's spectrum, degenerations, design incidence, or circuits. |

---

## 6. Mathematical Audit: Errors, Circularity, and Red Flags

1. **No internal circularity or undefined objects** `[verified-by-me]`: Every definition ($\HT_n$, $\Gamma_{\F}$, $\Lhyp$, $U$, $C_{H,n}$, $L_{\times}$, $\tau_{\F}$) is well-defined over arbitrary fields $\F$, including $\F_2$. The characteristic-2 handling (eliminating monochromatic triples via $e_{1,1,1}^*$, using Baur–Strassen formal product rule without dividing by $2$, and ensuring zero free summation indices in Theorem 5) is genuinely sound.
2. **No hidden trivialities in the proofs, EXCEPT the $\omega_{\F} = 2$ collapse of Theorem 5** `[verified-by-me]`: As Remark 1 transparently notes, any 3-active-tensor reduction is capped at $\frac{\omega_{\F}}{2} D$, which equals the trivial input-size bound $D$ if $\omega_{\F} = 2$.
3. **Major external red flag — BOTH "exact" pillars rest on unrefereed late-2026 $\omega = 9/4$ claims** `[suspicious]` `[conditional]`:
   - The paper's framing separates "independent of `[OpenAI2026]`" (External Input 2: Zhou/Khoruzhii $\Gamma_{\F}(K_v) \le v^2/4$) from "conditional on `[OpenAI2026]`" (External Input 1: Contact Tripod $\omega_{\F} = 9/4$).
   - **Subtlety uncovered in this review:** External Input 2 is **not** independent of the late-2026 $\omega = 9/4$ claim! At $v = 3$, $\Gamma_{\F}(K_3) = \omega_{\F}$, so $\Gamma_{\F}(K_v) \le v^2/4$ already asserts $\omega_{\F} \le 9/4$, and Zhou `2610.34273` explicitly states it extends OpenAI's polynomial-multiplication method. Until the OpenAI/Zhou/Khoruzhii preprints are peer-reviewed and accepted by the complexity-theory community, **none** of the paper's "exact" asymptotic exponents ($K_{2k}^{(3)}$, $\AG(2,3)$, $\STS(13)$, etc.) or super-input-size circuit bounds should be treated as established theorems.
4. **Hype gap in the X promotion (`@AxionProofs`)** `[suspicious]`: Calling $122{,}500$ a "25% reduction" on $n = 100$ slightly rounds $\frac{8}{33}$ (which is strictly less than $\frac{1}{4}$; the limit $\frac{1}{4}$ is only asymptotic as $n \to \infty$), omits that $122{,}500$ is an asymptotic log-rank exponent rather than a tensor rank, and omits that the upper bound depends on unrefereed Oct 2026 preprints.

---

## 7. Relation to Our Operator Map & Wall Lattice `[interpretation]`

Reading `CATALOG.md` (M1–M12) and `WALL_LATTICE.md` (W1–W3):
- **Where Strassen's asymptotic spectrum $\Delta(S_V^{\F})$ sits:** It is a **real semiring-homomorphism duality** (turning asymptotic tensor rank $\widetilde{R}_{\F}(T) = \max_{F \in \Delta(S_V^{\F})} F(T)$ into supremum evaluation over a compact Hausdorff spectrum of monotone homomorphisms). In our catalog, it does **not** belong inside the univariate differential/difference Ore hierarchy (M1–M9, M12); rather, it is a **parallel multilinear/semiring duality layer** structurally analogous to **M10** (transfer-operator / measure duality), where **quotient pullbacks** $\pi^*: \Delta(S_3^{\F}) \to \Delta(S_V^{\F})$ play the role of **M1** (orbit/quotient reduction) and **degeneration** ($\trianglelefteq_{\F}$) acts as a semicontinuous order-preserving closure.
- **What wall it introduces:** The boundary between **2-party flattenings** ($\MaxCut$, computable from bipartitions) and **3-party/multipartite spectral points** (Contact Tripods and higher-$k$ points needed to close Fano $\PG(2,2) \in [\frac{97}{16}, \frac{49}{8}]$ and $K_5^{(3)} \in [\frac{145}{16}, \frac{75}{8}]$) is an **arity / multipartite-duality wall**, orthogonal to W1 (D-finite), W2 (Ore vs. transfer), and W3 (computable vs. random).
- **Recommended map status:** Record Strassen's asymptotic spectrum as a candidate parallel duality layer (`[literature: Strassen 1988]`), keeping all $\omega = 9/4$ and $\Gamma_{\F}(K_v) \le v^2/4$ consequences strictly quarantined as `[conditional]` until peer review settles the late-2026 preprints.
