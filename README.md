# Counting Partial Hadamard Matrices in the Quadratic Regime (`C_23c <= 2`)

Companion verification repository for:

> **Lluis Eriksson**, *Counting Partial Hadamard Matrices in the Quadratic Regime via Row-by-Row Real-Integrand Fourier Peeling*  
> AIRR Preprint: **`ARR-2026-79SY4NJKH18HF8DW`** (`https://airr.science/papers/ARR-2026-79SY4NJKH18HF8DW/`)

## Main Result

Let $N_{n, 4t}$ be the number of $n \times 4t$ partial Hadamard matrices ($H \in \{\pm 1\}^{n \times 4t}$, $H H^\top = 4t I_n$) and $A_{n, 4t} := 2^{4nt + (n-1)^2} (8\pi t)^{-n(n-1)/4}$. Improving de Launey–Levin ($t/n^{12} \to \infty$), Canfield ($t/n^4 \to \infty$), and Davis (March 2026, `arXiv:2603.30013`, $t \ge C_0 n^3$), we prove the explicit non-asymptotic enclosure for **every** $n \ge 2$ and **every** $t \ge 1024\, n^2 \log n$:

$$\exp\!\left(-\frac{n^2(n-1)^2}{160\,t^2}\right) \;\le\; \frac{N_{n, 4t}}{A_{n, 4t} \exp\!\left(-\dfrac{n(n-1)(2n-1)}{96\,t}\right)} \;\le\; \exp\!\left(+\frac{n^2(n-1)^2}{180\,t^2}\right).$$

**Consequences:**
1. **Constant `23c` (`teorth/optimizationproblems`):** Lowers the uniform asymptotic counting exponent from $C_{23c} \le 3$ down to **$1 \le C_{23c} \le 2$** (with $N_{n,4t} = (1+o(1))\,A_{n,4t}\exp(-\binom{n}{3}/(8t))$ for all $t/(n^2 \log n) \to \infty$).
2. **Exact cubic-scale limit:** $\lim_{n\to\infty, \, t/n^3 \to \Theta} N_{n,4t}/A_{n,4t} = \exp(-1/(48\Theta))$ for **every** $\Theta \in (0, \infty)$.
3. **Structural sharpness:** Exact dual-lattice peak dichotomy for repeated Hadamard matrices $H_m^{(W, K)}$ ($p_{m+1} = 0$ for odd $K$, $p_{m+1}/p_{m+1}^{\mathrm{gen}} \to 2(m/4)^{m/2}$ for even $K$), proving pointwise-in-$H_m$ upper and lower bounds both fail for all $m \ge 4$.

## Verification Layers

- **Standalone `Init`-only Lean 4.36.0 (`lean/PartialHadamardC23c/`):** Zero Mathlib, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, audited by `lean/AuditAxioms.lean` (standard axioms only). Includes the all-$m$, all-$t$ formal proof of the Universal All-Peak $+1$ Sign Lemma (`all_peak_sign_plus_one`) and odd-$K$ impossibility (`odd_sign_sum_ne_zero`).
- **AST-audited zero-float exact-$\mathbb{Q}$ Python (`scripts/verify_zero_float.py`, `tests/test_zero_float.py`):** Verified via `ast.walk` to contain zero floating-point literals, zero `float` calls, and zero `/` operators (`8/8` pytest passing).

## Reproducing Locally

```bash
# 1. Exact zero-float verification + AST audit
pytest -q

# 2. Standalone Lean 4.36.0 build + axiom audit
cd lean && lake build && lake env lean AuditAxioms.lean
```
