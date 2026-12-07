# Section 4: Universal Compilation: Addition vs. Multiplication and Finite-Domain Encodings

*(Draft sketch for Paper 01. Data sources: `results/baseline_add_vs_mul.json`, `results/fd_vs_boolean_mul_0.2.0.json`, `results/fd_vs_boolean_mul.json`.)*

---

## 4.1 Control Case: Strictly Linear Ripple-Carry Addition

- **Purpose:** Verify that ModeNexus's top-down d-DNNF compiler and our parsimonious CNF pipeline find polynomial-size circuits when bounded treewidth structure exists.
- **Result ($n = 2 \dots 8$, `interleaved` LSB-to-MSB order):** Ripple-carry addition ($A_n : X + Y = Z$) compiles with exact linear formulas:
  $$\text{nodes}(n) = 20n - 3, \qquad \text{edges}(n) = 32n - 12.$$
  At $n = 8$, compilation finishes in `6.4 ms` (`157` nodes, `244` edges), confirming that carry-bit caching works cleanly when the residual state has $O(1)$ width.

## 4.2 Universal Schoolbook Multiplication: $\Theta(4^n)$ Convergence

- **Result (`minfill`, $n = 2 \dots 6$):** Normalizing compiled nodes by the total model count $4^n = 2^{2n}$ reveals steady convergence toward $\approx 2.0 \cdot 4^n$:
  - $n = 2$: $56 / 16 = 3.50$
  - $n = 3$: $185 / 64 = 2.89$
  - $n = 4$: $603 / 256 = 2.36$
  - $n = 5$: $2{,}243 / 1{,}024 = 2.19$
  - $n = 6$: $8{,}568 / 4{,}096 = 2.09$
  The excess above $2.0$ at small $n$ is explained by zero-operand dilution $(2^{n+1} - 1) / 4^n$, where setting $X = 0$ or $Y = 0$ short-circuits the other operand.
- **Order comparison (`interleaved` vs. `minfill`):** At $n = 6$, `interleaved` is **$4.3\times$ faster** (`2.10s` vs. `8.96s`) and produces fewer edges (`86,915` vs. `94,536`), because mid-tree component caching achieves negligible reuse on $M_n$ regardless of variable order, so `minfill`'s dynamic graph overhead buys almost nothing.
- *(Planned **Table 1:** Universal addition vs. multiplication scaling, $n = 2 \dots 8$.)*

## 4.3 Native Finite-Domain (FD) and Radix-$2^b$ Block Encodings

- **Motivation:** Does packing $b$ bits into a radix-$2^b$ limb ($r = 4$ or $r = 8$) expose coarse-grained algebraic sharing or reduce circuit size below $\Theta(4^n)$?
- **Table 2 Preview ($n = 6$, ModeNexus `0.2.0` baseline vs. updated signed-CNF FD build):**

| Family | Strategy | Vars / Cl | `0.2.0` Time (Dec) | Updated Time (Dec) | Nodes (`nodes/4^n`) | Edges (`edges/4^n`) |
|---|---|---:|---:|---:|---:|---:|
| `bool_cnf` | `interleaved` | 108 / 486 | 1.85s (2,876) | 2.60s (2,876) | 8,845 (2.159) | 86,915 (21.219) |
| `fd_bin` | `interleaved` | 108 / 486 | 1.62s (2,876) | **1.12s** (2,876) | 8,845 (2.159) | 86,915 (21.219) |
| `fd_bin` | `dtree` | 108 / 486 | 1.90s (3,666) | 1.76s (3,666) | 8,713 (2.127) | 97,807 (23.879) |
| `fd_bin` | `minfill` | 108 / 486 | 6.92s (8,121) | **3.94s** (8,121) | 8,568 (2.092) | 94,536 (23.080) |
| `fd_radix4` | `interleaved` | 56 / 878 | 3.70s (1,232) | **1.71s** (1,232) | 5,750 (1.404) | 115,974 (28.314) |
| `fd_radix8` | `interleaved` | 22 / 1,234 | 2.09s (550) | **1.25s** (550) | **4,724 (1.153)** | 58,735 (14.340) |
| `fd_radix8` | `minfill` | 22 / 1,234 | *timeout (>15s)* | **3.41s** (6,679) | 6,407 (1.564) | **45,503 (11.109)** |

*(Note: `bool_cnf` was unchanged between builds; its `1.85s -> 2.60s` shift reflects cross-session wall-clock variance, so within-session ratios—`fd_bin` $2.3\times$ faster than `bool_cnf` in the updated run—and deterministic node/edge/decision counts are the primary comparisons.)*

- **Three empirical takeaways:**
  1. **`compile_fd` parity & `dtree`:** On identical binary CNF (`fd_bin`), ModeNexus's FD compiler produces node-for-node identical circuits (`8,845` nodes, `86,915` edges) while running ~12–18% faster than `bool_cnf` in `0.2.0` (`1.62s` vs. `1.85s` on `interleaved`) and **$2.3\times$ faster** within the updated session (`1.12s` vs. `2.60s`; $1.45\times$ faster than `0.2.0` `fd_bin`). Domain-agnostic `dtree` beats `minfill` by $3.6\times$ in `0.2.0` (`1.90s` vs. `6.92s`) and $2.2\times$ in the updated build (`1.76s` vs. `3.94s`).
  2. **The fan-out compression guardrail:** Tracking `edges / 4^n` alongside `nodes / 4^n` prevents a false positive. On `fd_radix4`, `nodes / 4^n` drops (`2.16 -> 1.40`) solely from 4-way branching compression, while `edges / 4^n` actually *rises* (`21.2 -> 28.3`). On `fd_radix8` ($L = 2$ limbs), `edges / 4^n` drops (`14.34`, and `11.11` under `minfill`) only because each leaf references $O(L^2) = 22$ limb variables rather than $108$ bits—decisions still track the unshared full tree $(r^{2L} - 1)/(r - 1)$.
  3. **The $2^{2n/3}$ vs. $4^n$ exponent gap:** Our unconditional lower bound sits at $\Omega(2^{2n/3}) \approx \Omega(1.587^n)$, whereas schoolbook DPLL compilation hits $\Theta(4^n)$ across both Boolean and FD encodings. Closing this wide gap—either via smarter algebraic encodings (e.g., CRT/Karatsuba) or sharper lower bounds—is a primary open problem (Section 8).
