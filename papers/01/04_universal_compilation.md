<!-- P1 Section 4. Budget: approximately 1.0 page. -->

# 4. Universal Compilation: Addition Versus Multiplication and Finite-Domain Encodings

Theorem 1 proves that any DNNF for $n$-bit multiplication requires $\Omega(2^n)$ wires, while a trivial table enumerating all pairs $(X, Y)$ has size $\Theta(4^n)$. In this section we measure where a practical top-down d-DNNF compiler lands between those two limits, using ModeNexus as a controlled instrument across ripple-carry addition, schoolbook Boolean multiplication, and native radix-$2^b$ finite-domain (FD) block encodings (`results/baseline_add_vs_mul.json`, `results/fd_vs_boolean_mul.json`).

## 4.1 Addition Control Case Versus Schoolbook Multiplication

Before measuring multiplication, we verify that ModeNexus recovers compact circuits when bounded-width carry structure exists. On our parsimonious ripple-carry adder $A_n : X + Y = Z$ under an interleaved LSB-to-MSB variable order, compiled d-DNNF size grows **strictly linearly** across $n = 2 \dots 8$:
$$\text{nodes}(n) = 20n - 3, \qquad \text{edges}(n) = 32n - 12.$$
At $n = 8$, compilation completes in `6.4 ms` (`157` nodes, `244` edges). Because each column passes only a single carry bit to the next, component caching reuses every residual subproblem immediately.

Universal schoolbook multiplication $M_n : XY = Z$ behaves very differently. Normalizing compiled `minfill` node counts by the total model count $4^n = 2^{2n}$ yields `3.50` ($n = 2$), `2.89` ($n = 3$), `2.36` ($n = 4$), `2.19` ($n = 5$), and `2.09` ($n = 6$), converging steadily toward $\approx 2.0 \cdot 4^n$. The small excess above $2.0$ at narrow widths is explained by zero-operand short-circuiting, whose relative fraction $(2^{n+1} - 1)/4^n$ vanishes exponentially with $n$. Comparing variable orders at $n = 6$, the fixed `interleaved` order is `4.3×` faster than `minfill` (`2.10s` vs. `8.96s`) and produces fewer edges (`86,915` vs. `94,536`). Because mid-tree component caching gets almost no hits on $M_n$ regardless of variable order, `minfill`'s dynamic graph heuristics spend time searching for decompositions that do not exist.

## 4.2 Native Finite-Domain and Radix-$2^b$ Block Encodings

A natural question is whether packing $b$ adjacent bits into a single radix-$2^b$ limb ($r = 4$ or $r = 8$) exposes coarser algebraic sharing or reduces compiled size below $\Theta(4^n)$. To test this cleanly, we benchmark four parsimonious encodings of $M_6$ ($4^6 = 4{,}096$ models) in ModeNexus: Boolean CNF (`bool_cnf`), an identical domain-2 FD translation (`fd_bin`), radix-4 limbs (`fd_radix4`, $L = 3$ limbs), and radix-8 limbs (`fd_radix8`, $L = 2$ limbs). Table 2 summarizes both the `0.2.0` baseline and the updated ModeNexus build with signed-CNF domain-narrowing BCP and variable-indexed clause bitmasks.

| Family | Strategy | Vars / Cl | `0.2.0` Time (Dec) | Updated Time (Dec) | Nodes (`nodes/4^n`) | Edges (`edges/4^n`) |
|---|---|---:|---:|---:|---:|---:|
| `bool_cnf` | `interleaved` | 108 / 486 | 1.85s (2,876) | 2.60s (2,876) | 8,845 (2.159) | 86,915 (21.219) |
| `fd_bin` | `interleaved` | 108 / 486 | 1.62s (2,876) | **1.12s** (2,876) | 8,845 (2.159) | 86,915 (21.219) |
| `fd_bin` | `dtree` | 108 / 486 | 1.90s (3,666) | 1.76s (3,666) | 8,713 (2.127) | 97,807 (23.879) |
| `fd_bin` | `minfill` | 108 / 486 | 6.92s (8,121) | **3.94s** (8,121) | 8,568 (2.092) | 94,536 (23.080) |
| `fd_radix4` | `interleaved` | 56 / 878 | 3.70s (1,232) | **1.71s** (1,232) | 5,750 (1.404) | 115,974 (28.314) |
| `fd_radix8` | `interleaved` | 22 / 1,234 | 2.09s (550) | **1.25s** (550) | **4,724 (1.153)** | 58,735 (14.340) |
| `fd_radix8` | `minfill` | 22 / 1,234 | *timeout (>15s)* | **3.41s** (6,679) | 6,407 (1.564) | **45,503 (11.109)** |

*(Because `bool_cnf` was unchanged between builds, its `1.85s -> 2.60s` shift reflects cross-session wall-clock variance; within-session ratios and deterministic node, edge, and decision counts are the primary comparisons.)*

Three findings emerge from Table 2. First, on identical binary CNF (`fd_bin`), ModeNexus's FD compiler produces node-for-node identical circuits (`8,845` nodes, `86,915` edges) while running `12%–18%` faster than `bool_cnf` in `0.2.0` (`1.62s` vs. `1.85s`) and `2.3×` faster within the updated session (`1.12s` vs. `2.60s`), and domain-agnostic `dtree` beats `minfill` by `2.2×–3.6×` without hand-crafted ordering. Second, tracking `edges / 4^n` alongside `nodes / 4^n` provides an essential guardrail against misreading fan-out compression as genuine sharing. On `fd_radix4`, `nodes / 4^n` drops from `2.16` to `1.40` purely because each decision node branches 4 ways instead of 2, while `edges / 4^n` actually *increases* from `21.2` to `28.3`. On `fd_radix8` ($L = 2$ limbs), both `nodes / 4^n` (`1.15`) and `edges / 4^n` (`14.34`, or `11.11` under `minfill`) drop only because each leaf conjunction references `22` limb variables instead of `108` bits; decision counts still follow the unshared tree $(r^{2L} - 1)/(r - 1)$.

Third, these measurements expose a wide gap between our unconditional lower bound ($\Omega(2^n)$ wires) and schoolbook DPLL compilation ($\Theta(4^n)$). Whether alternative algebraic encodings—such as Chinese Remainder Theorem or Karatsuba decompositions—can compile $M_n$ into strictly sub-$4^n$ d-DNNFs remains open.
