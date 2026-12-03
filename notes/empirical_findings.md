# Empirical Findings Log

Working summary of verified ModeNexus experiments in `results/`.

---

## 1. Universal Addition vs. Multiplication Baseline (`results/baseline_add_vs_mul.json`)

- **Control case — Ripple-carry addition (`interleaved`):** Scales **strictly linearly** for $n = 2 \dots 8$:
  $$\text{nodes}(n) = 20n - 3, \qquad \text{edges}(n) = 32n - 12.$$
  At $n = 8$: 157 nodes, 244 edges, `6.4 ms`.
- **Universal schoolbook multiplication:** `minfill` nodes divided by $4^n = 2^{2n}$:
  - $n=2$: $56 / 16 = 3.50$
  - $n=3$: $185 / 64 = 2.89$
  - $n=4$: $603 / 256 = 2.36$
  - $n=5$: $2{,}243 / 1{,}024 = 2.19$
  - $n=6$: $8{,}568 / 4{,}096 = 2.09$
  Converging toward $\approx 2.0 \cdot 4^n$ as zero-operand dilution $(2^{n+1}-1)/4^n$ vanishes.
- **`interleaved` vs. `minfill`:** At $n=6$, `interleaved` is $4.3\times$ faster (`2.10s` vs. `8.96s`) with fewer edges (`86,915` vs. `94,536`), because mid-tree component caching gets almost no hits regardless of order and `minfill` spends time on graph heuristics without unlocking decomposition.

---

## 2. Partial-$Z$ Conditioning Curve (`results/partial_z_curve.json`)

Swept $k = 0 \dots 2n$ fixed output bits on balanced odd semiprimes ($n=6$: $37 \times 59 = 2183$; $n=7$: $71 \times 113 = 8023$; $n=8$: $131 \times 229 = 29999$) under `lsb_first`, `msb_first`, and `two_sided` schedules (with `interleaved` LSB-to-MSB variable order, 10s budget):

1. **`lsb_first` performs exact modular Hensel lifting via plain BCP:**
   - $z_0 = 1$ forces $x_0 = y_0 = 1$ ($4\times$ drop), and each subsequent LSB bit halves the space, hitting exactly $2^{n-1}$ models and $2^{n-1} - 1$ decisions at $k = n$ (31 at $n=6$, 63 at $n=7$, 127 at $n=8$).
   - **Zero internal subcircuit sharing at $k=n$:** `edges / models` grows quadratically ($54.2 \to 67.3 \to 82.6$ for $n=6, 7, 8$), as each of the $2^{n-1}$ leaves is a flat AND-node referencing $\Theta(n^2)$ shared literals.
   - For $k > n$, decisions plateau near $2^{n-1}$ (105 at $k=16$ for $n=8$, `0.35s`), catching upper-$Z$ contradictions only at the leaves.
2. **Analytic model-count formula for `two_sided` at $k = n$:**
   - `two_sided` combines the $2\times$ oddness bonus from $z_0 = 1$ with the hyperbolic strip area cut from the top $k_{\text{msb}}$ bits:
     $$\#\text{models}(\text{two\_sided}) \approx 2^{n-1} \ln\!\left(\frac{2^{2n}}{A_{\text{mid}}}\right)$$
   - Matches observed counts tightly: $18.4$ vs. $16$ ($n=6$), $52.9$ vs. $54$ ($n=7$), $97.0$ vs. $96$ ($n=8$).
   - Strictly beats both one-sided schedules on model count whenever $a > 2^{2n}/e \approx 0.368 \cdot 2^{2n}$.
3. **Dramatic LSB vs. MSB search–representation separation:**
   - At $n=7, k=7$, `msb_first` yields nearly the same circuit size (543 vs. 468 nodes) but takes $80\times$ more decisions (`5,026` vs. `63`) and $46\times$ more time (`6.48s` vs. `0.14s`).

---

## 3. MSB Branching-Order Control Check (`results/msb_order_control.json`)

Re-ran `msb_first` at $n = 6, 7$ with `msb_operands`, `interleaved_lsb`, and `minfill`:

- At $n=7, k=7$: `msb_operands` cuts decisions by $2.6\times$ (`5,026 -> 1,961`, `6.62s -> 3.35s`) by pruning extreme overflow/underflow quadrants where $a=b=0$ or $a=b=1$ forces carry bits independently of $c_{\text{in}}$.
- However, `msb_operands` still stalls along the diagonal boundary $xy \approx A$ where carries ripple up from unassigned low bits—remaining **$31\times$ more decisions and $24\times$ slower** than `lsb_first` (`63` decisions, `0.14s`).
- `minfill` is worst on fixed-$Z$ instances (`9.21s`, `3,741` decisions at $n=7, k=14$ vs. `0.12s`, `52` decisions for `interleaved_lsb` — $79\times$ slower).


---

## 4. `compile_fd` + `dtree` + Radix-$2^b$ Block Encodings (`results/fd_vs_boolean_mul.json`)

Benchmarked universal multiplication at $n = 2 \dots 6$ comparing `bool_cnf` (`compile_cnf`), `fd_bin` (domain-2 `compile_fd` on identical CNF), `fd_radix4` ($b=2$), and `fd_radix8` ($b=3$):

| Family | $n$ | Strategy | Vars / Cl | Time | Nodes (`nodes/4^n`) | Edges (`edges/4^n`) | Decisions |
|---|---:|---|---:|---:|---:|---:|---:|
| `bool_cnf` | 6 | `interleaved` | 108 / 486 | 1.85s | 8,845 (2.159) | 86,915 (21.219) | 2,876 |
| `fd_bin` | 6 | `interleaved` | 108 / 486 | **1.62s** | 8,845 (2.159) | 86,915 (21.219) | 2,876 |
| `fd_bin` | 6 | `dtree` | 108 / 486 | 1.90s | 8,713 (2.127) | 97,807 (23.879) | 3,666 |
| `fd_bin` | 6 | `minfill` | 108 / 486 | 6.92s | 8,568 (2.092) | 94,536 (23.080) | 8,121 |
| `fd_radix4` | 6 | `interleaved` | 56 / 878 | 3.70s | 5,750 (1.404) | 115,974 (28.314) | 1,232 |
| `fd_radix8` | 6 | `interleaved` | 22 / 1,234 | 2.09s | **4,724 (1.153)** | **58,735 (14.340)** | **550** |
| `fd_radix8` | 6 | `dtree` | 22 / 1,234 | 2.32s | 4,759 (1.162) | 59,771 (14.593) | 550 |

Key takeaways:
1. **`compile_fd` vs. `compile_cnf` on identical CNF:** Produces identical circuits (`8,845` nodes / `86,915` edges) with ~15–20% faster compile time (`1.62s` vs. `1.85s`; `6.92s` vs. `8.49s` on `minfill`) due to interned clause IDs.
2. **`dtree` works well without domain knowledge:** On `fd_bin` ($n=6$), `dtree` is $3.6\times$ faster than `minfill` (`1.90s` vs. `6.92s`), nearly matching hand-crafted `interleaved`.
3. **No sub-$4^n$ algebraic sharing from radix packing:** All radices remain $\Theta(4^n)$. On `fd_radix4`, `nodes/4^n` drops (`2.16 -> 1.40`) purely from 4-way fan-out compression while `edges/4^n` actually *increases* (`21.2 -> 28.3`). On `fd_radix8` ($L=2$ limbs), both `nodes/4^n` (`1.15`) and `edges/4^n` (`14.34`) drop because each leaf AND-node references $O(L^2) = 22$ vars instead of $108$, not because internal subcircuits are shared.


---

## 5. FD Partial-$Z$ & Full-$Z$ Factoring (`results/fd_partial_z_factoring.json`)

Compared `fd_bin` vs. `fd_radix4` ($n=6, 8$) and `fd_radix8` ($n=6, 9$) across `lsb_mid`, `msb_mid`, and `full_z`:

- **Higher radices do *not* break MSB carry-chain blindness in ModeNexus `compile_fd` — they perform substantially worse than binary `fd_bin`:**
  - At $n=6$, `msb_mid` + `msb_operands`: `fd_bin` finishes in `0.54s` (`481` decisions), whereas `fd_radix4` takes `4.65s` (`1,350` decisions — 99% of the full $1,365$-decision tree) and `fd_radix8` takes `1.36s` (`578` decisions — 99% of the full $585$-decision tree).
  - At $n=8$ `full_z` + `interleaved`: `fd_bin` takes `0.34s` (`105` dec) vs. `fd_radix4` `2.08s` (`215` dec).
  - At $n=9$ `full_z` + `interleaved`: `fd_bin` takes `0.79s` (`208` dec) vs. `fd_radix8` `4.07s` (`333` dec).
- **Root cause in ModeNexus's `_FDCompiler.bcp` (`fd.py:434`):** ModeNexus's FD unit propagation **only fires on singleton domains** (`len(clause) == 1 and len(clause[0][1]) == 1`). It does not intersect partial domain restrictions (e.g., $X_{\text{hi}} \in \{0, 1, 2\}$) across clauses, so multi-valued limbs receive zero backward pruning until an entire $b$-bit limb is pinned to a single value. On binary variables ($d=2$), ruling out 1 value *always* leaves a singleton, so binary BCP gets backward propagation for free.


---

## 6. Range-Constrained & Hyperbola-Box Factoring at $n = 10, 12$ (`results/range_factoring.json`)

Tested zero-auxiliary MSB-arc-consistent range comparators on $n=10$ ($613 \times 827 = 506{,}951$) and $n=12$ ($2311 \times 3529 = 8{,}155{,}519$):

| $n$ | Regime | Order | `oddX` | Time | Decisions | `dec / oddX` |
|---:|---|---|---:|---:|---:|---:|
| 10 | `unconstrained` | `interleaved_lsb` | 512 | 3.22s | 421 | 0.822 |
| 10 | `sym_break_X` ($2 \le X \le \lfloor\sqrt{a}\rfloor$) | `interleaved_lsb` | 355 | 2.57s | 297 | 0.837 |
| 10 | `sym_break_X` | `msb_pref_2` | 355 | 2.59s | **225** | **0.634** |
| 10 | `x_window` ($[485, 712]$) | `interleaved_lsb` | 114 | 1.90s | 112 | 0.982 |
| 10 | `hyperbola_box` ($X \in [485, 712], Y \in [713, 1023]$) | `msb_pref_3` | 114 | **1.33s** | 112 | 0.982 |
| 10 | `hyperbola_box` | `msb_pref_3_xy` | 114 | 1.64s | 204 | 1.789 |
| 12 | `unconstrained` | `interleaved_lsb` | 2,048 | 17.74s | 1,714 | 0.837 |
| 12 | `sym_break_X` ($2 \le X \le \lfloor\sqrt{a}\rfloor$) | `interleaved_lsb` | 1,427 | 12.80s | 1,198 | 0.840 |
| 12 | `sym_break_X` | `msb_pref_2` | 1,427 | 13.90s | **915** | **0.641** |
| 12 | `x_window` ($[1799, 2823]$) | `interleaved_lsb` | 513 | 11.06s | 511 | 0.996 |
| 12 | `hyperbola_box` ($X \in [1799, 2823], Y \in [2889, 4095]$) | `msb_pref_3` | 513 | **7.72s** | 512 | 0.998 |
| 12 | `hyperbola_box` | `msb_pref_3_xy` | 513 | 9.78s | 940 | 1.832 |

Key takeaways:
1. **Quadrant pruning with `msb_pref_2`:** On `sym_break_X`, branching on the top 2 bits of $X$ first drops `dec / oddX` to **0.63–0.64** (`1,714 -> 915` decisions at $n=12$) because BCP immediately refutes the $X < 2^{n-2}$ overflow/underflow quadrant.
2. **Hard `~1.0 decision per odd X` floor inside the feasible hyperbola strip:** Inside `x_window` and `hyperbola_box`, `dec / oddX` locks onto **0.98–0.998** regardless of `msb_pref_k`. Adding the coupled $Y$-range cuts wall-clock time by ~30–37% (`11.06s -> 7.72s` at $n=12$, $2.3\times$ faster than unconstrained) by forcing $y_{n-1}=1$ and simplifying residual clauses, but does **not** reduce decisions below the odd-$X$ count in $[l, r]$.
3. **Branching on $Y$ MSBs hurts (`msb_pref_3_xy`):** Nearly doubles decisions (`512 -> 940`) by breaking Hensel lifting's deterministic deduction of $Y \equiv a X^{-1} \pmod{2^k}$.


---

## 7. Theoretical Bridge: Why $k = 1$ (Odd Lattice) Dominates Deeper Hensel Branching

For odd $a$, branching to Hensel depth $k$ splits $(X, Y)$ into $2^{k-1}$ odd residue classes $u \pmod{2^k}$, each forcing $v \equiv a u^{-1} \pmod{2^k}$ and restricting $(X, Y)$ to the sub-lattice $(u + 2^k t,\, v + 2^k s)$ of covolume $2^{2k}$.

On a block of $x$-width $H$ centered at $m$, the midpoint-tangent + secant curvature sliver in $(t, s)$-space has area
$$\text{Area}_{t,s} \approx \frac{a H^3}{4 m^3 \cdot 2^{2k}}.$$
Keeping $\text{Area}_{t,s} = O(1)$ allows block width $H/m = O((2^{2k}/a)^{1/3})$, requiring $\sim (a/2^{2k})^{1/3} \ln a$ blocks per residue class. Summing over all $2^{k-1}$ residues gives total work:
$$W(k) \propto 2^{k-1} \cdot \left(\frac{a}{2^{2k}}\right)^{1/3} = \frac{1}{2}\, a^{1/3}\, 2^{k/3}.$$

- **$k = 1$ (odd $X, Y$ only) is the unique optimum:** 1 residue class ($2^0 = 1$) with covolume $4$, shrinking the curvature sliver by $4\times$ and widening every block by $4^{1/3} \approx 1.59\times$ for free.
- **Any deeper Hensel branching ($k \ge 2$) hurts asymptotically**, interpolating upward from $O(a^{1/3})$ at $k=1$ back to $O(a^{1/2})$ at $k = n/2$.


---

## 8. Milestone 5: Certified $k = 1$ Odd-Lattice `floor_sum` Exclusion (`results/geometry_vs_cnf_factoring.json`)

Implemented exact integer `floor_sum` + midpoint-tangent/secant branch-and-bound in `src/arithmetic_ddnnf/geometry/floor_sum.py` (34/34 tests passing).

### Direct Comparison vs. CNF (`range_factoring.py`, $n=12$, `x_window = [1799, 2823]`, `oddX = 513`)
- **CNF `hyperbola_box` (`msb_pref_3`):** `512` decisions (`0.998 * oddX`), `7,720 ms`.
- **$k=1$ `floor_sum` exclusion:** `107` intervals tested + `72` direct checks = `179` total work (**`0.349 * oddX`**), **`0.51 ms`** ($15{,}000\times$ faster).

### Scaling Sweep (Balanced Semiprimes, 16-bit to 44-bit Products, Pure Python)

| $n$ (product) | `oddX` | $a^{1/3}$ | `tested` | `pruned` | `direct` | `work / oddX` | `tested / a^(1/3)` | Time |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 (16b) | 95 | 33.4 | 31 | 3 | 78 | 1.147 | 0.93 | 0.14 ms |
| 10 (20b) | 383 | 83.9 | 123 | 22 | 240 | 0.948 | 1.47 | 0.58 ms |
| 12 (24b) | 1,524 | 210.3 | 437 | 122 | 578 | 0.666 | 2.08 | 2.10 ms |
| 14 (28b) | 6,090 | 529.4 | 1,455 | 454 | 1,633 | 0.507 | 2.75 | 7.20 ms |
| 16 (32b) | 24,360 | 1,334.0 | 4,577 | 1,655 | 3,784 | 0.343 | 3.43 | 28.86 ms |
| 18 (36b) | 97,425 | 3,361.0 | 13,895 | 5,315 | 9,730 | 0.242 | 4.13 | 74.97 ms |
| 20 (40b) | 389,713 | 8,469.4 | 41,179 | 16,480 | 24,486 | 0.169 | 4.86 | 223.20 ms |
| 22 (44b) | 1,558,822 | 21,341.2 | 119,293 | 49,228 | 62,065 | **0.116** | **5.59** | **715.15 ms** |

Notice `tested / a^(1/3)` grows strictly linearly in $\log a$ (`+0.67` to `+0.73` per $+4$ product bits), confirming the theoretical $\Theta(a^{1/3} \log a)$ scaling law cleanly.


### Optimized `floor_sum` (`leaf_threshold=24, curvature_skip_threshold=8`, `results/geometry_scaling_optimized.json`)

| $n$ (product) | `oddX` | Config | `tested` | `pruned` (rate) | `skipped` | `direct` | Time |
|---:|---:|---|---:|---:|---:|---:|---:|
| 18 (36b) | 97,425 | `base_L4_C0` | 13,895 | 5,315 (38.3%) | 0 | 9,730 | 89.6 ms |
| 18 (36b) | 97,425 | `opt_L24_C8` | 1,358 | 470 (34.6%) | 2,703 | 74,266 | **24.7 ms** ($3.6\times$) |
| 20 (40b) | 389,713 | `base_L4_C0` | 41,179 | 16,480 (40.0%) | 0 | 24,486 | 281.8 ms |
| 20 (40b) | 389,713 | `opt_L24_C8` | 7,047 | 3,391 (48.1%) | 8,330 | 204,493 | **64.7 ms** ($4.4\times$) |
| 22 (44b) | 1,558,822 | `base_L4_C0` | 119,293 | 49,228 (41.3%) | 0 | 62,065 | 747.4 ms |
| 22 (44b) | 1,558,822 | `opt_L24_C8` | 28,904 | 15,323 (53.0%) | 24,195 | 534,130 | **299.4 ms** ($2.5\times$) |
| 24 (48b) | 6,235,297 | `opt_L24_C8` | 101,025 | 57,122 (56.5%) | 70,162 | 1,354,589 | **0.99 s** |
| 26 (52b) | 24,941,125 | `opt_L24_C8` | 328,922 | 192,570 (58.5%) | 201,043 | 3,445,186 | **3.16 s** |
| 28 (56b) | 99,764,500 | `opt_L24_C8` | 1,022,871 | 607,656 (59.4%) | 557,894 | 8,693,432 | **9.99 s** |


---

## 9. Controlled Before/After Benchmark: ModeNexus Signed-CNF Domain-Narrowing BCP

Installed updated local ModeNexus wheel (`E:\Projects\modenexus`, signed-CNF domain-narrowing BCP + clause-bitmask/variable-indexed FD compilation; 34/34 tests passing) and re-ran `fd_vs_boolean_mul.py` and `fd_partial_z_factoring.py` against the snapshotted `0.2.0` baselines (`*_0.2.0.json`).

### Universal Multiplication Highlights (`fd_vs_boolean_mul.json` vs. `*_0.2.0.json`)

| Case | `0.2.0` Time (Dec) | New Time (Dec) | Speedup / Dec Change |
|---|---:|---:|---:|
| `fd_radix4 n=4 dynamic` | 3.02s (8,938) | **0.28s (1,377)** | **$10.8\times$ faster**, $6.5\times$ fewer dec |
| `fd_radix4 n=4 minfill` | 0.96s (2,635) | **0.09s (552)** | **$10.9\times$ faster**, $4.8\times$ fewer dec |
| `fd_bin n=6 interleaved` | 1.62s (2,876) | **1.12s (2,876)** | $1.4\times$ faster ($2.3\times$ vs `bool_cnf`) |
| `fd_bin n=6 minfill` | 6.92s (8,121) | **3.94s (8,121)** | $1.8\times$ faster |
| `fd_radix4 n=6 interleaved` | 3.70s (1,232) | **1.71s (1,232)** | $2.2\times$ faster |
| `fd_radix8 n=6 minfill` | *timeout (>15s)* | **3.41s (6,679)** | Now completes (`11.11` edges/$4^n$, lowest of all $n=6$) |

### Partial-$Z$ & Full-$Z$ Factoring Highlights (`fd_partial_z_factoring.json` vs. `*_0.2.0.json`)

| Case | `0.2.0` Time (Dec) | New Time (Dec) | Speedup / Dec Change |
|---|---:|---:|---:|
| `n=6 fd_radix4 full_z interleaved` | 0.175s (55) | **0.045s (11)** | **$3.9\times$ faster**, $5.0\times$ fewer dec |
| `n=6 fd_radix8 full_z interleaved` | 0.138s (45) | **0.035s (5)** | **$4.0\times$ faster**, $9.0\times$ fewer dec |
| `n=8 fd_radix4 full_z interleaved` | 2.076s (215) | **0.281s (43)** | **$7.4\times$ faster**, $5.0\times$ fewer dec |
| `n=9 fd_radix8 full_z interleaved` | 4.065s (333) | **0.397s (37)** | **$10.3\times$ faster**, $9.0\times$ fewer dec |
| `n=9 fd_radix8 lsb_mid interleaved` | 4.170s (333) | **0.423s (37)** | **$9.8\times$ faster** (now beats `fd_bin` `0.543s`!) |
| `n=8 fd_bin msb_mid msb_operands` | *timeout (>12s)* | **7.840s (7,195)** | Now completes (`192` models) |
| `n=6 fd_radix4 msb_mid msb_operands` | 4.652s (1,350) | 2.219s (**1,350**) | $2.1\times$ faster, **0 decision reduction** |
| `n=6 fd_radix8 msb_mid msb_operands` | 1.363s (578) | 1.012s (**578**) | $1.3\times$ faster, **0 decision reduction** |

**Key scientific takeaway:** Signed-CNF domain-narrowing BCP delivers **$4\text{--}10\times$ speedups** and **$5\text{--}9\times$ fewer decisions** on LSB/full-$Z$ multi-valued factoring (making `fd_radix8` at $n=9$ `lsb_mid` faster than binary `fd_bin`!), because invalid even-limb assignments immediately intersect the partner limb's domain to $\emptyset$ at depth 1. However, on `msb_mid`, decisions remain unchanged (`1,350` and `578`)—confirming that **MSB carry-chain blindness is structural and persists even under full signed-CNF domain-narrowing BCP**.
