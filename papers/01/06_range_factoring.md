# Section 6: Instance-Specific Factoring with Zero-Auxiliary Range Comparators

*(Draft sketch for Paper 01. Data source: `results/range_factoring.json`; Lean 4 proof: `lean/ArithmeticDdnnf/Comparators.lean`.)*

---

## 6.1 Zero-Auxiliary, MSB-Arc-Consistent Range Comparators

- **Goal:** Restrict a factoring query $XY = a$ to a symmetry-breaking range ($2 \le X \le \lfloor\sqrt{a}\rfloor$), an $X$-window ($X \in [l, r]$), or a coupled hyperbola box ($X \in [l, r] \land Y \in [\lceil a/r \rceil, \lfloor a/l \rfloor]$) without adding auxiliary variables that break parsimony or inflate circuit size.
- **Prefix-implication encoding:** For an $n$-bit unsigned integer $X = (x_{n-1}, \dots, x_0)$ and constant $C = (c_{n-1}, \dots, c_0)$:
  - *$X \le C$:* For each bit position $i < n$ with $c_i = 0$, emit the single clause
    $$\neg x_i \;\lor\; \bigvee_{j > i,\; c_j = 1} \neg x_j,$$
    i.e., if every higher bit $j > i$ with $c_j = 1$ has $x_j = 1$, then $x_i$ must be $0$.
  - *$X \ge C$:* Symmetrically, for each $i < n$ with $c_i = 1$, emit
    $$x_i \;\lor\; \bigvee_{j > i,\; c_j = 0} x_j.$$
- **Properties (mechanized in Lean 4, `Comparators.lean`):**
  1. **Zero auxiliaries & 100% parsimonious:** Adds at most $n$ clauses per bound and zero new variables.
  2. **Exact equivalence:** `le_clauses_iff` and `ge_clauses_iff` prove exact semantic equivalence to $X \le C$ and $X \ge C$ for all $n$-bit unsigned integers.
  3. **MSB-arc consistency:** As soon as all higher $1$-bits of $C$ (for $\le C$) or $0$-bits of $C$ (for $\ge C$) are forced to match $C$, unit propagation immediately forces all constrained lower bits—no carry-chain delay.

## 6.2 Empirical Results at $n = 10$ and $n = 12$

- **Instances:** Balanced odd semiprimes $n = 10$ ($613 \times 827 = 506{,}951$) and $n = 12$ ($2{,}311 \times 3{,}529 = 8{,}155{,}519$).
- **Table 3 Preview (`results/range_factoring.json`):**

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

## 6.3 Diagnosis: Quadrant Pruning vs. the Exact $K - 1$ Interior Floor

1. **Macro-scale quadrant pruning works (`sym_break_X` + `msb_pref_2`):** Branching on the top 2 bits of $X$ first drops `dec / oddX` from `0.84` to **`0.63–0.64`** (`1,714 -> 915` decisions at $n = 12$) because BCP immediately refutes the $X < 2^{n-2}$ underflow quadrant where $XY$ cannot reach $a$ for any $n$-bit $Y$.
2. **Exact $K - 1$ binary-tree floor inside the feasible hyperbola strip:** Once $X$ is localized to a feasible window (`x_window` or coupled `hyperbola_box`), `dec / oddX` locks onto **`0.982–0.998`** (`512` decisions for `513` odd candidates at $n = 12$)—literally a complete binary search tree with **zero interior pruning**. Adding the coupled $Y$-range cuts wall-clock time $2.3\times$ vs. unconstrained (`17.74s -> 7.72s`) by pinning $y_{n-1} = 1$ and simplifying residual clauses, but cannot reduce the decision count below $K - 1$.
3. **Why branching on $Y$ MSBs hurts (`msb_pref_3_xy`):** Nearly doubles decisions (`512 -> 940`) because fixing high bits of $Y$ fights Hensel lifting's deterministic bottom-up deduction $Y \equiv a X^{-1} \pmod{2^k}$.
4. **Transition to Section 7:** Breaking the $\Theta(a^{1/2})$ / $K - 1$ floor inside the hyperbola strip requires global reasoning about the *curvature* of $y = a/x$ across blocks of odd candidates—something local bit-level propagation cannot express, but exact integer lattice-point counting (`floor_sum`) computes in $O(\log a)$ time per block.
