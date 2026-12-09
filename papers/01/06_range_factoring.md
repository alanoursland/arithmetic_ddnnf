<!-- P1 Section 6. Budget: approximately 0.90 pages. -->

# 6. Instance-Specific Factoring with Zero-Auxiliary Range Comparators

Now suppose *all* bits of the product $Z = a$ are fixed, so the task is to factor a specific integer $a$ (or count its divisors inside a range $[l, r]$) [cite:bejar2010encoding, cite:kaufmann2019verifying]. For a semiprime $a = pq$, the final circuit is tiny—it represents just $(p, q)$ and $(q, p)$—so all of the work goes into searching for factors and ruling out non-divisors. Can adding explicit bounds on the factors, such as $X \le \lfloor\sqrt{a}\rfloor$ or restricting $X$ to $[l, r]$ and $Y$ to $[\lceil a/r \rceil, \lfloor a/l \rfloor]$, help clause propagation rule out non-divisors in bulk? To give the compiler its best shot without adding extra carry variables, we encode $X \le C$ and $X \ge C$ directly on the bits of $X$. These bounds immediately eliminate regions that are obviously too small or too large—for example, when even the largest allowed $X$ and $Y$ multiply to less than $a$. **Inside any plausible search interval, however, clause propagation achieves almost no interior pruning**: across $K$ odd numbers, the compiler makes $K - 2$ to $K - 1$ branching decisions ($0.982\text{--}0.998\,K$), effectively testing odd candidates one by one like trial division. Doing better than one-by-one testing requires ruling out whole intervals of candidates geometrically, which motivates Section 7.

## 6.1 Zero-Auxiliary, MSB-Arc-Consistent Range Comparators

Let $X = (x_{n-1}, \dots, x_0)$ be an $n$-bit unsigned integer and $C = (c_{n-1}, \dots, c_0)$ a constant bound ($0 \le X, C < 2^n$). Rather than building a ripple-borrow comparator with auxiliary wires, we encode $X \le C$ using at most $n$ direct prefix-implication clauses: for each bit position $i < n$ where $c_i = 0$, emit the single clause
$$\neg x_i \;\lor\; \bigvee_{j > i,\; c_j = 1} \neg x_j.$$
Symmetrically, for $X \ge C$, each bit position $i < n$ where $c_i = 1$ emits the single clause $x_i \lor \bigvee_{j > i,\, c_j = 0} x_j$.

*Proposition (Exactness of zero-auxiliary prefix comparators).* For all $n$-bit unsigned integers $X, C \in \{0, \dots, 2^n - 1\}$, $X \le C$ holds if and only if every clause emitted above is satisfied (and symmetrically for $X \ge C$).

*Proof.* We verify both directions for $X \le C$ (the $X \ge C$ case follows by bit complementation):

1. **Soundness of $X \le C$ ($\implies$ all clauses hold).** Pick any bit position $i < n$ with $c_i = 0$:
   - *If $X = C$:* then $x_i = c_i = 0$, so literal $\neg x_i$ satisfies the clause at position $i$.
   - *If $X < C$:* let $k < n$ be the highest bit position where $X$ and $C$ differ, so $x_k = 0$, $c_k = 1$, and $x_j = c_j$ for all $j > k$. Since $c_i = 0$ and $c_k = 1$, we have $i \neq k$. If $i > k$, then $x_i = c_i = 0$ satisfies $\neg x_i$; if $i < k$, then $j = k > i$ has $c_k = 1$ and $x_k = 0$, so literal $\neg x_k$ satisfies the clause.
2. **Completeness (all clauses hold $\implies X \le C$).** Suppose for contradiction that $X > C$, and let $k < n$ be the highest bit position where $X$ and $C$ differ, so $c_k = 0$, $x_k = 1$, and $x_j = c_j$ for all $j > k$. Because $c_k = 0$, a clause was emitted at $i = k$; yet $\neg x_k$ is false (since $x_k = 1$) and every higher literal $\neg x_j$ with $j > k$ and $c_j = 1$ is also false (since $x_j = c_j = 1$), violating the clause at $i = k$. $\square$

This encoding adds zero auxiliary variables, preserves parsimony identically, and is MSB-arc-consistent: as soon as the higher $1$-bits of $C$ (for $\le C$) or $0$-bits of $C$ (for $\ge C$) are forced to match $C$, unit propagation immediately pins every constrained lower bit without waiting on a carry chain. Both equivalences are machine-checked for all bit widths $n$ in Lean 4 (Appendix A).

## 6.2 Empirical Results at $n = 10$ and $n = 12$

We benchmark two balanced odd semiprimes—$n = 10$ ($613 \times 827 = 506{,}951$) and $n = 12$ ($2{,}311 \times 3{,}529 = 8{,}155{,}519$)—across four range configurations (Table 5): unconstrained factoring, symmetry breaking (`sym_break_X`), an $X$-window (`x_window`), and a coupled `hyperbola_box`. We also compare interleaved LSB-first ordering (`interleaved_lsb`) against hybrid orders `msb_pref_k` that branch on the top $k$ bits of $X$ (or both $X$ and $Y$ in `msb_pref_3_xy`) before switching to LSB-first Hensel lifting.

**Table 5.** Instance-specific CNF factoring at $n = 10$ ($506{,}951$) and $n = 12$ ($8{,}155{,}519$) with zero-auxiliary range comparators.

| $n$ | Range Configuration | Order | `oddX` | Time | Decisions | `dec / oddX` |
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

## 6.3 Macro-Quadrant Pruning Versus the Near-$K$ Interior Barrier

Table 5 isolates exactly where plain CNF unit propagation succeeds and where it hits a hard wall. First, on `sym_break_X`, branching on the top two bits of $X$ first (`msb_pref_2`) cuts $\text{dec} / \text{odd}X$ from 0.84 down to 0.63–0.64 (1,714 down to 915 decisions at $n = 12$). In the quadrant $X < 2^{n-2}$, the product $XY$ cannot reach $a$ for any $n$-bit $Y$, and unit propagation refutes that quadrant immediately.

Second, once $X$ is narrowed to a feasible window (`x_window` or `hyperbola_box`), the decision ratio locks onto **0.982–0.998** ($112\text{--}113$ decisions for $K = 114$ odd candidates at $n = 10$; $511\text{--}512$ decisions for $K = 513$ at $n = 12$). A binary tree over $K$ distinct leaves has $K - 1$ internal decisions; the occasional $1$-decision saving ($K - 2$) occurs when a window spans more than $2^m$ integers so two boundary candidates share an odd residue modulo $2^m$ (for example, $[1799, 2823]$ has width $1025$ with $1799 \equiv 2823 \pmod{1024}$, allowing bottom-up `interleaved_lsb` Hensel lifting over the $2^9 = 512$ odd residues mod $1024$ to refute both endpoints in a single leaf in $2^9 - 1 = 511$ decisions, whereas `msb_pref_4` separates the buckets first and takes $113 = K - 1$ decisions at $n = 10$ and $512 = K - 1$ at $n = 12$). Aside from boundary residue wrap-around, plain CNF propagation achieves virtually no interior pruning inside a feasible hyperbola strip. Adding the coupled $Y$-range cuts wall-clock time by 30%–37% (11.06 s down to 7.72 s at $n = 12$, $2.3\times$ faster than unconstrained) because pinning $y_{n-1} = 1$ simplifies residual clauses, yet decisions remain at $K - 2$ to $K - 1$.

Third, branching on the top bits of *both* $X$ and $Y$ (`msb_pref_3_xy`) nearly doubles decisions (512 up to 940). Fixing high bits of $Y$ fights Hensel lifting's bottom-up deduction $Y \equiv a X^{-1} \pmod{2^k}$, creating conflicts that are only detected after descending the tree. Moving well below one decision per odd candidate ($\Theta(a^{1/2})$) inside a feasible window therefore requires reasoning across *blocks* of odd candidates along the curve $y = a/x$—the subject of Section 7.
