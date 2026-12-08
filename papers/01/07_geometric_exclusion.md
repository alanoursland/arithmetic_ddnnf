<!-- P1 Section 7. Budget: approximately 1.6 pages. -->

# 7. Breaking the CNF Floor: Certified Convex Geometry on the $k = 1$ Odd Lattice

Inside any feasible hyperbola window, local bit-level propagation visits every odd candidate $X \in [l, r]$ because it cannot see that the smooth curve $y = a/x$ passes between integer lattice points across an entire block. In this section we replace local propagation with an exact integer lattice-point filter, derive the Hensel-depth cost model showing why $k = 1$ (odd candidates only) is optimal within this family, and measure its scaling up to 56-bit semiprimes alongside a controlled audit of the curvature constant.

## 7.1 Hensel-Depth Cost Model and Wheel Optimality

Why not combine deeper Hensel lifting ($k \ge 2$) with geometric exclusion? We derive the curvature cost $W(k)$ across Hensel depths $k \ge 1$ step by step:

1. **Sub-lattice decomposition at depth $k$.** For an odd target $a$, branching on the bottom $k$ bits partitions $(X, Y)$ into $2^{k-1}$ odd residue classes $u \pmod{2^k}$, each fixing $v \equiv a u^{-1} \pmod{2^k}$ and restricting $(X, Y)$ to the affine sub-lattice $(u + 2^k t,\, v + 2^k s)$ of covolume $2^{2k}$.
2. **Curvature area per block.** Over an $x$-interval of width $H$ centered at $m$, the second derivative of $y = a/x$ is $2a/m^3$, so the continuous area between the secant above and the midpoint tangent below in $(x, y)$-space is $\approx \frac{a H^3}{4 m^3}$. Dividing by the sub-lattice covolume $2^{2k}$ gives the expected lattice-sliver area in $(t, s)$-coordinates:
   $$\mathrm{Area}_{t,s} \;\approx\; \frac{a H^3}{4 m^3 \cdot 2^{2k}}.$$
3. **Block count and total work across all $2^{k-1}$ branches.** Keeping $\mathrm{Area}_{t,s} = O(1)$ so that empty blocks prune cleanly requires relative block width $H / m = \Theta\bigl((2^{2k}/a)^{1/3}\bigr)$, and covering $[1, \sqrt{a}]$ dyadically takes $\Theta\bigl((a/2^{2k})^{1/3}\ln a\bigr)$ blocks per residue class. Summing independent curvature-limited searches across all $2^{k-1}$ residue classes yields
   $$
   \begin{aligned}
   W(k)
     &\propto 2^{k - 1} \cdot \left(\frac{a}{2^{2k}}\right)^{1/3} && \text{(branches } \times \text{ blocks per branch, omitting } \ln a\text{)} \\
     &= \frac{1}{2}\,a^{1/3}\,2^{k - 2k/3} && \text{(collect powers of } 2\text{)} \\
     &= \frac{1}{2}\,a^{1/3}\,2^{k/3} && \text{(strictly increasing in } k \ge 1\text{)}
   \end{aligned}
   $$

This cost model is uniquely minimized at **$k = 1$** (the odd lattice: a single residue class of covolume $4$, which shrinks the curvature sliver by $4\times$ and widens every block by $4^{1/3} \approx 1.59\times$ for free). Every deeper Hensel level ($k \ge 2$) increases predicted work, interpolating back toward $O(a^{1/2})$ at $k = n/2$. Extending the modulus from $2$ to a wheel $m$ replaces $2^{k-1}/2^{2k/3}$ by $\phi(m)/m^{2/3}$: $m = 2$ (0.630) captures nearly all wheel savings, $m = 6$ (0.606) adds only 3.8%, and primes $p \ge 5$ strictly increase work. *(Soundness holds unconditionally for every block; $W(k)$ is a curvature cost model rather than a worst-case bound over arbitrary adaptive schedules.)*

## 7.2 Exact $k = 1$ Odd-Lattice `floor_sum` Exclusion

For an odd integer $a \ge 3$, write odd candidate divisors as $d = 2t + 1$ ($t \ge 1$) and define two rational curves:
$$f(t) = -\frac{1}{2} + \frac{a}{4t + 2} = \frac{a - d}{2d}, \qquad g(t) = -\frac{1}{2} + \frac{a - 2}{4t + 2} = \frac{a - d - 2}{2d}.$$
On any interval $t \in [t_0, t_1]$ ($1 \le t_0 \le t_1$) with $d_0 = 2t_0 + 1$, $d_1 = 2t_1 + 1$, midpoint $t_m = \lfloor(t_0 + t_1)/2\rfloor$, $d_m = 2t_m + 1$, and $a_2 = a - 2 \ge 1$, define the factor-of-$2$-cancelled affine secant and midpoint-tangent functions:
$$U(t) = \frac{a(t_1 - t) + d_0\,\frac{a - d_1}{2}}{d_0 d_1}, \qquad L(t) = \frac{a_2(t_1 - t) + d_m\,\frac{a_2 - d_m}{2} - a_2(t_1 - t_m)}{d_m^2}.$$
Note that $a - d_1$ and $a_2 - d_m$ are differences of odd integers, so $\frac{a - d_1}{2}$ and $\frac{a_2 - d_m}{2}$ are exact integers.

*Theorem (Soundness of $k = 1$ odd-lattice `floor_sum` exclusion).* For every odd integer $a \ge 3$ and all integers $1 \le t_0 \le t_1$,
$$B(t_0, t_1) \;=\; \sum_{t=t_0}^{t_1} \lfloor U(t) \rfloor - \sum_{t=t_0}^{t_1} \lfloor L(t) \rfloor \;\ge\; \sum_{t=t_0}^{t_1} \mathbf{1}_{(2t+1) \mid a} \;\ge\; 0.$$
In particular, whenever $B(t_0, t_1) = 0$, no odd integer $d \in [2t_0 + 1,\, 2t_1 + 1]$ divides $a$.

*Proof.* We establish the pointwise chain $\lfloor L(t) \rfloor \le \lfloor g(t) \rfloor \le \lfloor f(t) \rfloor \le \lfloor U(t) \rfloor$ and the exact indicator identity $\lfloor f(t) \rfloor - \lfloor g(t) \rfloor = \mathbf{1}_{d \mid a}$ in four steps:

1. **Parity-rescued odd-divisor indicator ($\lfloor f(t) \rfloor - \lfloor g(t) \rfloor = \mathbf{1}_{d \mid a}$).** Divide $a - d$ by $2d$ with Euclidean quotient and remainder: $a - d = 2d \cdot q + r$ with $0 \le r < 2d$. Because $a$ and $d$ are both odd, $a - d$ is even, and since $2d \cdot q$ is even, the remainder $r$ must also be **even**:
   - *If $d \mid a$:* the quotient $a / d = 2s + 1$ is odd, so $a - d = d(2s) = 2d \cdot s$ gives $q = s$ and $r = 0$. Then
     $$
     \begin{aligned}
     \lfloor f(t) \rfloor - \lfloor g(t) \rfloor
       &= \left\lfloor \frac{2d \cdot s}{2d} \right\rfloor - \left\lfloor \frac{2d \cdot s - 2}{2d} \right\rfloor && \text{(substitute } a - d = 2d \cdot s\text{)} \\
       &= s - (s - 1) = 1 && \text{(since } 0 < 2 \le 2d\text{)}
     \end{aligned}
     $$
   - *If $d \nmid a$:* then $r \neq 0$ (otherwise $a = d(2q + 1)$ would be divisible by $d$); since $r$ is even and positive, $2 \le r < 2d$, so $0 \le r - 2 < 2d$ and
     $$
     \begin{aligned}
     \lfloor f(t) \rfloor - \lfloor g(t) \rfloor
       &= \left\lfloor \frac{2d \cdot q + r}{2d} \right\rfloor - \left\lfloor \frac{2d \cdot q + (r - 2)}{2d} \right\rfloor && \text{(with } 0 \le r - 2 < r < 2d\text{)} \\
       &= q - q = 0 && \text{(both remainders lie in } [0, 2d)\text{)}
     \end{aligned}
     $$
2. **Secant upper bound ($\lfloor f(t) \rfloor \le \lfloor U(t) \rfloor$ for $t \in [t_0, t_1]$).** Since $2d > 0$ and $d_0 d_1 > 0$, we cross-multiply $U(t) - f(t)$ using $2(t_1 - t) = d_1 - d$:
   $$
   \begin{aligned}
   \bigl[a(t_1 - t) + d_0\,\tfrac{a - d_1}{2}\bigr](2d) - (a - d)\,d_0 d_1
     &= \bigl[a(d_1 - d) + d_0(a - d_1)\bigr]d - (a - d)\,d_0 d_1 && \text{(distribute factor of } 2\text{)} \\
     &= a d d_1 - a d^2 + a d d_0 - d d_0 d_1 - a d_0 d_1 + d d_0 d_1 && \text{(expand products)} \\
     &= a d d_1 - a d^2 + a d d_0 - a d_0 d_1 && \text{(cancel } \pm d d_0 d_1\text{)} \\
     &= a(d - d_0)(d_1 - d) \;\ge\; 0 && \text{(since } a > 0 \text{ and } d_0 \le d \le d_1\text{)}
   \end{aligned}
   $$
   Dividing by $2d \cdot d_0 d_1 > 0$ gives $f(t) \le U(t)$, and monotonicity of $\lfloor \cdot \rfloor$ yields $\lfloor f(t) \rfloor \le \lfloor U(t) \rfloor$.
3. **Midpoint-tangent lower bound ($\lfloor L(t) \rfloor \le \lfloor g(t) \rfloor$ for all $t \ge 1$).** Using $(t_1 - t) - (t_1 - t_m) = t_m - t$, $2(t_m - t) = d_m - d$, and $a - d - 2 = a_2 - d$, we cross-multiply $g(t) - L(t)$ over the positive denominators $2d > 0$ and $d_m^2 > 0$:
   $$
   \begin{aligned}
   (a_2 - d)\,d_m^2 - \bigl[a_2(t_m - t) + d_m\,\tfrac{a_2 - d_m}{2}\bigr](2d)
     &= (a_2 - d)\,d_m^2 - \bigl[a_2(d_m - d) + d_m(a_2 - d_m)\bigr]d && \text{(distribute factor of } 2\text{)} \\
     &= a_2 d_m^2 - d d_m^2 - a_2 d d_m + a_2 d^2 - a_2 d d_m + d d_m^2 && \text{(expand products)} \\
     &= a_2 d^2 - 2a_2 d d_m + a_2 d_m^2 && \text{(cancel } \pm d d_m^2\text{)} \\
     &= (a - 2)(d - d_m)^2 \;\ge\; 0 && \text{(since } a \ge 3 \text{ and } (d - d_m)^2 \ge 0\text{)}
   \end{aligned}
   $$
   Dividing by $2d \cdot d_m^2 > 0$ gives $L(t) \le g(t)$, and hence $\lfloor L(t) \rfloor \le \lfloor g(t) \rfloor$.
4. **Summation over the block.** Combining Steps 1–3 gives $\mathbf{1}_{d \mid a} = \lfloor f(t) \rfloor - \lfloor g(t) \rfloor \le \lfloor U(t) \rfloor - \lfloor L(t) \rfloor$ for every $t \in [t_0, t_1]$. Summing from $t = t_0$ to $t_1$ yields $B(t_0, t_1) \ge \sum_{t=t_0}^{t_1} \mathbf{1}_{(2t+1) \mid a} \ge 0$, so $B(t_0, t_1) = 0$ forces every indicator term in the sum to equal $0$. $\square$

Each affine sum in $B(t_0, t_1)$ is evaluated in $O(\log a)$ exact integer operations using the Euclidean `floor_sum` recursion (substituting $i = t_1 - t \in \{0, \dots, t_1 - t_0\}$ so both slopes $a$ and $a - 2$ are positive; Figure 2a). Soundness and efficiency are strictly separated: a block is pruned *only* when $B(t_0, t_1) = 0$, and a divisor is claimed *only* at a leaf via exact trial division ($d \mid a$). Efficiency heuristics—such as a curvature skip guard ($a w^3 > C\,d_m^3$) that bisects steep blocks without calling `floor_sum`, or a leaf cutoff $L$ below which we test $d \mid a$ directly—can never cause a missed divisor or false positive. Both the exclusion theorem above and the equivalence of the $O(\log m)$ Euclidean `floor_sum` recursion are machine-checked end-to-end in core Lean 4 (Appendix A).

![Figure 2: (a) Convex secant-and-tangent sandwich on the k = 1 odd lattice, and (b) empirical exclusion scaling across 36–56-bit semiprimes.](figures/fig2_hyperbola_sandwich_and_scaling.svg)

**Figure 2.** **(a)** Schematic of the $k = 1$ odd-lattice sandwich over $t \in [t_0, t_1]$: the divisor-indicator strip $[g(t), f(t)]$ of vertical width $1/(2t + 1)$ lies strictly inside the linear chord $U(t)$ above and midpoint tangent $L(t)$ below; whenever no integer horizontal line $y = s$ enters $[L(t), U(t)]$, $B(t_0, t_1) = 0$ certifies the block divisor-free in $O(\log a)$ time. **(b)** Across 36–56-bit balanced semiprimes ($L = 24, C = 8$), the unexcluded candidate fraction decays as $O(a^{-1/6})$ down to $0.087$ ($91.3\%$ pruned at 56 bits) while normalized terminal blocks $D / a^{1/3}$ flatten near $1.070$.

## 7.3 Geometric Parallel and Relation to Prior Work

Our geometric filter offers a concrete conceptual parallel to Section 3 (though not a formal reduction, since Section 3 bounds universal representations of $M_n$ rather than fixed-$a$ factoring): `floor_sum` counts lattice points under a *line* in $O(\log a)$, and approximating the *convex* hyperbola $y = a/x$ by linear chords hits the classical $a^{1/3}$ wall.

Every mathematical ingredient here is classical: counting lattice points under a rational line via Euclidean reciprocity goes back to Gauss and Eisenstein's geometric proof of quadratic reciprocity [cite:eisenstein1844geometrischer, cite:graham1994concrete] (and was popularized in competitive programming under the name `floor_sum`), alongside $O(a^{1/3})$ hyperbola lattice-point approximation [cite:voronoi1903, cite:lehman1974factoring, cite:sladkey2012divisor, cite:tao2012primes, cite:helfgott2020sieve] and odd-candidate restriction [cite:costa2014faster]. Most closely, Hiary [cite:hiary2016deterministic] gave a deterministic $O(a^{1/3}\log^2 a)$ factoring algorithm and an explicit interval divisor-exclusion method over $[z, z + w]$ with nominal block width proportional to $x / a^{1/3}$. At $\Theta(a^{1/3}\log a)$ curvature-model intervals, our filter is asymptotically slower than deterministic $O(a^{1/4})$ Pollard–Strassen [cite:pollard1974theorems, cite:strassen1977einige, cite:costa2014faster] and $O(a^{1/5})$ Harvey [cite:harvey2021fifth], as well as LLL-based $a^{1/4}$-interval divisor finding [cite:coppersmith1997small]. We do not claim a factoring-complexity advance; our contribution is a self-contained, Lean-verified two-`floor_sum` zero-exclusion certificate, the $W(k)$ Hensel-depth cost model, and a controlled empirical audit against a CNF/SAT baseline.

## 7.4 CNF Comparison, Asymptotic Scaling, and Leaf-Cutoff Balance

**Direct comparison against CNF.** On the $n = 12$ window $X \in [1799, 2823]$ (513 odd candidates; Table 5), CNF `hyperbola_box` (`msb_pref_3`) takes 512 decisions ($0.998 \times \text{odd}X$) in 7,720 ms. On the exact same window, $k = 1$ `floor_sum` exclusion tests 107 intervals and performs 72 direct divisibility checks (179 total operations, $0.349 \times \text{odd}X$) in 0.51 ms—$2.86\times$ fewer search operations ($7.1\times$ fewer candidate checks) and a $15{,}000\times$ wall-clock speedup against the CNF baseline.

**Scaling from 16-bit to 56-bit balanced semiprimes.** Across 16–44 product bits under an unguarded baseline ($L = 4$, curvature skip disabled $C = 0$; Appendix B, Table B.5a), $\text{tested} / a^{1/3}$ grows linearly in $\log a$ by $+0.67$ to $+0.73$ per $+4$ product bits ($0.93 \to 1.47 \to 2.08 \to 2.75 \to 3.43 \to 4.13 \to 4.86 \to 5.59$), matching $\Theta(a^{1/3}\log a)$. Table 6 and Figure 2b report the guarded sweep ($L = 24, C = 8$) across 36–56 product bits: $\text{tested} / a^{1/3}$ grows linearly at $+0.43$ to $+0.57$ per $+4$ bits, direct checks grow by $2.523\times$ per $+4$ bits (matching $2^{4/3} = 2.520\times$), and the unexcluded fraction $\text{direct} / \text{odd}X$ drops by $1.58\times$ per $+4$ bits ($0.762 \to 0.525 \to 0.343 \to 0.217 \to 0.138 \to 0.087$), tracking the $2^{2/3} = 1.587\times$ ($1 - O(a^{-1/6})$) exclusion asymptote.

**Table 6.** Scaling of certified $k = 1$ odd-lattice `floor_sum` divisor exclusion across 36–56-bit balanced semiprimes ($L = 24, C = 8$; full search without early stopping).

| Product Bits | Odd Candidates | Tested ($T$) | Pruned ($P$) | Skipped ($S$) | Direct Checks | $\text{tested} / a^{1/3}$ | $\text{direct} / \text{odd}X$ | $D / a^{1/3}$ | Time |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 36 | 97,425 | 1,358 | 470 | 2,703 | 74,266 | 0.404 | 0.762 | 0.9289 | 24.7 ms |
| 40 | 389,713 | 7,047 | 3,391 | 8,330 | 204,493 | 0.832 | 0.525 | 1.0150 | 64.7 ms |
| 44 | 1,558,822 | 28,904 | 15,323 | 24,195 | 534,130 | 1.354 | 0.343 | 1.0521 | 0.30 s |
| 48 | 6,235,297 | 101,025 | 57,122 | 70,162 | 1,354,589 | 1.879 | 0.217 | 1.0589 | 0.99 s |
| 52 | 24,941,125 | 328,922 | 192,570 | 201,043 | 3,445,186 | 2.427 | 0.138 | 1.0688 | 3.16 s |
| 56 | 99,764,500 | 1,022,871 | 607,656 | 557,894 | 8,693,432 | 2.996 | 0.087 | 1.0703 | 6.49 s |

**Leaf-cutoff tuning law.** Cancelling the exact parity factor of $2$ in the secant and tangent fractions reduces the 56-bit semiprime ($174{,}483{,}047 \times 228{,}170{,}149$, $99.8\text{M}$ odd candidates) runtime from 9.99 s to 6.49 s at $L = 24, C = 8$ with identical search-tree counts. Because one $O(\log a)$ `floor_sum` pair costs roughly an order of magnitude more than a single trial division in pure Python, raising the leaf cutoff $L$ trades interior `floor_sum` evaluations for leaf sweeps until their marginal costs balance, reaching 5.50 s at $L = 64$, 4.78 s at $L = 128$, and 4.65 s at $L = 192$.

## 7.5 Terminal-Block Decomposition and Curvature-Constant Audit

For any completed search without early stopping, the number of terminal direct-check blocks satisfies the exact binary-tree identity
$$D = T + S - 2P + 1,$$
where $T = \text{tested}$, $S = \text{skipped}$, and $P = \text{pruned}$. On the 56-bit $L = 24, C = 8$ run (Table 6), $D = 365{,}454$ (mean 23.79 candidates per block), giving $D / a^{1/3} = 1.0703$. Modeling surviving parent blocks via a continuous Poisson occupancy heuristic with mean $\lambda(x) \approx 4aL^3/x^3$ yields
$$D \approx \frac{1}{2L}\int_0^\infty \bigl(1 - e^{-4aL^3/x^3}\bigr)\,dx = 2^{-1/3}\Gamma(2/3)\,a^{1/3} \approx 1.0748\,a^{1/3},$$
which explains why $L$ cancels to leading order.

A controlled sensitivity audit (Appendix B, Table B.5b), however, shows that this continuous integral is strictly a heuristic scale rather than an exact asymptotic constant for fixed integer cutoffs. Sweeping $L \in \{4, 8, 16, 24, 32, 48\}$ across three 48-bit prime-ratio families shifts $D / a^{1/3}$ from 0.96–0.99 ($L = 4$) to 1.04–1.07 ($L = 24\text{--}48$), with flat plateaus where two cutoffs stop at the same dyadic bisection level. More strikingly, disabling the curvature skip guard ($C = 0$) on the 56-bit instance lowers $D / a^{1/3}$ from 1.0703 to 1.0637—a shift of 0.0066, larger than the 0.0045 gap to 1.0748. Apparent closeness to 1.0748 therefore depends materially on discrete algorithmic settings, and both cutoff and skip sensitivity should accompany any constant comparison.
