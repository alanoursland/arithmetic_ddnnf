# Section 7: Breaking the Floor: Certified Convex Geometry on the $k = 1$ Odd Lattice

*(Draft sketch for Paper 01. Sources: `src/arithmetic_ddnnf/geometry/floor_sum.py`, `lean/ArithmeticDdnnf/OddLattice.lean`, `theory/curvature_constant_audit.md`, `results/geometry_vs_cnf_factoring.json`, `results/geometry_scaling_optimized.json`.)*

---

## 7.1 Hensel-Depth Scaling Law and Wheel Optimality

- **Why not combine deeper Hensel lifting with geometry?** For odd $a$, branching to Hensel depth $k$ splits $(X, Y)$ into $2^{k-1}$ odd residue classes $u \pmod{2^k}$, each forcing $v \equiv a u^{-1} \pmod{2^k}$ and restricting $(X, Y)$ to the sub-lattice $(u + 2^k t,\, v + 2^k s)$ of covolume $2^{2k}$.
- **Curvature-sliver area:** On an $x$-block of width $H$ centered at $m$, the area between the secant and midpoint tangent in $(t, s)$-coordinates is
  $$\mathrm{Area}_{t,s} \approx \frac{a H^3}{4 m^3 \cdot 2^{2k}}.$$
  Keeping $\mathrm{Area}_{t,s} = O(1)$ allows block width $H / m = O((2^{2k}/a)^{1/3})$, requiring $\sim (a / 2^{2k})^{1/3} \ln a$ blocks per residue class. Summing across all $2^{k-1}$ classes gives total work
  $$W(k) \propto 2^{k-1} \cdot \left(\frac{a}{2^{2k}}\right)^{1/3} = \frac{1}{2}\,a^{1/3}\,2^{k/3}.$$
- **Consequence (within the independent-class curvature cost model):** Under the model of processing each compatible residue class independently at its curvature-prescribed block width, $k = 1$ (the odd lattice, 1 residue class, covolume $4$) is the **unique optimum**, shrinking the sliver by $4\times$ and widening every block by $4^{1/3} \approx 1.59\times$ for free. Deeper Hensel levels ($k \ge 2$) increase predicted work monotonically, interpolating back toward $O(a^{1/2})$ at $k = n/2$. *(Note: soundness holds unconditionally for every block; this $W(k)$ law is a curvature cost model rather than a worst-case bound over arbitrary adaptive schedules.)*
- **Wheel optimality:** Extending to modulus $m$ multiplies work by $\phi(m)/m^{2/3}$. The $m = 2$ odd lattice ($0.630$) captures nearly all wheel gains; $m = 6$ ($0.606$) adds only $3.8\%$, and primes $p \ge 5$ strictly increase work.

## 7.2 Exact $k = 1$ Odd-Lattice `floor_sum` Certified Exclusion

- **Reduced curves & exact indicator:** Parametrizing odd divisors $d = 2t + 1$ and odd cofactors $2s + 1$, define
  $$f(t) = -\frac{1}{2} + \frac{a}{4t + 2}, \qquad g(t) = -\frac{1}{2} + \frac{a - 2}{4t + 2}.$$
  The vertical strip has width $f(t) - g(t) = \frac{1}{2t + 1}$, and the floor difference $\lfloor f(t) \rfloor - \lfloor g(t) \rfloor \in \{0, 1\}$ equals $1$ iff $(4t + 2) \mid (a - 2t - 1)$.
  - **Parity rescue:** A priori, $(4t+2) \mid (a - 2t - 1)$ looks stronger than $(2t+1) \mid a$, but when $a$ is odd and $(2t+1) \mid a$, the cofactor $a/(2t+1) - 1 = 2s$ is automatically even—so the factor of $2$ comes for free, and the indicator is exact.
- **One-line integer convexity bounds (no calculus):** Over an odd-index block $[t_0, t_1]$ with $d = 2t + 1$, $d_0 = 2t_0 + 1$, $d_1 = 2t_1 + 1$, and midpoint $d_m = 2t_m + 1$:
  - *Secant upper bound $U(t) \ge f(t)$:* Cross-multiplying reduces $U(t) - f(t) \ge 0$ to the exact integer identity $a(d - d_0)(d_1 - d) \ge 0$.
  - *Midpoint-tangent lower bound $L(t) \le g(t)$:* Cross-multiplying reduces $g(t) - L(t) \ge 0$ to $(a - 2)(d - d_m)^2 \ge 0$.
- **Certified soundness (`OddLattice.lean`):** Since $U(t) \ge f(t) \ge g(t) \ge L(t)$ pointwise,
  $$B = \sum_{t=t_0}^{t_1} \lfloor U(t) \rfloor - \sum_{t=t_0}^{t_1} \lfloor L(t) \rfloor \;\ge\; \sum_{t=t_0}^{t_1} \bigl(\lfloor f(t) \rfloor - \lfloor g(t) \rfloor\bigr) \;\ge\; 0.$$
  Both linear floor sums are evaluated in $O(\log a)$ exact integer arithmetic via the Euclidean `floor_sum` algorithm (with exact `/2` factor cancellation reducing $4t + 2 \to 2t + 1$).
  - **Clean separation of soundness and heuristics:** Pruning fires *only* when $B = 0$, and divisors are claimed *only* at leaves via `a % d == 0`. Thus the curvature skip guard ($a w^3 > C\,d_m^3$) and leaf cutoff $L$ are strictly efficiency-only—they can never cause a missed divisor or false positive.
  - **Lean 4 mechanization:** `odd_divisor_indicator`, `secant_upper_bound`, `tangent_lower_bound`, and `certified_exclusion_sound` (`OddLattice.lean`), together with `floorSumNat_eq_sumNat`, `floorSumSigned_eq_sumRange`, and `certifiedOddDivisorUpperBound_sound` (`FloorSum.lean`), are all machine-checked end-to-end in core Lean 4 (with zero external dependencies).

## 7.3 Geometric Parallel to the Compilation Barrier (and Relation to Prior Work)

- **Conceptual parallel (not a formal reduction):** `floor_sum` counts lattice points under a *line* in $O(\log a)$—the one regime where lattice counting is easy. Because $f, g$ are *convex*, sandwiching the arc with secants and tangents loses exactness in proportion to $f''(t) \sim a / t^3$, placing piecewise-linear exclusion at the classical $a^{1/3}$ wall. While Section 3's universal DNNF lower bound does not formally constrain fixed-$a$ factoring runtime, both regimes illustrate the same structural theme: linear/decomposable primitives (variable-disjoint rectangles on $M_n$; affine floor sums on $y = a/x$) hit sharp exponential walls against the bilinear/hyperbolic geometry of multiplication.
- **Relation to prior work (defensive positioning):**
  - *Classical ingredients & interval exclusion:* $O(\log a)$ Euclidean summation of $\lfloor(\alpha i + \beta)/m\rfloor$ (`floor_sum`, AtCoder Library / yosupo 2020) and $O(a^{1/3})$ hyperbola lattice-point approximation (Voronoï 1903; Lehman 1974; Sladkey 2012; Tao, Croot & Helfgott 2012; Helfgott 2020) are classical. Most closely, **Hiary (Math. Comp. 2016, Theorem 2.1 and following interval variant)** gave a deterministic $O(a^{1/3}\log^2 a)$ factoring algorithm and an explicit interval divisor-exclusion method over $[z, z+w]$ with nominal block width $\propto x / a^{1/3}$. Our odd-candidate restriction is the divisor-exclusion analogue of Costa & Harvey's odd-candidate saving (Math. Comp. 2014).
  - *Not a factoring-complexity advance:* At $\Theta(a^{1/3}\log a)$ curvature-model intervals, our filter is asymptotically slower than deterministic $O(a^{1/4})$ Pollard–Strassen (Pollard 1974; Strassen 1977; Costa & Harvey 2014) and $O(a^{1/5})$ Harvey (Math. Comp. 2021), as well as LLL-based $a^{1/4}$-interval divisor finding (Coppersmith 1997). The $15{,}000\times$ speedup below is strictly against a CNF/SAT baseline, not against number-theoretic factoring.
  - *Our specific contribution:* A self-contained, exact two-`floor_sum` zero-exclusion certificate (secant/midpoint-tangent integer convexity verified end-to-end in Lean 4, isolating soundness from efficiency heuristics) plus the Hensel-depth cost-model law $W(k) \propto \frac{1}{2}a^{1/3}2^{k/3}$ and controlled curvature-constant audit.

## 7.4 Direct CNF Comparison and Asymptotic Scaling (16 to 56 Bits)

- **Head-to-head vs. CNF (`results/geometry_vs_cnf_factoring.json`, $n = 12$, `x_window = [1799, 2823]`, `oddX = 513`):**
  - CNF `hyperbola_box` (`msb_pref_3`): `512` decisions (`0.998 * oddX`), `7,720 ms`.
  - $k = 1$ `floor_sum` exclusion: `107` intervals tested + `72` direct checks = `179` total work (**`0.349 * oddX`**), **`0.51 ms`** (**$15{,}000\times$ faster**).
- **Exclusion asymptote (16–56 bits, `results/geometry_scaling_optimized.json`):**
  - Across 36–56 product bits (`opt_L24_C8`), the unexcluded fraction `direct / oddX` drops by **`1.58×` per $+4$ product bits** (`0.762 -> 0.525 -> 0.343 -> 0.217 -> 0.138 -> 0.087`), matching the theoretical $2^{2/3} = 1.587\times$ ($1 - O(a^{-1/6})$) exclusion asymptote, and direct checks grow by `2.523×` per $+4$ bits (vs. $2^{4/3} = 2.520\times$).
  - Across 16–44 product bits (`base_L4_C0`, `geometry_vs_cnf_factoring.json`), `tested / a^(1/3)` grows strictly linearly in $\log a$ (`+0.67` to `+0.73` per $+4$ bits: `0.93 -> 1.47 -> 2.08 -> 2.75 -> 3.43 -> 4.13 -> 4.86 -> 5.59`), directly confirming the $\Theta(a^{1/3} \log a)$ interval-test scaling law. (Under `opt_L24_C8`, `tested / a^(1/3)` likewise grows linearly at `+0.43` to `+0.56` per $+4$ bits from 36 to 56 bits.)
- **Pure-Python optimization & tuning law (56-bit semiprime `174483047 * 228170149`, 99.8M odd candidates):**
  - Baseline (`L = 24, C = 8`): `9.99s`.
  - Exact `/2` cancellation + `divmod` + inlined Euclidean loop at `L = 24`: **`6.49s` ($1.54\times$ speedup)** with **bit-identical** tree counters (`1,022,871` tested, `607,656` pruned, `557,894` skipped, `8,693,432` direct)—proving a pure micro-optimization with zero algorithmic drift.
  - **Margin tuning law:** Since one `floor_sum` pair costs $\sim 10\times$ a modulo check in pure Python, raising the leaf cutoff $L$ trades `floor_sum` calls for direct checks until their times balance: `L = 48/64` (`5.50s`), `L = 96/128` (`4.78s`), `L = 192` (**`4.65s`** in pure, dependency-free Python).
- *(Planned **Figure 2:** Log-log scaling of `tested`, `pruned`, `direct`, and `D / a^(1/3)` from 16 to 56 bits.)*

## 7.5 Terminal-Block Decomposition and Curvature-Constant Audit

- **Exact tree identity (`theory/curvature_constant_audit.md`):** For a completed search without early stopping, the number of terminal direct-check blocks is exactly
  $$D = T + S - 2P + 1,$$
  where $T = \text{tested}$, $S = \text{skipped}$, $P = \text{pruned}$. On the 56-bit run (`L = 24, C = 8`), $D = 365{,}454$ (`23.79` candidates/block), giving $D / a^{1/3} = 1.0703$ (vs. $\text{direct} / a^{1/3} \approx 25.46$).
- **Continuous Poisson curvature heuristic:** Modeling surviving parent blocks via $\lambda(x) \approx 4aL^3/x^3$ yields
  $$D \approx \frac{1}{2L} \int_0^{\infty} \bigl(1 - e^{-4aL^3/x^3}\bigr)\,dx = 2^{-1/3}\Gamma(2/3)\,a^{1/3} \approx 1.0748\,a^{1/3},$$
  explaining why $L$ cancels to leading order.
- **Controlled sensitivity audit (epistemic guardrail):**
  - *Discrete-cutoff dependence:* Sweeping $L \in \{4, 8, 16, 24, 32, 48\}$ across three 48-bit prime-ratio families shows $D / a^{1/3}$ moving from `0.96–0.99` ($L = 4$) to `1.04–1.07` ($L = 24\text{--}48$), with plateaus where two cutoffs share a dyadic bisection level.
  - *Curvature-skip sensitivity:* Disabling `skip=8` (`skip=0`) on the 56-bit instance lowers $D / a^{1/3}$ from `1.0703` to `1.0637`—a shift of `0.0066`, larger than the `0.0045` gap to `1.0748`. Thus $2^{-1/3}\Gamma(2/3)$ gives the right order-1 heuristic scale, while the apparent closeness at `L = 24, skip = 8` depends materially on discrete settings.
