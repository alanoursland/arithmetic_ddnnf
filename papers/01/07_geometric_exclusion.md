# 7. Certified Lattice-Interval Propagation for Bounded Divisor Compilation

Section 6 showed why compiling all factorizations of $XY = a$ inside a plausible range $X \in [l, r]$—the exact task behind bounded divisor counting (`#SAT` on $XY = a \land l \le X \le r$)—stalls at nearly one branching decision per odd candidate. Unlike early-stopping factorization of a semiprime, compiling an exact d-DNNF or counting all divisors in $[l, r]$ cannot stop at the first factor it finds: it must certify *every* empty region of $[l, r]$ unsatisfiable. Plain trial division ($a \bmod d$) offers no sublinear certificate for an empty interval either, since it must inspect $100\%$ of the odd integers in $[l, r]$ one by one. What a top-down compiler needs is a fast, exact-integer emptiness oracle for an entire MSB prefix interval $X \in [d_0, d_1]$: whenever the smooth hyperbola $y = a/x$ provably misses the integer lattice across $[d_0, d_1]$, that whole branch can be pruned by a single conflict clause without descending into lower bits. In this section we test whether LSB Hensel branching should precede geometric pruning, prove a Lean-verified $O(\log a)$ two-`floor_sum` interval-exclusion certificate, couple those certified prefix clauses directly to our d-DNNF compiler on $n = 10\text{--}16$ semiprime and multi-divisor instances, and benchmark standalone pruning against same-language trial division up to 60-bit products.

## 7.1 Should LSB Hensel Branching Precede Geometric Exclusion?

Sections 5 and 6 suggest a natural hybrid compilation strategy: branch on the bottom $k$ bits of $X$ first—using exact 2-adic Hensel lifting from Section 5.1 to force the bottom $k$ bits of $Y$—and then apply MSB geometric interval exclusion separately inside each of the $2^{k-1}$ surviving odd residue classes. Does deeper Hensel branching ($k \ge 2$) reduce total geometric work? We derive the curvature cost $W(k)$ across Hensel depths $k \ge 1$ step by step:

1. **Sub-lattice decomposition at depth $k$.** For an odd target $a$, branching on the bottom $k$ bits partitions $(X, Y)$ into $2^{k-1}$ odd residue classes $u \pmod{2^k}$, each fixing $v \equiv a u^{-1} \pmod{2^k}$ and restricting $(X, Y)$ to the affine sub-lattice $(u + 2^k t,\, v + 2^k s)$ of covolume $2^{2k}$.
2. **Curvature area per block.** Over an $x$-interval of width $H$ centered at $m$, the second derivative of $y = a/x$ is $2a/m^3$, so the continuous area between the secant above and the midpoint tangent below in $(x, y)$-space is $\approx \frac{a H^3}{4 m^3}$. Dividing by the sub-lattice covolume $2^{2k}$ gives the expected lattice-sliver area in $(t, s)$-coordinates:
   $$\mathrm{Area}_{t,s} \;\approx\; \frac{a H^3}{4 m^3 \cdot 2^{2k}}.$$
3. **Block count and total work across all $2^{k-1}$ branches.** Keeping $\mathrm{Area}_{t,s} = O(1)$ so that empty blocks prune cleanly requires relative block width $H / m = \Theta\bigl((2^{2k}/a)^{1/3}\bigr)$, and covering $[1, \sqrt{a}]$ dyadically takes $\Theta\bigl((a/2^{2k})^{1/3}\ln a\bigr)$ blocks per residue class. Summing independent curvature-limited searches across all $2^{k-1}$ residue classes yields
   $$\begin{aligned}
   W(k) &\propto 2^{k - 1} \cdot \left(\frac{a}{2^{2k}}\right)^{1/3} && \text{(branches } \times \text{ blocks per branch, omitting } \ln a\text{)} \\
        &= \frac{1}{2}\,a^{1/3}\,2^{k - 2k/3} && \text{(collect powers of } 2\text{)} \\
        &= \frac{1}{2}\,a^{1/3}\,2^{k/3} && \text{(strictly increasing in } k \ge 1\text{)}
   \end{aligned}$$

Within this curvature cost model, work is uniquely minimized at **$k = 1$**: stopping LSB propagation immediately after parity ($x_0 = y_0 = 1$, a single residue class of covolume $4$ that shrinks the curvature sliver by $4\times$ and widens every block by $4^{1/3} \approx 1.59\times$ for free) and switching directly to MSB interval exclusion. Deeper LSB Hensel branching ($k \ge 2$) multiplies residue branches ($2^{k-1}$) faster than the sub-lattice covolume ($2^{2k}$) widens prunable intervals ($2^{-2k/3}$), interpolating back toward $O(a^{1/2})$ at $k = n/2$. Extending the modulus from $2$ to a general wheel $m$ replaces $2^{k-1}/2^{2k/3}$ by $\phi(m)/m^{2/3}$: $m = 2$ (0.630) captures nearly all wheel savings, $m = 6$ (0.606) adds only $3.8\%$, and primes $p \ge 5$ strictly increase modeled work. *(Soundness below holds unconditionally for every block; $W(k)$ is a curvature cost model rather than a worst-case bound over arbitrary adaptive schedules.)*

## 7.2 Exact $k = 1$ Odd-Lattice `floor_sum` Certificate

For an odd integer $a \ge 3$, write odd candidate divisors as $d = 2t + 1$ ($t \ge 1$) and define two rational curves:

$$f(t) = -\frac{1}{2} + \frac{a}{4t + 2} = \frac{a - d}{2d}, \qquad g(t) = -\frac{1}{2} + \frac{a - 2}{4t + 2} = \frac{a - d - 2}{2d}.$$

On any interval $t \in [t_0, t_1]$ ($1 \le t_0 \le t_1$) with $d_0 = 2t_0 + 1$, $d_1 = 2t_1 + 1$, midpoint $t_m = \lfloor(t_0 + t_1)/2\rfloor$, $d_m = 2t_m + 1$, and $a_2 = a - 2 \ge 1$, define the factor-of-$2$-cancelled affine secant and midpoint-tangent functions:

$$U(t) = \frac{a(t_1 - t) + d_0\,\frac{a - d_1}{2}}{d_0 d_1}, \qquad L(t) = \frac{a_2(t_1 - t) + d_m\,\frac{a_2 - d_m}{2} - a_2(t_1 - t_m)}{d_m^2}.$$

Note that $a - d_1$ and $a_2 - d_m$ are differences of odd integers, so $\frac{a - d_1}{2}$ and $\frac{a_2 - d_m}{2}$ are exact integers.

**Theorem (Soundness of $k = 1$ odd-lattice `floor_sum` exclusion).** *For every odd integer $a \ge 3$ and all integers $1 \le t_0 \le t_1$,*

$$B(t_0, t_1) \;=\; \sum_{t=t_0}^{t_1} \lfloor U(t) \rfloor - \sum_{t=t_0}^{t_1} \lfloor L(t) \rfloor \;\ge\; \sum_{t=t_0}^{t_1} \mathbf{1}_{(2t+1) \mid a} \;\ge\; 0.$$

*In particular, whenever $B(t_0, t_1) = 0$, no odd integer $d \in [2t_0 + 1,\, 2t_1 + 1]$ divides $a$.*

*Proof.* We establish the pointwise chain $\lfloor L(t) \rfloor \le \lfloor g(t) \rfloor \le \lfloor f(t) \rfloor \le \lfloor U(t) \rfloor$ and the exact indicator identity $\lfloor f(t) \rfloor - \lfloor g(t) \rfloor = \mathbf{1}_{d \mid a}$ in four steps:

1. **Parity-rescued odd-divisor indicator ($\lfloor f(t) \rfloor - \lfloor g(t) \rfloor = \mathbf{1}_{d \mid a}$).** Divide $a - d$ by $2d$ with Euclidean quotient and remainder: $a - d = 2d \cdot q + r$ with $0 \le r < 2d$. Because $a$ and $d$ are both odd, $a - d$ is even, and since $2d \cdot q$ is even, the remainder $r$ must also be **even**:
   - *If $d \mid a$:* the quotient $a / d = 2s + 1$ is odd, so $a - d = d(2s) = 2d \cdot s$ gives $q = s$ and $r = 0$. Then
     $$\begin{aligned}
     \lfloor f(t) \rfloor - \lfloor g(t) \rfloor &= \left\lfloor \frac{2d \cdot s}{2d} \right\rfloor - \left\lfloor \frac{2d \cdot s - 2}{2d} \right\rfloor && \text{(substitute } a - d = 2d \cdot s\text{)} \\
       &= s - (s - 1) = 1 && \text{(since } 0 < 2 \le 2d\text{)}
     \end{aligned}$$
   - *If $d \nmid a$:* then $r \neq 0$ (otherwise $a = d(2q + 1)$ would be divisible by $d$); since $r$ is even and positive, $2 \le r < 2d$, so $0 \le r - 2 < 2d$ and
     $$\begin{aligned}
     \lfloor f(t) \rfloor - \lfloor g(t) \rfloor &= \left\lfloor \frac{2d \cdot q + r}{2d} \right\rfloor - \left\lfloor \frac{2d \cdot q + (r - 2)}{2d} \right\rfloor && \text{(with } 0 \le r - 2 < r < 2d\text{)} \\
       &= q - q = 0 && \text{(both remainders lie in } [0, 2d)\text{)}
     \end{aligned}$$
2. **Secant upper bound ($\lfloor f(t) \rfloor \le \lfloor U(t) \rfloor$ for $t \in [t_0, t_1]$).** Since $2d > 0$ and $d_0 d_1 > 0$, we cross-multiply $U(t) - f(t)$ using $2(t_1 - t) = d_1 - d$:
   $$\begin{aligned}
   \bigl[a(t_1 - t) + d_0\,\tfrac{a - d_1}{2}\bigr](2d) - (a - d)\,d_0 d_1
     &= \bigl[a(d_1 - d) + d_0(a - d_1)\bigr]d - (a - d)\,d_0 d_1 && \text{(distribute factor of } 2\text{)} \\
     &= a d d_1 - a d^2 + a d d_0 - d d_0 d_1 - a d_0 d_1 + d d_0 d_1 && \text{(expand products)} \\
     &= a d d_1 - a d^2 + a d d_0 - a d_0 d_1 && \text{(cancel } \pm d d_0 d_1\text{)} \\
     &= a(d - d_0)(d_1 - d) \;\ge\; 0 && \text{(since } a > 0 \text{ and } d_0 \le d \le d_1\text{)}
   \end{aligned}$$
   Dividing by $2d \cdot d_0 d_1 > 0$ gives $f(t) \le U(t)$, and monotonicity of $\lfloor \cdot \rfloor$ yields $\lfloor f(t) \rfloor \le \lfloor U(t) \rfloor$.
3. **Midpoint-tangent lower bound ($\lfloor L(t) \rfloor \le \lfloor g(t) \rfloor$ for all $t \ge 1$).** Using $(t_1 - t) - (t_1 - t_m) = t_m - t$, $2(t_m - t) = d_m - d$, and $a - d - 2 = a_2 - d$, we cross-multiply $g(t) - L(t)$ over the positive denominators $2d > 0$ and $d_m^2 > 0$:
   $$\begin{aligned}
   (a_2 - d)\,d_m^2 - \bigl[a_2(t_m - t) + d_m\,\tfrac{a_2 - d_m}{2}\bigr](2d)
     &= (a_2 - d)\,d_m^2 - \bigl[a_2(d_m - d) + d_m(a_2 - d_m)\bigr]d && \text{(distribute factor of } 2\text{)} \\
     &= a_2 d_m^2 - d d_m^2 - a_2 d d_m + a_2 d^2 - a_2 d d_m + d d_m^2 && \text{(expand products)} \\
     &= a_2 d^2 - 2a_2 d d_m + a_2 d_m^2 && \text{(cancel } \pm d d_m^2\text{)} \\
     &= (a - 2)(d - d_m)^2 \;\ge\; 0 && \text{(since } a \ge 3 \text{ and } (d - d_m)^2 \ge 0\text{)}
   \end{aligned}$$
   Dividing by $2d \cdot d_m^2 > 0$ gives $L(t) \le g(t)$, and hence $\lfloor L(t) \rfloor \le \lfloor g(t) \rfloor$.
4. **Summation over the block.** Combining Steps 1–3 gives $\mathbf{1}_{d \mid a} = \lfloor f(t) \rfloor - \lfloor g(t) \rfloor \le \lfloor U(t) \rfloor - \lfloor L(t) \rfloor$ for every $t \in [t_0, t_1]$. Summing from $t = t_0$ to $t_1$ yields $B(t_0, t_1) \ge \sum_{t=t_0}^{t_1} \mathbf{1}_{(2t+1) \mid a} \ge 0$, so $B(t_0, t_1) = 0$ forces every indicator term in the sum to equal $0$. $\square$

Both sums in $B(t_0, t_1)$ are instances of the affine lattice-point primitive

$$\mathrm{floor\_sum}(N, M, \alpha, \beta) \;=\; \sum_{i=0}^{N-1} \left\lfloor \frac{\alpha i + \beta}{M} \right\rfloor \qquad (N \ge 0,\; M > 0),$$

evaluated after substituting $i = t_1 - t \in \{0, \dots, t_1 - t_0\}$ so that both slopes $\alpha \in \{a,\, a - 2\}$ are positive (Figure 2a). Each call takes $O(\log M) = O(\log a)$ exact integer operations via Euclidean lattice reflection: reducing $(\alpha, \beta)$ modulo $M$ strips out integer multiples, and reflecting the remaining right triangle swaps the axes $(M, \alpha) \mapsto (\alpha \bmod M,\, M)$ exactly like Euclid's greatest-common-divisor algorithm. Both Lean 4's `Int` specification (Appendix A) and Python's arbitrary-precision `int` runtime execute every step in exact integer arithmetic with zero floating-point operations. Soundness and efficiency are strictly separated: a block is pruned *only* when $B(t_0, t_1) = 0$, while optional efficiency heuristics—a curvature skip guard ($a w^3 > C\,d_m^3$) that bisects steep blocks before calling `floor_sum`, and a leaf cutoff $L$—never affect soundness.

![Figure 2: (a) Hyperbola secant-tangent sandwich on the k=1 odd lattice; (b) 36-bit to 56-bit pruning efficiency and normalized terminal blocks.](figures/fig2_hyperbola_sandwich_and_scaling.svg)

*Figure 2.* **(a)** Schematic of the $k = 1$ odd-lattice sandwich over $t \in [t_0, t_1]$: the divisor-indicator strip $[g(t), f(t)]$ of vertical width $1/(2t + 1)$ is enclosed between the linear chord $U(t)$ above (touching $f$ at $t_0, t_1$) and the midpoint tangent $L(t)$ below (touching $g$ at $t_m$); because $\lfloor U(t) \rfloor - \lfloor L(t) \rfloor$ counts integers in the half-open interval $(L(t), U(t)]$, whenever no integer height $y = s$ lies in $(L(t), U(t)]$ at integer $t \in [t_0, t_1]$, $B(t_0, t_1) = 0$ certifies the block divisor-free in $O(\log a)$ time. **(b)** Across the measured 36–56-bit balanced semiprime family ($L = 24, C = 8$), the unexcluded candidate fraction tracks the modeled $a^{-1/6}$ decay down to $0.087$ ($91.3\%$ pruned at 56 bits) while normalized terminal blocks $D / a^{1/3}$ stabilize near $1.07$.

## 7.3 Coupling Certified Dyadic Clauses to the d-DNNF Compiler

Crucially, $B(t_0, t_1) = 0$ maps directly onto Boolean clause propagation inside the top-down d-DNNF compiler of Sections 4–6. Fixing the top $p$ most-significant bits of $X$—say $(x_{n-1}, \dots, x_{n-p}) = (b_0, \dots, b_{p-1})$, encoding prefix integer $P$—restricts $X$ to the exact dyadic interval $[P \cdot 2^{n-p},\; (P + 1)\cdot 2^{n-p} - 1]$. Whenever $B(t_0, t_1) = 0$ on the odd candidates inside that dyadic interval intersected with $[l, r]$, the theorem in Section 7.2 certifies the $p$-literal blocking clause

$$\bigvee_{j=0}^{p-1} \neg\bigl(x_{n-1-j} = b_j\bigr).$$

Adding these certified prefix clauses introduces zero auxiliary variables, preserves parsimony and every satisfying factorization $(X, Y)$, and allows unit propagation to prune divisor-free MSB subtrees immediately before branching into lower bits. Architecturally, we generate these clauses in a static CNF pre-pass before invoking `compile_cnf`, requiring zero internal changes to the compiler—paralleling recent *d-DNNF Modulo Theories* compilation [cite:masina2026ddnnfmt], which conjoins precomputed theory lemmas ahead of black-box propositional d-DNNF compilation (there to eliminate theory-inconsistent propositional models, whereas here our multiplier CNF already has the exact intended models and the certified clauses act as pure logically redundant arithmetic implicates that accelerate search without altering the compiled DAG). Because $B(t_0, t_1)$ depends solely on the fixed target $a$ and $X$'s prefix bits—never on $Y$ or carry variables—static dyadic preprocessing up to depth $p_{\max}$ visits the exact same intervals and emits the exact same blocking clauses as a lazy in-search theory callback under the `msb_pref_{p_max}` variable order (whereas an in-search callback would only differ under dynamic variable orders that assign bits of $X$ out of MSB-to-LSB sequence).

**Table 6.** Plain CNF versus `floor_sum`-augmented hybrid d-DNNF compilation inside the same top-down DPLL compiler across `hyperbola_box` semiprimes ($n = 10, 12, 14, 16$; 20s budget) and a multi-divisor $n = 12$ composite ($a = 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 23 = 5{,}870{,}865$, compiling all $8$ bounded factorizations in $X \in [1434, 2422]$). Dyadic prefix depth $p_{\max} = n - 3$ stops geometric checks at blocks of $4$ odd candidates.

| Instance ($X$-window, `oddX`) | Mode (Order) | `floor_sum` Calls | Certified Clauses | Models / Nodes | Decisions | `dec / oddX` | Pre-pass | Compile Time |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| $n = 10$ semiprime $506{,}951$ ($[485, 712],\; 114$) | Plain CNF (`msb_pref_3`) | 0 | 0 | 1 / 301 | 112 | 0.982 | — | 0.95s |
| $n = 10$ semiprime $506{,}951$ ($[485, 712],\; 114$) | Plain CNF (`msb_pref_7`) | 0 | 0 | 1 / 301 | 113 | 0.991 | — | 1.71s |
| $n = 10$ semiprime $506{,}951$ ($[485, 712],\; 114$) | **Hybrid +`floor_sum`** (`msb_pref_7`) | **30** | **17** | **1 / 301** | **17** | **0.149** | **0.16ms** | **0.22s** |
| $n = 12$ semiprime $8{,}155{,}519$ ($[1799, 2823],\; 513$) | Plain CNF (`msb_pref_3`) | 0 | 0 | 1 / 433 | 512 | 0.998 | — | 6.87s |
| $n = 12$ semiprime $8{,}155{,}519$ ($[1799, 2823],\; 513$) | Plain CNF (`msb_pref_9`) | 0 | 0 | 1 / 433 | 512 | 0.998 | — | 17.17s |
| $n = 12$ semiprime $8{,}155{,}519$ ($[1799, 2823],\; 513$) | **Hybrid +`floor_sum`** (`msb_pref_9`) | **85** | **57** | **1 / 433** | **28** | **0.055** | **0.48ms** | **0.37s** |
| $n = 12$ composite $5{,}870{,}865$ ($[1434, 2422],\; 494$) | Plain CNF (`msb_pref_3`) | 0 | 0 | 8 / 837 | 490 | 0.992 | — | 7.09s |
| $n = 12$ composite $5{,}870{,}865$ ($[1434, 2422],\; 494$) | Plain CNF (`msb_pref_9`) | 0 | 0 | 8 / 837 | 493 | 0.998 | — | 16.64s |
| $n = 12$ composite $5{,}870{,}865$ ($[1434, 2422],\; 494$) | **Hybrid +`floor_sum`** (`msb_pref_9`) | **108** | **61** | **8 / 837** | **54** | **0.109** | **0.57ms** | **1.55s** |
| $n = 14$ semiprime $148{,}379{,}081$ ($[8603, 12181],\; 1{,}790$) | Plain CNF (`msb_pref_3`) | 0 | 0 | *timeout* | *1,057* | — | — | $>20$s |
| $n = 14$ semiprime $148{,}379{,}081$ ($[8603, 12181],\; 1{,}790$) | **Hybrid +`floor_sum`** (`msb_pref_11`) | **203** | **129** | **1 / 589** | **54** | **0.030** | **1.16ms** | **0.86s** |
| $n = 16$ semiprime $2{,}373{,}901{,}421$ ($[34419, 48722],\; 7{,}152$) | Plain CNF (`msb_pref_3`) | 0 | 0 | *timeout* | *681* | — | — | $>20$s |
| $n = 16$ semiprime $2{,}373{,}901{,}421$ ($[34419, 48722],\; 7{,}152$) | **Hybrid +`floor_sum`** (`msb_pref_13`) | **542** | **358** | **1 / 769** | **144** | **0.020** | **3.69ms** | **3.01s** |

Table 6 evaluates this hybrid compilation pipeline directly against plain CNF compilation under a 20 s budget across factor widths $n = 10, 12, 14, 16$ and a 7-prime $n = 12$ composite $a = 5{,}870{,}865$ having $8$ distinct factorizations inside $X \in [1434, 2422]$. Stopping dyadic prefix checks at blocks of $4$ odd candidates ($p_{\max} = n - 3$), $0.16\text{--}3.69\text{ ms}$ of `floor_sum` preprocessing emits 17 to 358 certified prefix clauses that prune $89.5\%$ ($n = 10$), $98.4\%$ ($n = 12$ semiprime), $92.7\%$ ($n = 12$ composite), $99.8\%$ ($n = 14$), and $99.9\%$ ($n = 16$) of odd candidates ahead of bit-level search. At $n = 10$ and $n = 12$, holding the variable order fixed (`msb_pref_{n-3}`) cuts DPLL decisions by **$6.6\times$** ($113 \to 17$), **$18.3\times$** ($512 \to 28$, compiling $18.5\times$ faster than `msb_pref_3`), and **$9.1\times$** on the composite ($493 \to 54$), while producing structurally identical (DAG-isomorphic) d-DNNF circuits (301, 433, and 837 nodes; verified directly by canonical DAG comparison in the benchmark harness) whose linear-time model count returns the exact bounded divisor counts ($1$, $1$, and $8$). At $n = 14$ ($1{,}790$ odd candidates) and $n = 16$ ($7{,}152$ odd candidates), where plain CNF exceeds the 20 s budget, hybrid compilation finishes in $0.86\text{ s}$ ($54$ decisions, $0.030 \times \text{odd}X$) and $3.01\text{ s}$ ($144$ decisions, $0.020 \times \text{odd}X$—$50\times$ below $K$).

## 7.4 Standalone Scaling, Trial-Division Crossover, and Prior Work

**Operation counts versus same-language trial division.** Why does geometric interval exclusion pay off already at $n = 10\text{--}12$ inside a CNF compiler, whereas standalone arithmetic sweeps require much larger bit-widths to amortize? Inside a DPLL compiler, every unpruned odd candidate triggers unit propagation across dozens of multiplier clauses; on the standalone $n = 12$ window $[1799, 2823]$ ($513$ odd candidates), by contrast, a bare Python modulo loop (`a % d == 0` over all $513$ odd integers, no early stopping) executes $513$ C-dispatched integer remainders in $0.015\text{ ms}$, whereas standalone `floor_sum` exclusion ($L = 4, C = 0$) evaluates $107$ intervals (pruning $45$) and performs $72$ direct divisibility checks ($7.1\times$ fewer candidate checks) in $0.27\text{ ms}$. Because an interpreted Python Euclidean `floor_sum` pair costs roughly two orders of magnitude more than a single C-dispatched remainder, standalone wall-clock amortization occurs only once the $a^{1/2}$ versus $a^{1/3}\log a$ candidate gap grows wide enough.

**Table 7.** Standalone full-window scaling of certified $k = 1$ `floor_sum` exclusion ($L = 24, C = 8$; no early stopping, matching exact bounded divisor counting) alongside same-language full-window Python trial division ($a \bmod d$) across 36–56-bit balanced semiprimes.

| Product Bits | Odd Candidates | Tested ($T$) | Pruned ($P$) | Skipped ($S$) | Direct Checks | $\text{tested} / a^{1/3}$ | $\text{direct} / \text{odd}X$ | $D / a^{1/3}$ | `floor_sum` Time | Python $a \bmod d$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 36 | 97,425 | 1,358 | 470 | 2,703 | 74,266 | 0.404 | 0.762 | 0.9289 | 10.9 ms | 4.0 ms |
| 40 | 389,713 | 7,047 | 3,391 | 8,330 | 204,493 | 0.832 | 0.525 | 1.0150 | 46.9 ms | 16.2 ms |
| 44 | 1,558,822 | 28,904 | 15,323 | 24,195 | 534,130 | 1.354 | 0.343 | 1.0521 | 0.18 s | 0.065 s |
| 48 | 6,235,297 | 101,025 | 57,122 | 70,162 | 1,354,589 | 1.879 | 0.217 | 1.0589 | 0.66 s | 0.30 s |
| 52 | 24,941,125 | 328,922 | 192,570 | 201,043 | 3,445,186 | 2.427 | 0.138 | 1.0688 | 1.99 s | 1.25 s |
| 56 | 99,764,500 | 1,022,871 | 607,656 | 557,894 | 8,693,432 | 2.996 | 0.087 | 1.0703 | 6.44 s | 4.50 s |

Table 7 and Figure 2b track that crossover across 36–56-bit balanced semiprimes (see Appendix B.5, Table B.5a for the 16–44-bit unguarded $L = 4, C = 0$ sweep). At $L = 24, C = 8$, $\text{tested} / a^{1/3}$ grows linearly in $\log a$ ($+0.43$ to $+0.57$ per $+4$ product bits), while the unexcluded candidate fraction $\text{direct} / \text{odd}X$ drops by $1.58\times$ per $+4$ bits down to $0.087$ at 56 bits ($91.3\%$ of odd candidates certified empty without testing, $11.5\times$ fewer divisibility checks). Raising the leaf cutoff to $L = 192$ balances Python's per-call `floor_sum` cost against leaf modulo sweeps, reaching exact wall-clock parity with bare Python trial division at 56 bits ($4.34\text{ s}$ vs. $4.38\text{ s}$) and pulling ahead at 60 bits ($14.48\text{ s}$ vs. $17.39\text{ s}$ across $399.1\text{M}$ odd candidates). Across every completed search, the number of terminal direct-check blocks satisfies the exact binary-tree identity $D = T + S - 2P + 1$, with $D / a^{1/3}$ stabilizing near $1.07$ ($365{,}454 / a^{1/3} = 1.0703$ at 56 bits); Appendix B.5 (Table B.5b) derives the continuous Poisson reference scale $2^{-1/3}\Gamma(2/3) \approx 1.0748$ and audits its sensitivity to discrete $L$ and $C$.

**Relation to prior work and geometric parallel.** Every mathematical ingredient of the certificate is classical: Euclidean lattice-point counting under a rational line dates back to Gauss and Eisenstein [cite:eisenstein1844geometrischer, cite:graham1994concrete], alongside $O(a^{1/3})$ hyperbola chord/tangent approximation [cite:voronoi1903, cite:lehman1974factoring, cite:sladkey2012divisor, cite:tao2012primes, cite:helfgott2020sieve] and odd-candidate restriction [cite:costa2014faster]. Two lines of work supply the immediate precedents for combining divisor-interval geometry with Boolean clauses. On the analytic side, Hiary [cite:hiary2016deterministic] gave a deterministic $O(a^{1/3}\log^2 a)$ factoring algorithm using interval exclusion of width $\propto x / a^{1/3}$. On the SAT-and-computer-algebra side, Ajani and Bright [cite:ajanibright2024sat] embed Coppersmith lattice reduction [cite:coppersmith1997small] inside a CDCL SAT solver on leaked-bit RSA factoring to emit factor-bit blocking clauses whenever partial assignments fail (see also Masina et al. [cite:masina2026ddnnfmt] for precomputed theory lemmas in d-DNNF compilation). Here we pair Hiary-style convex interval exclusion with two exact $O(\log a)$ affine floor sums to emit Lean-certified dyadic MSB clauses for exact `#SAT` and DAG-preserving d-DNNF compilation. At $\Theta(a^{1/3}\log a)$ modeled intervals, affine lattice exclusion is asymptotically slower than deterministic $O(a^{1/4})$ Pollard–Strassen [cite:pollard1974theorems, cite:strassen1977einige, cite:costa2014faster], $O(a^{1/5})$ Harvey [cite:harvey2021fifth], and LLL-based $a^{1/4}$-interval methods [cite:coppersmith1997small]. Its role here is not as a standalone factoring competitor, but as a Lean-verified, zero-auxiliary UNSAT interval propagator for d-DNNF compilation and bounded model counting—illustrating on fixed-$a$ queries the same structural phenomenon proven universally in Section 3: linear primitives, whether variable-disjoint rectangles on $M_n$ or affine floor sums on $y = a/x$, face inherent curvature barriers against the bilinear geometry of multiplication.
