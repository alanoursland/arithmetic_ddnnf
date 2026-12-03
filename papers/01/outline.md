# Paper 01 Outline

**Proposed Title:**  
**On the Knowledge-Compilation Complexity of Integer Multiplication: Exponential DNNF Lower Bounds, Propagation Asymmetries, and Geometric Exclusion**

---

## Abstract (Sketch)

Knowledge compilation into deterministic decomposable negation normal form (d-DNNF) enables tractable exact model counting, conditioning, and enumeration on a single reusable representation—raising the question of how integer arithmetic behaves under compilation, where multiplication ($XY = Z$) and factorization ($XY = a$) become symmetric conditioning queries on the same relation. We investigate this question theoretically and empirically across three regimes: universal compilation, partially conditioned compilation, and instance-specific factorization.

First, we prove an unconditional exponential lower bound of $\Omega(2^{2n/3}/n)$ edges on *arbitrary* DNNF representations of the universal $n$-bit integer multiplication relation $M_n(X, Y, Z) \iff XY = Z$, independent of auxiliary variables and encoding choice, by combining existential forgetting, operand-weighted $U$-smoothing, a weighted balanced-rectangle cover, and an orthogonal-subspace argument in $\mathbb{R}^2$. Second, using parsimonious Boolean and native finite-domain (FD) encodings in ModeNexus, we contrast strictly linear ripple-carry addition ($20n - 3$ nodes) against universal schoolbook multiplication ($\approx 2.0 \cdot 4^n$ nodes) and show that radix-$2^b$ FD packing compresses fan-out without achieving sub-$4^n$ edge sharing. Third, sweeping $k = 0 \dots 2n$ fixed output bits reveals a sharp LSB–MSB asymmetry: LSB conditioning induces exact Hensel lifting via plain unit propagation ($2^{n-1} - 1$ decisions at $k = n$), whereas MSB conditioning suffers a $24\text{--}80\times$ search–representation gap driven by carry-chain blindness; two-sided conditioning minimizes model count according to the hyperbolic-strip law $2^{n-1} \ln(2^{2n}/A_{\text{mid}})$. Fourth, on instance-specific factoring ($n = 10, 12$) with zero-auxiliary range comparators, plain CNF propagation hits an exact $K - 1$ binary-tree floor (zero interior pruning inside the feasible hyperbola strip). Finally, we show analytically why deeper Hensel branching hurts geometric exclusion ($W(k) \propto \frac{1}{2} a^{1/3} 2^{k/3}$), and demonstrate a certified $k = 1$ odd-lattice `floor_sum` branch-and-bound filter that breaks the CNF floor cleanly, scaling to 56-bit semiprimes in pure Python while matching the exact Poisson curvature constant $(1/2)^{1/3}\Gamma(2/3) \approx 1.075$ to within $0.4\%$.

---

## Core Contributions

1. **Unconditional DNNF Lower Bound for Universal Multiplication:** Complete proof of $|E(C)| \ge (2^{2n/3} - 8n)/(2n + 2) = \Omega(2^{2n/3}/n)$ for arbitrary DNNFs computing $\exists W.\, C \equiv M_n$ (and $\Omega(2^{n/3}/\sqrt{n})$ for unbounded-fan-in node count).
2. **Controlled Empirical Separation of Representation vs. Search:** Parsimonious Boolean and radix-$2^b$ FD compilation benchmarks distinguishing universal compilation ($XY = Z$), partial output conditioning, and instance-specific factoring ($XY = a$), exposing both the $2^{2n/3}$ vs. $4^n$ gap and a concrete singleton-BCP bottleneck in native FD compilation (`fd.py`).
3. **Quantitative Analysis of Two-Sided Conditioning & Propagation Barriers:** Exact characterization of LSB Hensel lifting, the MSB carry-chain blindness gap (controlled for branching order), the hyperbolic-strip model-count law for two-sided conditioning, and the exact $K - 1$ decision floor inside range-constrained hyperbola boxes.
4. **Hensel–Geometry Tradeoff & Certified $k = 1$ `floor_sum` Exclusion:** Proof that $k = 1$ (odd lattice) uniquely minimizes work ($W(k) \propto \frac{1}{2} a^{1/3} 2^{k/3}$) and lies within $4\%$ of the global wheel optimum ($\phi(m)/m^{2/3}$), backed by an exact integer `floor_sum` implementation validated up to 56-bit semiprimes against the Poisson curvature integral.

---

## Section-by-Section Outline

### 1. Introduction
- **Reversible arithmetic via knowledge compilation:** Compiling $M_n(X, Y, Z)$ once supports multiplication, division, factoring, prefix divisor counting, and bounded divisor counting via conditioning.
- **Counting vs. compiling:** Motivated by recent advances in exact model counting and algebraic/tensor-network `#SAT`, we examine the fundamental separation between *computing a count* and *materializing a reusable decomposable circuit*.
- **Roadmap & summary of the three complexity regimes:**
  1. Decomposable Boolean representation ($XY = Z$): $\Omega(2^{2n/3}/n)$ proven floor, $\Theta(4^n)$ empirical ceiling.
  2. Local logical propagation ($XY = a$ in CNF/FD DPLL): $\Theta(a^{1/2})$ floor inside the feasible hyperbola strip.
  3. Global convex geometry ($k = 1$ odd-lattice `floor_sum`): $\Theta(a^{1/3} \log a)$ with exact curvature constant $1.075$.

### 2. Preliminaries and Experimental Methodology
- **DNNF, d-DNNF, smoothness, and size conventions:** Explicit distinction between edge size $|E(C)|$ and unbounded-fan-in node size $|V(C)|$.
- **Parsimonious encodings & exact-`int` counting:** Why exact counting requires parsimony (1-to-1 extension to auxiliaries) and arbitrary-precision integer evaluation (`exact_conditioned_count`) rather than IEEE-754 float WMC.
- **Three distinct workloads:** Universal ($XY = Z$), partially conditioned (subset of $Z$ fixed), and instance-specific ($XY = a$).
- **Experimental platform:** ModeNexus (`0.2.0`) Boolean (`compile_cnf`) and native finite-domain (`compile_fd`) compilers with cooperative `CompileControl` budgets (recording timeouts as data).

### 3. Exponential DNNF Lower Bound for Universal Multiplication
*(Source: `theory/multiplication_lower_bound.md`)*
- **Main Theorem (Theorem 1):** $|E(C)| \ge \frac{2^{2n/3} - 8n}{2n + 2}$ for any DNNF $C$ with $\exists W.\, C \equiv M_n$.
- **Proof structure:**
  - *Lemma 1 (Existential Forgetting):* Projecting out $W$ preserves decomposability and does not increase $|E(C)|$.
  - *Lemma 2 (Binarization & $U$-Smoothing):* Overhead $(2n + 2)|E(C')| + 8n$; why $U$-smoothing is necessary to prevent $\lor$-gates from jumping across the $[\frac{2n}{3}, \frac{4n}{3}]$ weight window.
  - *Lemma 3 (Weighted Balanced-Rectangle Cover):* Weighting only the $2n$ operand bits $U = X \cup Y$ (output bits $Z$ have weight $0$), with DAG-context soundness proof.
  - *Lemma 4 (Output Injectivity):* $(x_A, y_A)$ uniquely determines $z_A$ inside any rectangle.
  - *Lemma 5 (Orthogonal-Subspace Rectangle Bound):* Alternating sum yields $\Delta x_A \Delta y_B + \Delta y_A \Delta x_B = 0$, giving $V_A \perp V_B$ in $\mathbb{R}^2$. Case 1 gives $\le 2^{4n/3}$; Cases 2 and 3 give $\le 2^n$.
- **Relation to prior work:** Specialization of Bova–Capelli–Mengel–Slivovsky (IJCAI/JAIR 2016); contrast with single-middle-bit branching-program lower bounds (Bryant 1991; Bollig, Woelfel, Sauerhoff 2000–2006), explaining why the full $2n$-bit relation $M_n$ yields an elementary algebraic proof without universal hashing.

### 4. Universal Compilation: Addition vs. Multiplication and Finite-Domain Encodings
*(Sources: `results/baseline_add_vs_mul.json`, `results/fd_vs_boolean_mul.json`)*
- **Addition control case:** Ripple-carry addition under `interleaved` order compiles to exactly $20n - 3$ nodes and $32n - 12$ edges ($n = 2 \dots 8$).
- **Schoolbook multiplication scaling:** `nodes / 4^n` converges from $3.50 \to 2.09$ ($n = 2 \dots 6$) as zero-operand dilution $(2^{n+1}-1)/4^n$ vanishes; `interleaved` is $4.3\times$ faster than `minfill` at $n = 6$ because mid-tree caching gets almost no hits regardless of order.
- **Native FD & radix-$2^b$ block encodings:**
  - `fd_bin` matches `bool_cnf` node-for-node with 15–20% faster compile times (interned clause IDs); `dtree` beats `minfill` by $3.6\times$ without domain knowledge.
  - **The fan-out compression guardrail:** Tracking `edges / 4^n` alongside `nodes / 4^n` reveals that radix-4 and radix-8 remain $\Theta(4^n)$ (decisions follow $(r^{2L}-1)/(r-1)$).
- **The $2^{2n/3}$ vs. $4^n$ gap:** Highlighting the wide exponent gap between our proven lower bound ($\approx 1.59^n$) and schoolbook DPLL compilation ($4^n$).

### 5. Partial Output Conditioning and the LSB–MSB Asymmetry
*(Sources: `results/partial_z_curve.json`, `results/msb_order_control.json`, `results/fd_partial_z_factoring.json`)*
- **Sweeping $k = 0 \dots 2n$ on balanced odd semiprimes ($n = 6, 7, 8$):**
  - `lsb_first`: Exact Hensel lifting via plain BCP ($2^{n-1}$ models and $2^{n-1}-1$ decisions at $k = n$); zero internal sharing (`edges / models = \Theta(n^2)`).
  - `msb_first`: $46\times$ slower and $80\times$ more decisions at $n=7, k=7$ despite nearly identical circuit size.
  - `two_sided`: Analytic hyperbolic-strip formula $\#\text{models} \approx 2^{n-1} \ln(2^{2n}/A_{\text{mid}})$ matching observations (`18.4 vs 16`, `52.9 vs 54`, `97.0 vs 96`), strictly beating both one-sided schedules whenever $a > 2^{2n}/e$.
- **Branching-order control check (`msb_operands`):** Cuts `msb_first` decisions by $2.6\times$ (pruning extreme overflow/underflow quadrants) and cuts edges by $30\%$, yet remains $31\times$ more decisions than `lsb_first`—isolating intrinsic carry-chain blindness along $xy \approx A$.
- **FD multi-valued BCP bottleneck (`fd.py:434`):** Why radix-4 and radix-8 get *zero* MSB pruning in ModeNexus (`1,350/1,365` and `578/585` decisions): singleton-only BCP does not intersect partial domain restrictions, motivating signed-CNF domain-narrowing BCP.

### 6. Instance-Specific Factoring with Zero-Auxiliary Range Comparators
*(Source: `results/range_factoring.json`)*
- **Zero-auxiliary, MSB-arc-consistent comparators:** Prefix-implication clauses for $l \le X \le r$ (at most $n$ clauses per bound, 0 auxiliaries, 100% parsimonious).
- **Results at $n = 10$ ($613 \times 827$) and $n = 12$ ($2311 \times 3529$):**
  - Symmetry breaking ($2 \le X \le \lfloor\sqrt{a}\rfloor$) + `msb_pref_2` prunes the $X < 2^{n-2}$ underflow quadrant cleanly (`dec / oddX = 0.641`, `915 = 916 - 1` decisions at $n=12$).
  - Inside `x_window` and coupled `hyperbola_box` ($X \in [l, r] \land Y \in [\lceil a/r \rceil, \lfloor a/l \rfloor]$), wall time drops $2.3\times$ (`17.74s -> 7.72s`) via cheaper residual clauses, **but decisions lock onto the exact $K - 1$ binary-tree floor (`512` for `513` odd candidates)**—proving zero interior pruning by plain CNF BCP.
  - Branching on $Y$ MSBs (`msb_pref_3_xy`) nearly doubles decisions by breaking Hensel lifting.

### 7. Breaking the Floor: Certified Convex Geometry on the $k = 1$ Odd Lattice
*(Sources: `results/geometry_vs_cnf_factoring.json`, `results/geometry_scaling_optimized.json`)*
- **Hensel-depth scaling law:** Derivation of $W(k) \propto 2^{k-1}(a / 2^{2k})^{1/3} = \frac{1}{2} a^{1/3} 2^{k/3}$, proving $k = 1$ (odd lattice) is uniquely optimal while deeper Hensel branching ($k \ge 2$) interpolates back toward $O(a^{1/2})$.
- **Wheel optimality:** Multiplicative factor $\phi(m)/m^{2/3}$ shows $m = 2$ ($0.630$) captures nearly all wheel gains ($m = 6$ adds only $3.8\%$; primes $p \ge 5$ hurt).
- **Exact $k = 1$ `floor_sum` certified exclusion:** Exact indicator $\mathbf{1}_{(2t+1)\mid a} = \lfloor \frac{a-2t-1}{4t+2} \rfloor - \lfloor \frac{a-2t-3}{4t+2} \rfloor$, exact rational secant upper bound $U(t)$ and midpoint-tangent lower bound $L(t)$, and $O(\log a)$ exact integer Euclidean `floor_sum`.
- **Direct CNF comparison ($n = 12$, `x_window`):** `0.349 * oddX` work in `0.51 ms` vs. CNF's `0.998 * oddX` in `7,720 ms` ($15{,}000\times$ speedup).
- **Asymptotic scaling (16-bit to 56-bit semiprimes):**
  - Exact tree decomposition: `pruned` carries the $\Theta(a^{1/3} \log a)$ factor; `direct_leaves` is strictly $\Theta(a^{1/3})$, converging to `1.070 * a^(1/3)` vs. the Poisson curvature integral $(1/2)^{1/3}\Gamma(2/3) \approx 1.075$ (within $0.4\%$).
  - Curvature skip guard (`curvature_skip_threshold=8`) + raised leaf cutoff (`leaf_threshold=24`) yields `2.523×` direct-check growth per $+4$ bits (vs. exact $2^{4/3} = 2.520\times$) and factors a 56-bit semiprime (99.8M odd candidates) in `9.99s` of pure Python.

### 8. Discussion, Limitations, and Open Problems
- **Counting vs. compiling:** Reconciling the $\Omega(2^{2n/3}/n)$ DNNF lower bound with subexponential algebraic/tensor-network `#SAT` and $O(a^{1/3})$ geometric divisor counting.
- **Limitations & scope:** ModeNexus's pure-Python DPLL lacks CDCL; evaluating whether CDCL-based d-DNNF compilers (`c2d`, `dsharp`, `D4`) break the $K - 1$ floor inside the hyperbola strip is an important follow-up.
- **Open problems:**
  1. Closing the universal multiplication DNNF gap between $\Omega(2^{2n/3}/n)$ and $O(4^n)$ (e.g., CRT/modular or Karatsuba-based encodings, or tighter lower bounds).
  2. Signed-CNF domain-narrowing BCP for native FD knowledge compilation.
  3. Small-scale tensor-network contraction vs. d-DNNF size on $M_n$.

---

## Planned Figures & Tables

- **Table 1:** Universal addition vs. multiplication scaling ($n = 2 \dots 8$), including `nodes / 4^n` convergence.
- **Table 2:** `bool_cnf` vs. `fd_bin` vs. `fd_radix4` vs. `fd_radix8` at $n = 6$ (`nodes/4^n`, `edges/4^n`, time, decisions).
- **Figure 1:** Partial-$Z$ conditioning curves ($k = 0 \dots 2n$ at $n = 6, 7, 8$) comparing `lsb_first`, `msb_first`, and `two_sided` (model count, nodes, and compile time).
- **Table 3:** Range-constrained factoring ($n = 10, 12$) showing `msb_pref_2` quadrant pruning vs. the exact $K - 1$ floor inside `x_window` / `hyperbola_box`.
- **Figure 2:** Log-log scaling of $k = 1$ `floor_sum` (16–56 bits) showing `tested`, `pruned`, `direct_leaves / a^(1/3) -> 1.070`, and direct checks growing at $2^{4/3}$.

---

## Pre-Submission Checklist

- [ ] Literature audit confirming whether Theorem 1's exact orthogonal-subspace bound for full $M_n(X, Y, Z)$ in DNNF has appeared previously.
- [ ] Optional external CDCL d-DNNF compiler comparison (`c2d` / `dsharp` / `D4`) on $n = 6$ universal $M_n$ and $n = 10, 12$ `hyperbola_box` factoring.
- [ ] Optional controlled before/after benchmark of signed-CNF unary domain-intersection BCP in ModeNexus `fd.py`.
- [ ] Reproducibility scripts generating all tables and figures directly from `results/*.json`.
