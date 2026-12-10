# Paper 01 Outline

**Proposed Title:**  
**On the Knowledge-Compilation Complexity of Integer Multiplication: Exponential DNNF Lower Bounds, Propagation Asymmetries, and Geometric Exclusion**

---

## Abstract (Sketch)

Knowledge compilation into deterministic decomposable negation normal form (d-DNNF) enables tractable exact model counting, conditioning, and enumeration on a single reusable representation—raising the question of how integer arithmetic behaves under compilation, where multiplication ($XY = Z$) and factorization ($XY = a$) become symmetric conditioning queries on the same relation. We trace how integer multiplication behaves as the output $Z$ is progressively pinned down, moving from unconditioned universal compilation ($XY = Z$), through partial output conditioning, to fixed-target factorization ($XY = a$).

First, we prove unconditional exponential wire lower bounds on *arbitrary* (unstructured, non-deterministic) DNNF representations of universal $n$-bit integer multiplication ($M_n : XY = Z$) and unsigned squaring ($S_n : X^2 = Z$), independent of auxiliary variables and encoding choice, via two complementary methods: (i) a direct wire-injection bridge to Jukna's Sidon-set theorem (2017) paired with a mod-4 inverse restriction for $M_n$, yielding $|E(C)| \ge 2^{n-3} = \Omega(2^n)$ for $M_n$ ($n \ge 3$) and $|E(C)| \ge 2^n = \Omega(2^n)$ for $S_n$ ($n \ge 1$); and (ii) an elementary integer-determinant rectangle bound on the full unconditioned relations via trace-local smoothness on $U$-essential certificates (eliminating global smoothing overhead), yielding sharp per-rectangle limits ($2^{\lfloor 4n/3 \rfloor}$ and $2^{\lfloor 2n/3 \rfloor}$) and explicit $\Omega(2^{2n/3})$ / $\Omega(2^{n/3})$ bounds for all $n \ge 1, 2$. Both proof families are machine-checked end-to-end in core Lean 4 without external libraries. Second, using parsimonious Boolean and native finite-domain (FD) encodings in ModeNexus, we contrast strictly linear ripple-carry addition ($20n - 3$ nodes) against universal schoolbook multiplication ($\approx 2.0 \cdot 4^n$ nodes) and show that radix-$2^b$ FD packing compresses fan-out without achieving sub-$4^n$ edge sharing. Third, sweeping $k = 0 \dots 2n$ fixed output bits reveals a sharp LSB–MSB asymmetry: LSB conditioning induces exact Hensel lifting via plain unit propagation ($2^{n-1} - 1$ decisions at $k = n$), whereas MSB conditioning suffers a $24\text{--}80\times$ search–representation gap driven by carry-chain blindness; two-sided conditioning minimizes model count according to the hyperbolic-strip law $2^{n-1} \ln(2^{2n}/A_{\text{mid}})$. Fourth, on instance-specific compilation ($n = 10, 12$) with zero-auxiliary range comparators, plain CNF propagation requires nearly one branching decision per odd candidate ($0.982\text{--}0.998\,K$). Finally, we show analytically why deeper Hensel branching hurts geometric exclusion ($W(k) \propto \frac{1}{2} a^{1/3} 2^{k/3}$), and demonstrate a certified $k = 1$ odd-lattice `floor_sum` branch-and-bound filter that breaks the CNF floor cleanly, scaling to 56-bit semiprimes in pure Python with terminal-block counts tracking the continuous Poisson curvature heuristic $2^{-1/3}\Gamma(2/3)\,a^{1/3} \approx 1.075\,a^{1/3}$ (while documenting discrete-cutoff and curvature-skip sensitivity in a controlled audit).

---

## Core Contributions

1. **Unconditional $\Omega(2^n)$ & Sharp Rectangle DNNF Lower Bounds for Multiplication & Squaring:** End-to-end Lean-verified proofs of $|E(C)| \ge 2^{n-3}$ ($M_n, n \ge 3$) and $|E(C)| \ge 2^n$ ($S_n, n \ge 1$) via a DNNF-to-Minkowski wire injection + Jukna's Sidon theorem + mod-4 inverse restriction, complemented by sharp operand-balanced rectangle bounds ($2^{\lfloor 4n/3 \rfloor}$ and $2^{\lfloor 2n/3 \rfloor}$, yielding $\Omega(2^{2n/3})$ and $\Omega(2^{n/3})$ for all $n \ge 1, 2$) and exhaustive biclique sharpness checks.
2. **Controlled Empirical Separation of Representation vs. Search:** Parsimonious Boolean and radix-$2^b$ FD compilation benchmarks distinguishing universal compilation ($XY = Z$), partial output conditioning, and instance-specific factoring ($XY = a$), exposing both the $2^{2n/3}$ vs. $4^n$ gap and a concrete singleton-BCP bottleneck in native FD compilation (`fd.py`).
3. **Quantitative Analysis of Two-Sided Conditioning & Propagation Barriers:** Exact characterization of LSB Hensel lifting, the MSB carry-chain blindness gap (controlled for branching order), the hyperbolic-strip model-count law for two-sided conditioning, and the exact $K - 1$ decision floor inside range-constrained hyperbola boxes.
4. **Hensel–Geometry Tradeoff & Certified $k = 1$ `floor_sum` Exclusion:** Proof that $k = 1$ (odd lattice) uniquely minimizes work ($W(k) \propto \frac{1}{2} a^{1/3} 2^{k/3}$) and lies within $4\%$ of the global wheel optimum ($\phi(m)/m^{2/3}$), backed by an exact integer `floor_sum` implementation validated up to 56-bit semiprimes against the Poisson curvature integral.

---

## Section-by-Section Outline

### 1. Introduction
- **Reversible arithmetic via knowledge compilation:** Compiling $M_n(X, Y, Z)$ once supports multiplication, division, factoring, prefix divisor counting, and bounded divisor counting via conditioning.
- **Counting vs. compiling:** Motivated by recent advances in exact model counting and algebraic/tensor-network `#SAT`, we examine the fundamental separation between *computing a count* and *materializing a reusable decomposable circuit*.
- **Roadmap & output-conditioning progression (Table 1):**
  1. Unconditioned ($XY = Z$, $X^2 = Z$; §§3–4): $\Omega(2^n)$ proven wire floor, sharp $2^{\lfloor 4n/3 \rfloor}$ rectangle bound, $\Theta(4^n)$ empirical DPLL nodes.
  2. Partially conditioned ($k$ bits of $Z$ fixed; §5): Exact LSB Hensel lifting vs. $24\text{--}80\times$ MSB carry-chain blowup.
  3. Fixed target, local propagation ($XY = a$; §6): $\Theta(a^{1/2})$ ($K - 1$) floor inside feasible hyperbola windows.
  4. Fixed target, lattice geometry ($XY = a$; §7): Certified $k = 1$ odd-lattice `floor_sum` exclusion at $\Theta(a^{1/3} \log a)$ intervals / $\Theta(a^{1/3})$ terminal blocks.

### 2. Preliminaries and Experimental Methodology
- **DNNF, d-DNNF, smoothness, and size conventions:** Explicit distinction between edge size $|E(C)|$ and unbounded-fan-in node size $|V(C)|$.
- **Parsimonious encodings & exact-`int` counting:** Why exact counting requires parsimony (1-to-1 extension to auxiliaries) and arbitrary-precision integer evaluation (`exact_conditioned_count`) rather than IEEE-754 float WMC.
- **Output-conditioning progression:** Unconditioned ($XY = Z$), partially conditioned (subset of $Z$ fixed), and fixed-target ($XY = a$).
- **Experimental platform:** ModeNexus (`0.2.0`) Boolean (`compile_cnf`) and native finite-domain (`compile_fd`) compilers with cooperative `CompileControl` budgets (recording timeouts as data).

### 3. Exponential DNNF Lower Bounds for Universal Multiplication and Squaring
*(Sources: `theory/essential_certificates_lower_bound.md`, `theory/multiplication_lower_bound.md`)*
- **Main Theorems:**
  - *Multiplication ($M_n$, $n \ge 1$):* $|E(C)| \ge \frac{(2^n - 1)^2}{2 \cdot 2^{\lfloor 4n/3 \rfloor}} = \Omega(2^{2n/3})$ for any DNNF $C$ with $\exists W.\, C \equiv M_n$.
  - *Squaring ($S_n$, $n \ge 2$):* $|E(C)| \ge \frac{2^n}{2 \cdot 2^{\lfloor 2n/3 \rfloor}} = \Omega(2^{n/3})$ for any DNNF $C$ with $\exists W.\, C \equiv S_n$.
- **Proof structure:**
  - *Essential coordinates:* Every proof tree of a $U$-essential assignment mentions all of $U$ ($S = \{XY = Z, X > 0, Y > 0\}$ for multiplication; all $2^n$ models for squaring).
  - *Trace-local smoothness (no global smoothing):* Existential forgetting + binarization yields $D$ with $|V(D)| \le 2|E(C)|$. Decomposability of $\land$-ancestors forces $U_T(g) = \mathrm{Var}(D_g) \cap U$ along every $U$-essential proof tree $T$, eliminating the $1/n$ smoothing factor.
  - *Shared-DAG weighted balanced-rectangle cover:* Nonempty operand scope forbids balanced gates from repeating in a proof tree, giving $\le 2|E(C)|$ rectangles covering $S$.
  - *Integer-determinant & cross-term bounds:* Alternating sum yields $\Delta x_A \Delta y_B + \Delta y_A \Delta x_B = 0$, where a single integer determinant forces either one side to be constant or one operand ($X$ or $Y$) to determine the other on both sides ($|R| \le 2^{\lfloor 4n/3 \rfloor}$); for squaring, $2 \Delta x_A \Delta x_B = 0$ gives $|R| \le 2^{\lfloor 2n/3 \rfloor}$.
  - *Machine-checked end-to-end & sharpness:* The arbitrary-fan-in wire lower bounds, binarization (`|V(D)| ≤ 2|E(C)|`), rectangle lemmas, and trace-local smoothness are mechanized end-to-end in core Lean 4 (`lean/ArithmeticDdnnf/`, zero external dependencies); exhaustive biclique checks confirm exact attainment ($16 = 2^{4\cdot 3/3}$ for $M_3$; $2, 4, 4, 8$ for $S_2 \dots S_5$).
- **Relation to prior work:** Specialization of Bova–Capelli–Mengel–Slivovsky (IJCAI/JAIR 2016); contrast with single-middle-bit branching-program lower bounds (Bryant 1991; Bollig, Woelfel, Sauerhoff 2000–2006).

### 4. Universal Compilation: Addition vs. Multiplication and Finite-Domain Encodings
*(Sources: `results/baseline_add_vs_mul.json`, `results/fd_vs_boolean_mul.json`)*
- **Addition control case:** Ripple-carry addition under `interleaved` order compiles to exactly $20n - 3$ nodes and $32n - 12$ edges ($n = 2 \dots 8$).
- **Schoolbook multiplication scaling:** `nodes / 4^n` converges from $3.50 \to 2.09$ ($n = 2 \dots 6$) as the $2|V \sqcup W| = \Theta(n^2)$ shared literal-leaf overhead amortized over $4^n$ vanishes; `interleaved` is $4.3\times$ faster than `minfill` at $n = 6$ because mid-tree caching gets almost no hits regardless of order.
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
  - Inside `x_window` and coupled `hyperbola_box` ($X \in [l, r] \land Y \in [\lceil a/r \rceil, \lfloor a/l \rfloor]$), wall time drops $2.3\times$ (`17.74s -> 7.72s`) via cheaper residual clauses, **but decisions remain at $K - 2$ to $K - 1$ (`0.982–0.998 K`, e.g., `511–512` for `513` odd candidates)**—confirming virtually no interior pruning by plain CNF BCP.
  - Branching on $Y$ MSBs (`msb_pref_3_xy`) nearly doubles decisions by breaking Hensel lifting.

### 7. Certified Lattice-Interval Propagation for Bounded Divisor Compilation
*(Sources: `results/hybrid_floorsum_ddnnf.json`, `results/geometry_vs_cnf_factoring.json`, `results/geometry_scaling_optimized.json`)*
- **Hensel-depth scaling law:** Derivation of $W(k) \propto 2^{k-1}(a / 2^{2k})^{1/3} = \frac{1}{2} a^{1/3} 2^{k/3}$, proving $k = 1$ (odd lattice) is uniquely optimal within the curvature cost model while deeper Hensel branching ($k \ge 2$) interpolates back toward $O(a^{1/2})$.
- **Wheel optimality:** Multiplicative factor $\phi(m)/m^{2/3}$ shows $m = 2$ ($0.630$) captures nearly all wheel gains ($m = 6$ adds only $3.8\%$; primes $p \ge 5$ hurt).
- **Exact $k = 1$ `floor_sum` certified exclusion:** Writing $f(t) = -\frac{1}{2} + \frac{a}{4t+2}$ and $g(t) = -\frac{1}{2} + \frac{a-2}{4t+2}$ exposes strip width $\frac{1}{2t+1}$ and $f''(t) = \frac{32a}{(4t+2)^3}$, with parity guaranteeing that $(4t+2) \mid (a - 2t - 1) \iff (2t+1) \mid a$ for odd $a$. The secant upper bound and midpoint-tangent lower bound reduce by cross-multiplication to the one-line integer identities $a(d - d_0)(d_1 - d) \ge 0$ and $(a - 2)(d - d_m)^2 \ge 0$ (machine-checked in `lean/ArithmeticDdnnf/OddLattice.lean`). Soundness is cleanly separated: pruning fires only on $B = 0$, and divisors are claimed only at leaves via `a % d`.
- **Hybrid d-DNNF compilation via certified dyadic MSB clauses ($n = 10, 12, 14, 16$):** Emitting zero-auxiliary dyadic MSB blocking clauses wherever $B(t_0, t_1) = 0$ cuts DPLL decisions inside ModeNexus from `113 -> 17` ($n = 10$ semiprime), `512 -> 28` ($18.3\times$, $n = 12$ semiprime), and `493 -> 54` ($9.1\times$, $n = 12$ composite with 8 bounded factorizations)—preserving structurally identical compiled d-DNNFs under matched variable order (`301`, `433`, and `837` nodes)—and compiles $n = 14$ (`54` decisions, `0.86s`) and $n = 16$ (`144` decisions, `0.020 × oddX`, $50\times$ below $K$, `3.01s`) where plain CNF times out at `>20s`.
- **Standalone scaling vs. same-language trial division (16-bit to 60-bit semiprimes; see also Appendix B.5):**
  - Unexcluded fraction `direct / oddX` drops cleanly by `1.58×` per $+4$ product bits (`0.762 -> 0.525 -> 0.343 -> 0.217 -> 0.138 -> 0.087` across 36–56 bits), matching the theoretical $2^{2/3} = 1.587\times$ ($1 - O(a^{-1/6})$) exclusion asymptote.
  - Exact tree decomposition: `pruned` carries the $\Theta(a^{1/3} \log a)$ factor; terminal direct-check blocks $D = T + S - 2P + 1$ track $\Theta(a^{1/3})$ near the continuous Poisson curvature heuristic $2^{-1/3}\Gamma(2/3) \approx 1.0748$ (`1.0703` at `skip=8`, `1.0637` at `skip=0` on the 56-bit instance), with controlled sensitivity sweeps showing both discrete-cutoff and skip-guard shifts.
  - Curvature skip guard (`curvature_skip_threshold=8`) + raised leaf cutoff (`leaf_threshold=24`) yields `2.523×` direct-check growth per $+4$ bits (vs. $2^{4/3} = 2.520\times$) and factors a 56-bit semiprime (99.8M odd candidates) in `9.99s` baseline, `6.49s` after pure-Python `/2`-cancellation + `divmod` micro-optimizations (with bit-identical tree counters), and `4.65s` at `L = 192` via the `floor_sum`/direct-check margin tuning law.

### 8. Discussion, Limitations, and Open Problems
- **Compiling a reusable circuit vs. answering a single query:** Reconciling the unconditional $\Omega(2^n)$ DNNF wire lower bound with $O(n^2)$ forward evaluation, algebraic/tensor-network `#SAT`, and $\Theta(a^{1/3}\log a)$ certified geometric UNSAT propagation (`B(t_0, t_1) = 0`).
- **Limitations & open problems:**
  1. DPLL vs. CDCL d-DNNF compilers (`c2d`, `dsharp`, `D4`) on universal $M_6$ and `hyperbola_box` factoring.
  2. Closing the universal multiplication DNNF gap between $\Omega(2^n)$ and $O(4^n)$ (e.g., CRT/modular or Karatsuba-based encodings, or tighter lower bounds).
  3. Single product bit ($\mathrm{MULT}_{i,n}$) in unstructured, non-deterministic DNNF.
  4. Small-scale tensor-network contraction rank/treewidth vs. d-DNNF size on $M_n$.
  5. Verified Python runtime transcription of `floorSumSigned` and rigorous worst-/average-case bounds for the terminal-block curvature constant.

### 9. Conclusion
- Synthesis along the free-$Z$ to fixed-$Z$ progression and unifying takeaway: variable-disjoint rectangles ($\Omega(2^n)$), local clause propagation ($\Theta(a^{1/2})$), and affine lattice floor sums ($\Theta(a^{1/3}\log a)$) each hit sharp, Lean-verified barriers against the bilinear coupling of $XY = Z$.

### Back-Matter (`10_llm_usage_statement.md`)
- Unnumbered `# LLM Usage Statement` placed after Section 9 and before References.

### Appendix A (`11_appendix_lean.md`)
- Module inventory (`Table A.1`, `7,021` lines, zero external dependencies), verbatim core circuit/arithmetic definitions (`MultiDAG`, `wireCount`, `IsDecomposable`, `bitsVal`, `isSquaring`, `isMul`, `LeClauses`, `GeClauses`, `floorSumNat`, `floorSumSigned`, `certifiedOddDivisorUpperBound`), and verbatim top-level mechanized `theorem` signatures.

### Appendix B (`12_appendix_data.md`)
- Extended empirical sweeps backing Sections 3, 5, and 7: exhaustive rectangle sharpness (`Table B.1`), $n = 6, 8$ partial-$Z$ conditioning (`Table B.2`), MSB branching-order controls (`Table B.3`), before/after signed-CNF FD compilation (`Table B.4`), and 16–44-bit unguarded `floor_sum` scaling + 48/56-bit curvature-constant sensitivity (`Tables B.5a–B.5b`).

---

## Tables & Planned Figures

- **Table 1 (§1):** Four-stage progression of output-conditioning settings, reasoning mechanisms, and scaling barriers across Sections 3–7.
- **Table 2 (§4.1):** Universal addition vs. multiplication scaling ($n = 2 \dots 8$), including `nodes / 4^n` convergence.
- **Table 3 (§4.2):** `bool_cnf` vs. `fd_bin` vs. `fd_radix4` vs. `fd_radix8` at $n = 6$ (`nodes/4^n`, `edges/4^n`, time, decisions).
- **Table 4 (§5):** Partial-$Z$ conditioning sweep at $n = 7$ ($k = 2 \dots 14$) comparing LSB-first, MSB-first, and two-sided schedules *(optional Figure 1 plot)*.
- **Table 5 (§6.2):** Range-constrained factoring ($n = 10, 12$) showing `msb_pref_2` quadrant pruning vs. the near-$K$ ($0.982\text{--}0.998\,K$) barrier inside `x_window` / `hyperbola_box`.
- **Table 6 (§7.3):** Plain CNF vs. `floor_sum`-augmented hybrid d-DNNF compilation across $n = 10, 12, 14, 16$ `hyperbola_box` semiprimes and an $n = 12$ composite with 8 bounded factorizations.
- **Table 7 (§7.4):** Guarded $k = 1$ `floor_sum` standalone scaling vs. same-language Python trial division across 36–56 product bits (`tested / a^(1/3)`, `direct / oddX`, $D / a^{1/3}$, time) *(with Figure 2)*.

---

## Pre-Submission Checklist

- [x] Literature novelty audit completed across three adversarial passes (integrated into Sections 3 and 7: Jukna 2017, Bova et al. 2016, Bollig 2008/2011, Sauerhoff–Woelfel 2003, Hiary 2016).
- [ ] Optional external CDCL d-DNNF compiler comparison (`c2d` / `dsharp` / `D4`) on $n = 6$ universal $M_n$ and $n = 10, 12$ `hyperbola_box` factoring.
- [ ] Optional controlled before/after benchmark of signed-CNF unary domain-intersection BCP in ModeNexus `fd.py`.
- [ ] Reproducibility scripts generating all tables and figures directly from `results/*.json`.
