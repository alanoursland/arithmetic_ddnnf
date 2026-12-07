# Section 8: Discussion, Limitations, and Open Problems

*(Draft sketch for Paper 01.)*

---

## 8.1 Counting vs. Compiling: Putting the Three Regimes Together

- **Synthesis:** Our results separate three distinct ways of attacking integer multiplication and factorization:
  1. **Universal decomposable compilation ($M_n$ in DNNF):** Unconditionally exponential ($\Omega(2^n)$ wires for both $M_n$ and $S_n$ via the Sidon/Minkowski wire injection, alongside sharp $2^{\lfloor 4n/3 \rfloor}$ and $2^{\lfloor 2n/3 \rfloor}$ operand-balanced rectangle bounds for the full unconditioned relations).
  2. **Local logical propagation ($XY = a$ in CNF/FD DPLL):** Suffers both LSB–MSB carry-chain asymmetry (persisting even under signed-CNF domain-narrowing BCP) and a hard $K - 1$ decision floor inside any feasible hyperbola window.
  3. **Global piecewise-linear convex geometry ($k = 1$ `floor_sum`):** Breaks the $\Theta(a^{1/2})$ floor cleanly to $\Theta(a^{1/3} \log a)$ intervals / $\Theta(a^{1/3})$ terminal blocks—still exponential in bit-length $n$, because piecewise-linear approximation cannot beat the curvature of $y = a/x$.
- **Broader lesson:** Beating $O(a^{1/3})$ in divisor counting or factoring requires moving beyond both variable-disjoint logical decomposition and piecewise-linear geometry—into higher-order analytic number theory (e.g., exponential sums / Diophantine approximation) or algebraic structure (factor bases, sieves, algebraic number fields).

## 8.2 Limitations and Epistemic Scope

- **Compiler architecture (DPLL vs. CDCL):** ModeNexus's pure-Python compiler is a DPLL-based d-DNNF compiler without clause learning (CDCL). While our universal lower bounds (Theorems 1–2) apply to *every* DNNF regardless of how it is constructed, the empirical $K - 1$ factoring floor in Section 6 could potentially be softened by CDCL conflict clauses or algebraic preprocessing. Evaluating CDCL-based d-DNNF compilers (`c2d`, `dsharp`, `D4`) on $n = 6$ universal $M_n$ and $n = 10, 12$ `hyperbola_box` instances is an explicit next step.
- **Lean 4 mechanization scope:** Our Lean 4 artifact (`lean/ArithmeticDdnnf/`, core Lean 4.36.0, zero Mathlib) now machine-checks all three theoretical pillars end-to-end: arbitrary-fan-in DNNF wire lower bounds (`MultiDAG.lean`), zero-auxiliary range comparators (`Comparators.lean`), and the Euclidean `floor_sum` odd-lattice certified exclusion algorithm (`FloorSum.lean`, `OddLattice.lean`). The remaining bridge to runtime execution is only the Python translation of the verified `floorSumSigned` recurrence in `floor_sum.py` (covered by property tests).
- **Empirical scaling scope:** All ModeNexus experiments cover $n \le 12$, and the `floor_sum` scaling sweeps cover balanced semiprimes up to 56 bits; the Poisson curvature constant $2^{-1/3}\Gamma(2/3)$ is treated strictly as a continuous heuristic rather than an asymptotic theorem.

## 8.3 Open Problems and Future Directions

1. **Closing the universal multiplication DNNF gap ($\Omega(2^n)$ vs. $O(4^n)$):** Can alternative encodings (e.g., CRT/modular multiplication or Karatsuba/Toom-Cook decompositions) compile $M_n$ into strictly sub-$4^n$ d-DNNFs, or can the lower bound be tightened beyond $2^n$ (toward $4^n$)?
2. **General-DNNF complexity of a single product bit ($\mathrm{MULT}_{n-1,n}$):** Our theorems bound the full graphs $M_n$ and $S_n$; proving an unconditional exponential general-DNNF lower bound for a single output bit (which would also imply $M_n$ via existential forgetting) remains open.
3. **CDCL d-DNNF comparison on `hyperbola_box`:** Test whether modern CDCL compilers (`c2d`, `dsharp`, `D4`) break the $K - 1$ decision floor inside the feasible hyperbola strip at $n = 10\text{--}16$.
4. **Algebraic / tensor-network `#SAT` vs. d-DNNF on $M_n$:** Quantify small-scale ($n = 2 \dots 5$) tensor-network contraction rank / treewidth on $M_n$ and compare against compiled d-DNNF size to measure the exact separation between *algebraic counting* and *logical compilation*.
