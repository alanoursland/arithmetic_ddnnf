<!-- P1 Section 8. Budget: approximately 0.85 pages. -->

# 8. Discussion, Limitations, and Open Problems

## 8.1 Putting the Three Regimes Together

Viewed side by side, our theoretical and empirical results separate three distinct layers of difficulty in integer multiplication:

First, **universal decomposable compilation** of $M_n$ and $S_n$ is unconditionally exponential ($\Omega(2^n)$ wires via the Sidon/Minkowski wire injection, alongside sharp $2^{\lfloor 4n/3 \rfloor}$ and $2^{\lfloor 2n/3 \rfloor}$ operand-balanced rectangle bounds on the full unconditioned relations). Even without determinism, structuredness, or restrictions on auxiliary variables, a decomposable circuit cannot compress the bilinear coupling between $X$ and $Y$.

Second, **local logical propagation** on fixed-$a$ factoring splits sharply by bit direction. Low-bit conditioning executes exact 2-adic Hensel lifting via plain unit propagation, whereas high-bit conditioning stalls along $xy \approx A$—a carry-chain blindness that persists under MSB-first branching and under full signed-CNF domain-narrowing BCP. Inside a feasible hyperbola window, zero-auxiliary range comparators simplify residual clauses but leave plain DPLL propagation locked at the exact $K - 1$ ($\Theta(a^{1/2})$) decision floor.

Third, **piecewise-linear convex geometry** on the $k = 1$ odd lattice breaks the CNF floor cleanly to $\Theta(a^{1/3}\log a)$ curvature-model intervals and $\Theta(a^{1/3})$ terminal blocks, yet hits its own wall set by the curvature of $y = a/x$. Moving below $a^{1/3}$ requires leaving both variable-disjoint logical decomposition and affine lattice approximations for higher-order analytic or algebraic structure (such as batched polynomial evaluation, lattices, or factor bases).

## 8.2 Limitations and Direct Extensions

Each limitation of our controlled study points to a concrete next step:

1. **From DPLL to CDCL d-DNNF compilers:** ModeNexus is a pure-Python DPLL compiler without conflict-driven clause learning (CDCL). While Theorems 1 and 2 hold for *every* DNNF regardless of how it is built, the empirical $K - 1$ decision floor in Section 6 is measured under DPLL propagation. Benchmarking CDCL-based d-DNNF compilers (`c2d`, `dsharp`, `D4`) on $n = 6$ universal $M_n$ and $n = 10\text{--}16$ `hyperbola_box` instances will test whether learned conflict clauses soften the interior factoring floor.
2. **From $\Omega(2^n)$ versus $\Theta(4^n)$ toward closing the universal exponent gap:** Our unconditional wire lower bound for $M_n$ sits at $2^{n-3}$, while schoolbook Boolean and radix-$2^b$ FD compilation both scale as $\Theta(4^n)$. Testing alternative algebraic encodings—such as Chinese Remainder Theorem (CRT) or Karatsuba decompositions—and investigating whether the Sidon or rectangle lower bounds can be pushed past $2^n$ are direct next steps.
3. **From the full relation $M_n$ to a single product bit ($\mathrm{MULT}_{n-1,n}$):** Both Theorem 1 and Theorem 2 exploit access to all $2n$ output bits of $Z$. Proving an unconditional exponential lower bound for a single output bit in unstructured, non-deterministic DNNF remains open (and, by linear-time forgetting, would also imply a lower bound for $M_n$).
4. **From logical compilation to algebraic `#SAT` and tensor networks:** Our lower bounds constrain *materializing* a reusable decomposable circuit, not *computing* a single count. Measuring small-scale ($n = 2 \dots 5$) tensor-network contraction rank and treewidth on $M_n$ against compiled d-DNNF size will quantify the concrete gap between algebraic counting and logical compilation.
5. **From Lean-verified recurrence to runtime code and curvature theory:** Our Lean 4 library (`lean/ArithmeticDdnnf/`, core Lean 4.36.0, zero external dependencies) machine-checks Theorems 1 and 2 for arbitrary-fan-in `MultiDAG`s, the range-comparator equivalences, and the Euclidean `floor_sum` exclusion algorithm (`FloorSum.lean`, `OddLattice.lean`). The remaining runtime gap is only the hand-written Python transcription of `floorSumSigned` in `floor_sum.py` (covered by property tests), and the terminal-block constant $2^{-1/3}\Gamma(2/3)$ remains a continuous heuristic rather than a worst-case or average-case theorem.
