# Research Roadmap (Updated Baseline)

This document records the updated research roadmap for `arithmetic-ddnnf` at the conclusion of its initial experimental phase, building on the original plan in [research_plan.md](research_plan.md) and the empirical log in [empirical_findings.md](empirical_findings.md).

---

## 1. Current Research Status

| Research Direction | Status | Primary Artifacts |
|---|---|---|
| Arithmetic encoding & compilation baselines | **Complete** | [boolean.py](../src/arithmetic_ddnnf/encodings/boolean.py), [baseline_add_vs_mul.json](../results/baseline_add_vs_mul.json) |
| Exponential DNNF multiplication lower bound | **Proof audited**; independent review & novelty check remain | [multiplication_lower_bound.md](../theory/multiplication_lower_bound.md) |
| Partial conditioning & information complexity | **Substantial initial results** | [partial_z_curve.json](../results/partial_z_curve.json), [msb_order_control.json](../results/msb_order_control.json) |
| Finite-domain & alternative representations | **Initial experiments complete**; ModeNexus `fd.py` BCP gap identified | [fd_encodings.py](../src/arithmetic_ddnnf/encodings/fd_encodings.py), [fd_vs_boolean_mul.json](../results/fd_vs_boolean_mul.json), [fd_partial_z_factoring.json](../results/fd_partial_z_factoring.json) |
| Bounded divisor counting | **Implemented & benchmarked geometrically** (16–56 bits) | [floor_sum.py](../src/arithmetic_ddnnf/geometry/floor_sum.py), [geometry_scaling_optimized.json](../results/geometry_scaling_optimized.json) |
| Hybrid geometric & modular inference | **Initial experiments & scaling law complete** ($W(k) \propto \frac{1}{2}a^{1/3}2^{k/3}$) | [comparators.py](../src/arithmetic_ddnnf/encodings/comparators.py), [range_factoring.json](../results/range_factoring.json) |
| Algebraic counting techniques (recent `#SAT`) | **Largely unexplored** | — |
| Hybrid algebraic knowledge compilation | **Future research** | — |

The project is transitioning from its initial experimental phase into a second phase focused on **explanation, generalization, and hybrid representations**.

---

## 2. Four Anchor Findings from Phase 1

### 2.1 Representational Blowup Is Encoding-Independent (Consistent Cost Models Matter)
Universal ripple-carry addition (`interleaved`) compiles strictly linearly ($20n - 3$ nodes, $32n - 12$ edges). Universal multiplication remains $\Theta(4^n)$ across every tested Boolean and native finite-domain encoding at $n = 6$ ($4^n = 4{,}096$):

| Encoding / Compiler | Strategy | Nodes / $4^n$ | Edges / $4^n$ | Time |
|---|---|---:|---:|---:|
| Boolean (`compile_cnf`) | `interleaved` | 2.159 | 21.219 | 1.85s |
| FD binary (`compile_fd`) | `interleaved` | 2.159 | 21.219 | 1.62s |
| FD binary (`compile_fd`) | `dtree` | 2.127 | 23.879 | 1.90s |
| FD radix-4 ($L=3$) | `interleaved` | 1.404 | **28.314** | 3.70s |
| FD radix-8 ($L=2$) | `interleaved` | 1.153 | 14.340 | 2.09s |

The radix-4 result is especially instructive: packing 2 bits per variable reduces *node* count via 4-way fan-out compression while actually *increasing* edge complexity. Comparing representational languages requires tracking both nodes and edges (plus compile time).

### 2.2 Modular Information Is Dramatically More Accessible Than Geometric Information
At $n = 7$, fixing $k = 7$ of $14$ output bits on $71 \times 113 = 8{,}023$:

| Conditioning Schedule & Variable Order | Decisions | Compile Time | Circuit Nodes |
|---|---:|---:|---:|
| `lsb_first` (`interleaved_lsb`) | **63** | 0.14s | 468 |
| `msb_first` (`msb_operands`) | **1,961** | 3.35s | 543 |
| `msb_first` (`interleaved_lsb`) | **5,026** | 6.48s | 543 |

The $31\text{--}80\times$ gap in decisions—despite nearly identical compiled circuit sizes—highlights a broader principle: **the effectiveness of information depends on how well its mathematical structure aligns with the inference mechanism**, not merely on the number of fixed bits.

### 2.3 Logical vs. Mathematical Decomposition on Range-Constrained Factoring
On $n = 12$ ($2311 \times 3529 = 8{,}155{,}519$, window $X \in [1799, 2823]$ containing `513` odd candidates):
- **Range-constrained CNF (`hyperbola_box`, `msb_pref_3`):** `512` decisions (exact $K - 1$ binary-tree floor; zero interior pruning), **`7.72 s`**.
- **Certified $k = 1$ `floor_sum` geometric exclusion:** `107` intervals tested + `72` direct checks (`0.349 * oddX`), **`0.51 ms`** ($\approx 15{,}000\times$ faster on this benchmark).

Logical propagation prunes the exterior of the feasible box cleanly (e.g., `msb_pref_2` cutting `sym_break_X` to `915 = 916 - 1` decisions by refuting $X < 2^{n-2}$), but enumerates candidates inside the feasible hyperbola strip; geometric convexity eliminates entire interior intervals at once.

### 2.4 Certified $k = 1$ `floor_sum` Scaling & Poisson Curvature Agreement
Across balanced semiprimes from 36 to 56 bits (pure Python, `leaf_threshold=24`, `curvature_skip_threshold=8`):
- 56-bit semiprime ($99.8\text{M}$ odd candidates) factored in **`9.99 s`**, excluding `91.3%` of candidates.
- Direct checks grow by **`2.523×`** per $+4$ product bits (exact $2^{4/3} = 2.520\times$).
- Terminal direct-check blocks $D / a^{1/3}$ track the continuous Poisson curvature heuristic $2^{-1/3}\Gamma(2/3) \approx 1.0748$ (`1.0703` at `skip=8`, `1.0637` at `skip=0` on the 56-bit run). See [curvature_constant_audit.md](../theory/curvature_constant_audit.md) for the controlled cutoff and skip-guard sensitivity audit.

*(Epistemic note: the `-0.0066` shift from disabling the skip guard exceeds the original `0.0045` gap to `1.0748`, and terminal blocks are correlated deterministic intervals rather than independent Poisson draws; the data support approximate $a^{1/3}$ scaling and order-1 heuristic agreement, not a universal asymptotic constant.)*

---

## 3. The Emerging Scientific Framework: Three Forms of Decomposition

Phase 1 motivates distinguishing **three distinct forms of decomposition** in exact inference and counting:

| Form | Mechanism | Example | Behavior on $XY = Z$ |
|---|---|---|---|
| **Logical** | Independent variable sets | d-DNNF | Fails universally ($\Omega(2^{2n/3}/n)$); excels on addition ($20n - 3$) |
| **Geometric** | Certified exclusion of numerical regions | $k = 1$ `floor_sum` interval counting | Breaks $\Theta(a^{1/2})$ CNF floor to $\Theta(a^{1/3} \log a)$ on $XY = a$ |
| **Algebraic** | Linear/polynomial transformation & cancellation | Tensor contraction, interpolation | Can count without materializing a decomposable Boolean circuit |

**Guiding thesis:** *Rather than merely trying to make a Boolean compiler faster at arithmetic, the deeper objective is to understand—and eventually design—knowledge representations that can exploit arithmetic as arithmetic.*

---

## 4. Phase 2 Research Priorities

Rather than continuing to micro-optimize factorization, Phase 2 focuses on explanation, generalization, and hybrid representations:

1. **Generalize the DNNF lower-bound theorem:**
   - Test whether the orthogonal-subspace argument extends to squaring ($X^2 = Z$), modular multiplication ($XY \equiv Z \pmod M$), multivariate polynomial relations, and other arithmetic constraints.
   - Investigate whether algebraic interaction rank / bilinear rank predicts DNNF representation complexity, and whether the gap between $\Omega(2^{2n/3}/n)$ and $O(4^n)$ for $M_n$ can be narrowed.
2. **Develop a theory of partial conditioning:**
   - Derive upper and lower bounds on representation size and search complexity as a function of *which* output bits are fixed (formalizing the LSB/MSB asymmetry and the two-sided hyperbolic-strip law $2^{n-1}\ln(2^{2n}/A_{\text{mid}})$).
   - Compare ModeNexus against CDCL-based d-DNNF compilers (`c2d`, `dsharp`, `D4`) to separate plain-DPLL limits from clause-learning limits.
3. **Investigate mathematical & signed-CNF propagators:**
   - Upgrade ModeNexus's `_FDCompiler.bcp` (`fd.py:434`) from singleton-only propagation to signed-CNF unary domain-intersection propagation, and run a controlled before/after benchmark on `fd_partial_z_factoring.py`.
   - Explore whether certified geometric exclusion can act as a sound propagator without breaking component caching or reusable compilation.
4. **Study algebraic exact-counting algorithms (Milestone 7):**
   - Reproduce small-scale prototypes of algebraic decomposition, low-rank tensor contraction, and polynomial interpolation from recent subexponential `#SAT` research.
   - Directly compare tensor-network contraction rank against d-DNNF size on small $M_n$ ($n = 2 \dots 6$).
5. **Explore hybrid knowledge representations:**
   - Investigate whether mathematically defined subcircuits (e.g., geometric or algebraic oracles) can coexist inside a reusable circuit and support exact conditioned counting without full Boolean expansion.

---

## 5. Implications for ModeNexus

- **Immediate upstream win:** Upgrading `_FDCompiler.bcp` to intersect non-singleton unary domain restrictions benefits every multi-valued finite-domain ModeNexus application (diagnosis, planning, tracking), not just arithmetic.
- **Long-term architectural vision** *(research concept, not an implemented system)*:

```mermaid
flowchart LR
    T["Structured Theory\n(Logic + Arithmetic)"] --> D["Structure Dispatcher"]
    D --> L["Logical Subcircuits\n(d-DNNF / FD-d-DNNF)"]
    D --> G["Geometric Evaluators\n(Certified Interval / Floor-Sum)"]
    D --> A["Algebraic Evaluators\n(Tensor Contraction / Interpolation)"]
    L --> C["Compositional Exact Inference\n(Shared-Variable Conditioning & Counting)"]
    G --> C
    A --> C
```

The core theoretical challenge is **compositional semantics**: guaranteeing that exact counts, conditioning, and MPE remain sound when logical, geometric, and algebraic components interact through shared variables.

---

## 6. Publication Strategy

The accumulated and planned work naturally partitions into four potential papers:

| Paper | Working Scope | Maturity |
|---|---|---|
| **I** | Encoding-independent DNNF lower bounds for integer arithmetic | Proof audited; literature novelty check & generalizations next (see [papers/01/outline.md](../papers/01/outline.md)) |
| **II** | Information, partial conditioning, and arithmetic knowledge compilation | Strong empirical foundation; add CDCL comparison & formal conditioning bounds |
| **III** | Certified geometric divisor counting and curvature-based exclusion | Strong empirical & heuristic results (16–56b); formalize average-case Poisson analysis |
| **IV** | Beyond decomposability: hybrid algebraic knowledge compilation | Longer-term Phase 2/3 research ambition |

---

## 7. Methodological & Epistemic Guardrails

- **No asymptotic claims from finite scaling alone:** Empirical fits over $n \le 56$ illustrate behavior and test theoretical models; they do not prove asymptotic bounds.
- **Model-dependent optimality:** Claims such as $k = 1$ odd-lattice optimality ($W(k) \propto \frac{1}{2}a^{1/3}2^{k/3}$) and wheel scaling ($\phi(m)/m^{2/3}$) are explicitly scoped to the tangent/secant curvature-sliver work model.
- **Independent verification before publication:** Theorem 1's proof, novelty relative to prior knowledge-compilation / communication-complexity literature, and all benchmark scripts require independent review before formal submission.
