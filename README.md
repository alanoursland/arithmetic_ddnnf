# Decomposable Circuit Complexity of Integer Multiplication (`arithmetic-ddnnf`)

Code, benchmark logs, Lean 4 formalization, and manuscript sources for the paper **[Decomposable Circuit Complexity of Integer Multiplication](papers/01/main.pdf)** by Alan Oursland (December 2026).

Built on top of [ModeNexus](https://github.com/alanoursland/modenexus) ([PyPI](https://pypi.org/project/modenexus/)) and mechanized in core [Lean 4](https://lean-lang.org/) (`v4.36.0`, zero external dependencies).

---

## Overview & Key Results

Compiling the unsigned $n$-bit multiplication relation $M_n(X, Y, Z) \iff XY = Z$ into deterministic decomposable negation normal form (d-DNNF) turns forward multiplication, division, factoring ($XY = a$), and bounded divisor counting ($l \le X \le r$) into linear-time conditioning and counting queries on one reusable circuit. This repository traces $M_n$ from unconditioned universal compilation ($XY = Z$) through partial output conditioning to fixed-target factorization ($XY = a$):

1. **Unconditional exponential DNNF wire lower bounds (Lean 4.36.0):**
   - **Theorem 1 (Sidon wire injection & mod-4 inverse restriction):** Any arbitrary-fan-in, unstructured, non-deterministic DNNF with arbitrary auxiliary variables requires at least $2^n$ wires for $n$-bit squaring $S_n$ ($n \ge 1$) and at least $2^{n-3}$ wires for $n$-bit multiplication $M_n$ ($n \ge 3$).
   - **Theorem 2 (Sharp operand-balanced rectangle bounds):** Every operand-balanced monochromatic rectangle of full unconditioned $M_n$ ($n \ge 1$) and $S_n$ ($n \ge 2$) has size at most $2^{\lfloor 4n/3 \rfloor}$ and $2^{\lfloor 2n/3 \rfloor}$ (attained at every admissible width), yielding $\Omega(2^{2n/3})$ and $\Omega(2^{n/3})$ wire bounds without global smoothing, paired with an explicit $O(4^n)$-wire structured d-DNNF upper bound.
2. **Controlled Boolean and radix-$2^b$ d-DNNF compilation benchmarks:**
   - Linear ripple-carry addition ($20n - 3$ nodes, $32n - 12$ edges) versus universal Boolean schoolbook multiplication ($2.09\text{--}3.50 \times 4^n$ nodes across $n = 2\text{--}6$, and $1.15\text{--}1.56 \times 4^n$ under radix-$2^b$ finite-domain limbs at $n = 6$).
   - A $31\times\text{--}80\times$ LSB–MSB carry-chain propagation gap ($n = 6\text{--}7$, remaining $31\times$ under matched MSB-first branching) that persists under signed-CNF domain-narrowing propagation.
   - Zero-auxiliary MSB-arc-consistent range comparators ($l \le X \le r$) that prune macro-scale underflow quadrants while leaving interior CNF search at $0.982\text{--}0.998\,K$ branching decisions across $K$ odd candidates.
3. **Certified $k = 1$ odd-lattice `floor_sum` interval propagation:**
   - A Lean-verified $O(\log a)$ two-`floor_sum` divisor-exclusion certificate ($B(t_0, t_1) = 0$) derived from a Hensel-depth curvature cost model ($W(k) \propto \frac{1}{2}a^{1/3}2^{k/3}$) that singles out the odd lattice ($k = 1$).
   - Coupling zero-auxiliary dyadic MSB blocking clauses directly to the d-DNNF compiler cuts branching decisions from `512` to `28` ($18.3\times$) on an $n = 12$ semiprime and from `493` to `54` ($9.1\times$) on an $n = 12$ composite with 8 bounded factorizations (preserving compiled circuits up to DAG isomorphism), compiles $n = 16$ in `144` decisions ($50\times$ below $K$) where plain CNF times out, and prunes $91.3\%$ of odd candidates on 56-bit semiprimes standalone.

---

## Repository Layout

```text
arithmetic_ddnnf/
├── lean/                       # Dependency-free Lean 4.36.0 formalization (7,021 lines, 0 sorrys)
│   ├── lean-toolchain          # leanprover/lean4:v4.36.0
│   ├── lakefile.toml           # Zero external dependencies
│   ├── ArithmeticDdnnf.lean    # Root import module
│   └── ArithmeticDdnnf/
│       ├── MultiDAG.lean       # Arbitrary-fan-in NNF DAGs, wireCount, IsDecomposable, Theorem 2
│       ├── DNNF.lean           # Binary DNNFs, existential forgetting, trace-local balanced covers
│       ├── RectangleBounds.lean# Alternating-sum orthogonality & integer-determinant bounds
│       ├── LowerBound.lean     # Bit-slice decoding (bitsVal, isMul, isSquaring) & binary bounds
│       ├── SidonLowerBound.lean# In-place conditioning, wire injection, mod-4 Sidon lemma, Theorem 1
│       ├── Comparators.lean    # Exactness of zero-auxiliary MSB range comparators (le/ge_clauses_iff)
│       ├── OddLattice.lean     # Parity-rescued odd-divisor indicator & secant/tangent bounds
│       └── FloorSum.lean       # Euclidean floor_sum reflection & certifiedOddDivisorUpperBound_sound
├── src/arithmetic_ddnnf/       # Python package
│   ├── encodings/              # Parsimonious Boolean, radix-2^b FD, and zero-auxiliary range encoders
│   ├── compilers/              # ModeNexus Boolean & finite-domain d-DNNF compiler adapters
│   ├── counting/               # Exact arbitrary-precision integer model counting & brute-force oracles
│   └── geometry/               # Pure-integer k=1 floor_sum exclusion & dyadic MSB clause generator
├── tests/                      # Unit & property tests (parsimony, comparators, counting, floor_sum)
├── experiments/                # Reproducible benchmark scripts for Sections 3–7 and Appendix B
├── results/                    # Recorded JSON outputs from experiments/
├── papers/01/                  # Paper PDF (main.pdf), modular LaTeX sources (main.tex), and figures
├── theory/                     # Working mathematical derivation notes
└── notes/                      # Exploratory research notes
```

---

## Verifying the Lean 4 Formalization

Requires [Lean 4](https://lean-lang.org/lean4/doc/setup.html) (`elan` automatically selects `leanprover/lean4:v4.36.0` from `lean/lean-toolchain`). No external packages or network downloads are required beyond the Lean toolchain itself:

```bash
cd lean
lake build
```

All theorems check with zero `sorry`s and depend solely on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`). See Appendix A of [`papers/01/main.pdf`](papers/01/main.pdf) for the full trusted specification boundary and top-level theorem signatures.

---

## Python Setup, Tests, and Benchmarks

Requires Python 3.11+ and `modenexus>=0.3.0`.

### 1. Create and activate a virtual environment

**Linux / macOS:**

```bash
python3 -m venv .venv
source .venv/bin/activate
```

**Windows (PowerShell):**

```powershell
python -m venv .venv
.\.venv\Scripts\Activate.ps1
```

### 2. Install package and test dependencies

```bash
python -m pip install --upgrade pip
pip install "modenexus>=0.3.0" pytest
pip install -e .
```

### 3. Run the automated test suite

```bash
pytest
```

### 4. Reproduce paper experiments and figures

Each benchmark script writes deterministic JSON metrics into `results/`:

| Paper Section / Table | Experiment Script | Recorded Output |
|---|---|---|
| §3.4 & Table B.1 (Rectangle sharpness) | `experiments/rectangle_audit.py` | `results/rectangle_audit.json` |
| §4.1 & Table 2 (Addition vs. multiplication) | `experiments/baseline_add_vs_mul.py` | `results/baseline_add_vs_mul.json` |
| §4.2 & Table 3 (Boolean vs. radix-$2^b$ FD) | `experiments/fd_vs_boolean_mul.py` | `results/fd_vs_boolean_mul.json` |
| §§5.1–5.3, Table 4, Fig. 1, Table B.2 | `experiments/partial_z_curve.py` | `results/partial_z_curve.json` |
| §5.3 & Table B.3 (MSB branching-order control) | `experiments/msb_order_control.py` | `results/msb_order_control.json` |
| §5.4 & Table B.4 (Signed-CNF FD propagation) | `experiments/fd_partial_z_factoring.py` | `results/fd_partial_z_factoring.json` |
| §6.2 & Table 5 (Zero-auxiliary range factoring) | `experiments/range_factoring.py` | `results/range_factoring.json` |
| §7.3 & Table 6 (Hybrid `floor_sum` + d-DNNF) | `experiments/hybrid_floorsum_ddnnf.py` | `results/hybrid_floorsum_ddnnf.json` |
| §7.4, Table 7, Fig. 2, Table B.5a | `experiments/geometry_scaling_optimized.py`, `experiments/geometry_vs_cnf_factoring.py` | `results/geometry_scaling_optimized.json`, `results/geometry_vs_cnf_factoring.json` |
| Appendix B.5 & Table B.5b (Curvature audit) | `experiments/curvature_constant_audit.py` | `results/curvature_constant_audit.json` |

To regenerate the vector plots in `papers/01/figures/`:

```bash
python papers/01/figures/generate_figures.py
python papers/01/figures/svg_to_pdf.py
```

---

## Citation

```bibtex
@misc{oursland2026multiplication,
  author = {Alan Oursland},
  title  = {Decomposable Circuit Complexity of Integer Multiplication},
  year   = {2026},
  url    = {https://github.com/alanoursland/arithmetic_ddnnf}
}
```
