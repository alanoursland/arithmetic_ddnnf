# ModeNexus (`0.2.0`) Technical Reference

This note documents the capabilities, internal architecture, APIs, and limitations of `modenexus==0.2.0` as inspected in the installed package (`.venv/Lib/site-packages/modenexus/`), with specific emphasis on how it supports the `arithmetic-ddnnf` research plan.

- **Repository:** https://github.com/alanoursland/modenexus
- **PyPI:** https://pypi.org/project/modenexus/
- **Core dependency footprint:** Pure Python (`>=3.10`), zero required runtime dependencies. Optional extras: `torch>=2.0` (`modenexus[torch]`), `pytest>=7` (`modenexus[dev]`).

---

## 1. Architecture Overview

ModeNexus separates **offline compilation** (compiling a propositional or finite-domain theory into a reusable decision-DNNF circuit) from **online inference** (satisfiability, exact counting, WMC, log-WMC, MPE, ordered $k$-best model enumeration, marginal MAP, and sampling).

It provides **two parallel knowledge-compilation stacks**:

1. **Boolean stack** (`cnf.py`, `formula.py`, `compiler.py`, `circuit.py`, `eval.py`, `kbest.py`)
2. **Native finite-domain (FD) stack** (`fd.py`)

Higher-level application layers (`diagnosis.py`, `tracking.py`, `planning.py`, `torch_learn.py`) sit on top of `fd.py` for model-based diagnosis, temporal belief tracking, and MEXEC-style planning. For `arithmetic-ddnnf`, the Boolean stack, the FD stack, `compile_control.py`, `nnf_io.py`, `external.py`, `torch_backend.py`, and `viz.py` are the primary modules of interest.

---

## 2. Compilation Engines: Boolean vs. Finite-Domain

| Aspect | Boolean (`modenexus.compiler.compile_cnf`) | Native FD (`modenexus.fd.compile_fd`) |
|---|---|---|
| **CNF container** | `CNF(num_vars, clauses)` (1-based DIMACS literals `±v`) | `FDCnf(spec)` over `FDSpec` (0-based vars, arbitrary domain size $d \ge 1$) |
| **Circuit type** | `Circuit` (leaves are signed literals `±v`) | `FDCircuit` (leaves are dense `mvlit` indices encoding `(var, val)`) |
| **Search algorithm** | Exhaustive **recursive** DPLL + connected components + caching | Exhaustive **iterative** (explicit-stack) $d$-way DPLL + components + caching |
| **Recursion limit** | Temporarily raises `sys.setrecursionlimit(max(..., 10000 + 50*num_vars))` | Unbounded depth (no Python recursion) |
| **Clause representation** | `FrozenSet[Tuple[int, ...]]` rebuilt on each `_assign` | **Interned integer clause IDs** + global `_assign_cache[(cid, var, val)]` |
| **Propagation** | Plain unit propagation (`_bcp`) | Singleton-domain unit propagation (`bcp`) |
| **CDCL / watched literals** | None | None |
| **Component splitting** | Union-find over shared variables (`_components`) | Union-find over shared variables (`components`) |
| **Branching heuristics** | `"dynamic"`, `"minfill"`, or custom `var_order` | `"dynamic"`, `"minfill"`, **`"dtree"`**, or custom `var_order` |
| **Special fast path** | Acyclic unary/binary forest tree-DP (active when `var_order is None`) | None |

### Branching Heuristics & Variable Ordering

- **`"dynamic"` (default):** Picks the variable appearing in the most residual clauses in the current component (tie-broken by lowest variable index).
- **`"minfill"`:** Static order computed by min-fill elimination on the primal graph, then **reversed** so high-centrality / separator variables are branched first (`compiler.minfill_order`, `fd.minfill_order`).
- **`"dtree"` (FD only, `fd.dtree_order`):** Experimental recursive hypergraph bisection over clauses, weighted by $\log(\max(d_v, 2))$, seeded with BFS ball + double-BFS diameter + random restarts and refined with 2-pass Fiduccia–Mattheyses-style swaps. Places cut variables before recursing on halves.
- **Custom `var_order: Sequence[int]`:** Accepts either a full permutation or a **partial prefix**. Variables in `var_order` are branched in order whenever present in a component; components containing none of them fall back to `"dynamic"`.

### Implications for `arithmetic-ddnnf`

- **FD compiler constant factors:** Because `_FDCompiler` interns clauses to integer IDs and memoizes per-clause conditioning, `compile_fd` may outperform `compile_cnf` even on pure Boolean (domain-size-2) encodings, while also enabling native multi-valued block/limb and carry encodings without one-hot blowup.
- **No CDCL:** Both compilers lack conflict-driven clause learning and watched literals. This is fine for universal compilation ($XY = Z$) at small bit widths, but on hard instance-specific factoring ($XY = a$), lack of CDCL will be a major bottleneck—making comparison against external compilers (`c2d`, `dsharp`, `D4`) especially informative.
- **Custom orderings:** Partial `var_order` makes it straightforward to benchmark LSB-first, MSB-first, interleaved operand bits, and interface-before-auxiliary variable orders.

---

## 3. Formula AST & Parsimonious Tseitin Encoding

- **Boolean (`modenexus.formula`):**
  - AST nodes: `Prop(var, name)`, `Not`, `And`, `Or`, with Python operators `&`, `|`, `~`, `>>` (implication).
  - Helpers: `iff(a, b)`, `xor(a, b)`, `at_most_one(props)` (pairwise), `exactly_one(props)`.
  - `formula.encode(formulas, cnf)` splits top-level conjunctions, emits literal-only disjunctions directly without auxiliaries, and encodes everything else via **biconditional Tseitin** with hash-consed auxiliary variables.
- **Finite-Domain (`modenexus.fd`):**
  - `FDAtom(var, values, name)` represents `var ∈ values` and inherits from `Formula`, so `&`, `|`, `~`, `>>`, `iff`, `xor` work seamlessly.
  - `fd.encode(formulas, fd_cnf)` uses the same hash-consed biconditional Tseitin encoding with binary (domain-size-2) auxiliary variables.

**Parsimony property:** Because both `formula.encode` and `fd.encode` emit full biconditional Tseitin definitions ($a \leftrightarrow \bigwedge l_i$ and $a \leftrightarrow \bigvee l_i$), every auxiliary variable is uniquely determined by the primary variables. Encodings built through `encode` are therefore **parsimonious by construction** (preserving exact model counts).

---

## 4. Circuit Representation, Checks, and Transformations

Both `Circuit` and `FDCircuit` are immutable, flat topological arrays:
- `kinds: List[int]` (`FALSE=0`, `TRUE=1`, `LIT=2`, `AND=3`, `OR=4`)
- `lits: List[int]` (signed DIMACS literal for `Circuit`, `mvlit` for `FDCircuit`; `0` for non-leaves)
- `children: List[Tuple[int, ...]]`
- `root: int`

Both are constructed via hash-consing builders (`CircuitBuilder`, `FDBuilder`) that flatten nested `AND`s, deduplicate children, collapse `TRUE`/`FALSE` identities, and prune unreachable nodes on `finish(root)`.

### Introspection & Property Checks
- `len(circuit)`, `circuit.num_edges`, `circuit.stats()` → `{"nodes", "edges", "and", "or", "lit", "vars"}`.
- `var_sets()`, `mentioned_vars()`.
- `is_decomposable()`: verifies disjoint variable sets across children of every `AND` node.
- `is_smooth()`: verifies identical variable sets across children of every `OR` node, and that the root mentions all variables (`1..num_vars` or `0..spec.num_vars-1`), unless the root is `FALSE`.
- `is_deterministic()`: conservative syntactic check using `asserted_literals()` / `asserted_values()` (checks that every pair of `OR` siblings asserts conflicting values on at least one common variable). All decision-DNNFs emitted by `compile_cnf` / `compile_fd` pass this check.

### Transformations
- `smooth()`: pads `OR` children and the root with shared tautology gadgets (`v ∨ ¬v` or $\bigvee_{val} (v = val)$).
- `Circuit.condition(assignment: Dict[int, bool]) -> Circuit` (**Boolean only**):
  - Substitutes constants for conditioned literals, simplifies, and **explicitly conjoins the evidence literals at the root** (verified by an internal invariant check). This guarantees that subsequent `smooth()`, `model_count()`, or `mpe()` calls cannot re-free conditioned variables.
- **Missing on `FDCircuit`:** `FDCircuit` does **not** implement `.condition()`. Conditioning on `FDCircuit` is performed by masking weight/cost vectors.
- **Missing on both:** Neither `Circuit` nor `FDCircuit` implements existential projection (`forget`).

---

## 5. Online Queries & Exact-Counting Caveats

| Query | Boolean (`modenexus.eval` / `kbest`) | FD (`modenexus.fd`) | Requirements | Return type / Precision |
|---|---|---|---|---|
| **SAT** | `is_satisfiable(c)` | `fd.is_satisfiable(c)` | Any DNNF | `bool` |
| **Exact model count** | `model_count(c)` | `fd.model_count(c)` | Smooth d-DNNF | Python arbitrary-precision **`int`** |
| **WMC** | `wmc(c, weights)` | `fd.wmc(c, weights)` | Smooth d-DNNF | `float` |
| **Log-WMC** | `log_wmc(c, log_w)`, `log_values(c, log_w)` | `fd.log_wmc`, `fd.log_values` | Smooth d-DNNF | `float` (log-sum-exp) |
| **MPE** | `mpe(c, costs)` | `fd.mpe(c, costs)` | Any DNNF (total if smooth) | `(float, Optional[Dict])` |
| **$k$-best models** | `enumerate_models(c, costs, k, dedup=True)` | `fd.enumerate_models(c, costs, k)` | Auto-smooths if needed | Lazy heap-based iterator |
| **Marginal MAP** | `enumerate_map(c, log_w, map_vars, k)` | `fd.enumerate_map(c, log_w, map_vars, k)` | `map_vars` decided **above** non-MAP vars | Lazy iterator `(neg_log_mass, assignment)` |
| **Exact sampling** | — | `fd.sample(c, log_w, rng)` | Smooth FD d-DNNF | `Optional[Dict[int, int]]` |

### Important Caveats for Exact Arithmetic Counting

1. **Exact conditioned counting without rebuilding:**
   - `model_count(circuit.condition(ev).smooth())` is 100% exact (`int`), but allocates and smooths a new `Circuit` on every query.
   - `wmc(circuit, condition_weights(uniform_weights(n, 1.0), ev, 0.0))` avoids rebuilding, **but** uses `float` (`zero=0.0, one=1.0`), which loses integer exactness above $2^{53}$.
   - For fast, exact arbitrary-precision conditioned queries (e.g., repeated prefix or interval divisor counts on a single compiled circuit), `arithmetic_ddnnf/counting/` should provide a small exact-`int` weighted bottom-up sweep over `circuit.kinds`, `circuit.lits`, and `circuit.children`.
2. **Smoothness validation cost:** `_require_smooth_ddnnf(circuit)` checks `is_smooth()`, `is_deterministic()`, and `mentioned_vars()` once and caches `_smooth_ddnnf_ok` on the circuit object.
3. **Marginal MAP ordering constraint:** `enumerate_map` verifies that every `OR` node mentioning a `map_var` branches on a `map_var`, raising `ValueError` otherwise. Passing `var_order=list(map_vars)` during compilation satisfies this requirement.

---

## 6. Resource Controls, Telemetry, and External Interoperability

### `CompileControl` and `CompilationStats` (`compile_control.py`)
Both `compile_cnf` and `compile_fd` accept `control=CompileControl(...)`:
- **Limits:** `timeout_seconds`, `deadline` (monotonic), `max_nodes`, `max_cache_entries`, `cancel` callback.
- **Progress:** `progress(stats)` callback invoked at `progress_interval` (default `0.25s`) and **guaranteed** once on completion with `complete=True`.
- **Exceptions:** `CompilationCancelled` and `CompilationBudgetExceeded` (both subclasses of `CompilationInterrupted`) carry `.stats: CompilationStats`:
  - `elapsed_seconds`, `decisions`, `cache_hits`, `components`, `nodes`, `cache_entries`, `complete`.
- **Telemetry gaps:** `CompilationStats` does not report conflict counts, propagation counts, or peak memory; our benchmark harness should record wall time, `tracemalloc` / RSS memory, and primal/incidence graph metrics externally, and capture final `CompilationStats` via a `progress` hook.

### DIMACS, `.nnf`, and External Compilers
- **DIMACS:** `CNF.from_dimacs(source)` and `cnf.to_dimacs()`.
- **`.nnf` I/O (`nnf_io.py`):** `load`, `loads`, `dump`, `dumps` for the standard `c2d` / `dsharp` `.nnf` format (`nnf`, `L`, `A`, `O` lines).
- **External driver (`external.py`):** `compile_with_c2d(cnf, binary="c2d", timeout=600.0)` shells out to `c2d` on `PATH` and parses its `.nnf` output into a `Circuit`. `D4` is not yet supported because its arc-based `.nnf` format requires a separate parser.

---

## 7. Optional GPU Evaluation & Visualization

- **PyTorch backend (`torch_backend.py`):** `TorchCircuit(circuit, semiring="logprob"|"neglog", device="cpu"|"cuda", dtype=torch.float64)` lowers both `Circuit` and `FDCircuit` into depth-layered gather/scatter tensor programs.
  - Supports batched forward evaluation `(B, slots) -> (B,)`, single-backward-pass `marginals(weights)` (`"logprob"`), and batched `mpe(weights)` (`"neglog"`).
  - Note: `weights_from_probs` and `condition` helpers on `TorchCircuit` are Boolean-only; FD circuits supply raw `(B, spec.total)` tensors.
  - Floating-point only — useful for throughput experiments, not as an exact-integer oracle.
- **Visualization (`viz.py`):** `circuit_to_dot(circuit, var_names, value_names, node_values)` and `layered_layout(circuit)` for inspecting small circuits. Note that `circuit_to_dot` assumes `circuit.spec` (FD circuits only).

---

## 8. Summary Checklist for `arithmetic-ddnnf` Integration

1. **Wrap both `compile_cnf` and `compile_fd`** behind a common benchmark adapter so we can compare Boolean vs. FD encodings and `"dynamic"`, `"minfill"`, `"dtree"`, and custom arithmetic variable orders under identical `CompileControl` budgets.
2. **Use `formula.encode` / `fd.encode` (or verify parsimony explicitly)** and cross-check every encoder at small widths against `CNF.models()` / `FDCnf.models()` brute-force enumeration.
3. **Implement an exact-`int` weighted circuit evaluator** in `arithmetic_ddnnf/counting/` for fast, overflow-free conditioned counting on both `Circuit` and `FDCircuit`.
4. **Use `nnf_io` and `CNF.to_dimacs()`** to compare ModeNexus against external compilers (`c2d`, `dsharp`, and optionally a custom `D4` parser later).
