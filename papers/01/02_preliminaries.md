# Section 2: Preliminaries and Experimental Methodology

*(Draft sketch for Paper 01.)*

---

## 2.1 DNNF, d-DNNF, Smoothness, and Size Conventions

- **NNF and DNNF:** A negation normal form (NNF) circuit $C$ over variables $V$ is a rooted DAG whose leaves are constants ($\top, \bot$) or literals ($v, \neg v$) and whose internal nodes are $\land$- or $\lor$-gates. $C$ is *decomposable* (DNNF) if for every $\land$-gate, the variable scopes $\mathrm{Var}(C_i)$ of its children are pairwise disjoint. It is *deterministic* (d-DNNF) if for every $\lor$-gate, the models of its children are pairwise disjoint.
- **Existential projection:** A circuit $C$ over $V \sqcup W$ *represents* a relation $f$ over $V$ with auxiliaries $W$ if $\exists W.\, C \equiv f$.
- **Size conventions (critical for lower bounds):**
  - **Wire / edge size $|E(C)|$:** total number of incoming edges across all gates.
  - **Unbounded-fan-in node size $|V(C)|$:** total number of gates. For simple DAGs without parallel wires, $|E(C)| \le |V(C)|^2$, so any wire bound $|E(C)| \ge B$ automatically implies $|V(C)| \ge \sqrt{B}$.
  - **Bounded-fan-in (binary) node size:** binarizing an arbitrary-fan-in DNNF increases node count to at most $2|E(C)|$ while preserving decomposability and semantics.
- **Smoothness:** A DNNF is *smooth* if all children of every $\lor$-gate share the exact same variable scope. Classical rectangle-cover proofs globally smooth the circuit at a $O(n)$ size blowup; in Section 3 we show how *trace-local smoothness* on essential coordinates eliminates that factor completely.

## 2.2 Arithmetic Relations and Parsimonious Encodings

- **Target relations:**
  - *Addition ($A_n$):* $X + Y = Z$ with $X, Y \in \{0, \dots, 2^n - 1\}$ and $Z \in \{0, \dots, 2^{n+1} - 1\}$ ($2^{2n}$ models).
  - *Multiplication ($M_n$):* $XY = Z$ with $X, Y \in \{0, \dots, 2^n - 1\}$ and $Z \in \{0, \dots, 2^{2n} - 1\}$ ($4^n$ models).
  - *Squaring ($S_n$):* $X^2 = Z$ with $X \in \{0, \dots, 2^n - 1\}$ and $Z \in \{0, \dots, 2^{2n} - 1\}$ ($2^n$ models).
- **Parsimony requirement:** When compiling CNF with Tseitin / carry auxiliaries $W$, exact model counting over $(X, Y, Z)$ is valid if and only if every satisfying assignment to $(X, Y, Z)$ extends to a **unique** assignment to $W$. Our ripple-carry adder, schoolbook multiplier, radix-$2^b$ FD multiplier, and zero-auxiliary range comparators are all strictly parsimonious (verified by exhaustive brute-force comparison at small $n$).
- **Exact arbitrary-precision counting:** Standard weighted model counters often evaluate d-DNNFs in IEEE-754 floating point, which loses precision above $2^{53}$. All counts in this study use exact arbitrary-precision Python `int` evaluation (`exact_conditioned_count` and `exact_fd_conditioned_count`) in $O(|C|)$ arithmetic operations.

## 2.3 Three Distinct Experimental Workloads

To avoid conflating representation hardness with instance-specific search, every benchmark is explicitly tagged with one of three workloads:
1. **Universal compilation ($XY = Z$):** Compile the entire relation with all $2n$ output bits free. Measures circuit size and structural sharing directly.
2. **Partially conditioned compilation ($Z_S = a_S$):** Fix $k \in \{0, \dots, 2n\}$ output bits of a balanced odd semiprime $a = pq$ under three schedules (`lsb_first`, `msb_first`, `two_sided`). Separates representation size from search/propagation difficulty.
3. **Instance-specific factoring ($XY = a$ with range bounds):** Fix all $2n$ bits of $Z = a$, optionally add symmetry breaking ($2 \le X \le \lfloor\sqrt{a}\rfloor$), an $X$-window, or a coupled hyperbola box ($X \in [l, r] \land Y \in [\lceil a/r \rceil, \lfloor a/l \rfloor]$).

## 2.4 Compilation Platform and Reproducibility

- **ModeNexus:** All Boolean (`compile_cnf`) and native finite-domain (`compile_fd`) experiments run on ModeNexus (`0.2.0` baseline and an updated build with signed-CNF domain-narrowing BCP + bitmask/indexed FD compilation; exact before/after snapshots archived in `results/*_0.2.0.json`).
- **Budget discipline:** Every run uses cooperative `CompileControl` time/decision budgets; timeouts are recorded explicitly as data rather than omitted.
- **Verification stack:**
  - Python unit & property tests (`pytest`, 34/34 passing) check parsimony, comparator equivalence, exact counting, and `floor_sum` against brute force.
  - Lean 4.36.0 (`lean/ArithmeticDdnnf/`, zero Mathlib, `lake build` in ~3.6s) machine-checks the core binary-DNNF lower bounds, range-comparator soundness/completeness, and odd-lattice exclusion soundness.
