<!-- P1 Section 2. Budget: approximately 0.85 pages. -->

# 2. Preliminaries and Experimental Methodology

## 2.1 DNNF Circuits, Existential Projection, and Size Conventions

A *negation normal form* (NNF) circuit $C$ over a set of Boolean variables $V$ is a rooted directed acyclic graph whose leaves are constants ($\top, \bot$) or literals ($v, \neg v$) and whose internal nodes are $\land$- or $\lor$-gates. For each gate $g$, let $\mathrm{Var}(C_g) \subseteq V$ denote the set of variables appearing in the subcircuit rooted at $g$. A circuit $C$ is *decomposable* (DNNF) if, at every $\land$-gate, the variable scopes $\mathrm{Var}(C_{g_1}), \dots, \mathrm{Var}(C_{g_r})$ of its children are pairwise disjoint [cite:darwiche2001dnnf]. It is *deterministic* (d-DNNF) if, at every $\lor$-gate, no assignment satisfies more than one child.

Practical arithmetic encodings almost always introduce auxiliary variables $W$ (such as ripple-carry bits or partial-product wires). We say that a circuit $C$ over $V \sqcup W$ *represents* a Boolean relation $f$ over $V$ if its existential projection $\exists W.\, C$ is logically equivalent to $f$. Because existential forgetting of any variable in a DNNF can be carried out by replacing both of its literals with $\top$ without breaking decomposability or adding wires [cite:darwiche2001dnnf, cite:darwiche2002map], lower bounds on wire size transfer cleanly across arbitrary auxiliary encodings.

When stating circuit lower bounds, the size metric matters. Throughout this paper we measure circuit size by **wire (edge) count** $|E(C)|$, the total number of incoming wires across all gates. For simple DAGs without parallel wires, $|E(C)| \le |V(C)|^2$, so any wire lower bound $|E(C)| \ge B$ automatically implies an unbounded-fan-in node lower bound $|V(C)| \ge \sqrt{B}$. Conversely, binarizing an arbitrary-fan-in DNNF (replacing each $k$-ary gate with $k - 1$ binary gates after restricting to reachable nodes) yields a binary DNNF $D$ with $|V(D)| \le 2|E(C)|$. Finally, a DNNF is *smooth* if all children of every $\lor$-gate share the exact same variable scope. Global smoothing can inflate circuit size by a factor of $O(|V|)$ [cite:darwiche2001dnnf, cite:shih2019smoothing]; in Section 3 we avoid that overhead entirely.

## 2.2 Arithmetic Relations, Parsimony, and Exact Integer Counting

We study three unsigned $n$-bit integer relations:

- **Addition ($A_n$):** $X + Y = Z$ over $X, Y \in \{0, \dots, 2^n - 1\}$ and $Z \in \{0, \dots, 2^{n+1} - 1\}$ ($4^n$ models, $3n + 1$ variables).
- **Multiplication ($M_n$):** $XY = Z$ over $X, Y \in \{0, \dots, 2^n - 1\}$ and $Z \in \{0, \dots, 2^{2n} - 1\}$ ($4^n$ models, $4n$ variables).
- **Squaring ($S_n$):** $X^2 = Z$ over $X \in \{0, \dots, 2^n - 1\}$ and $Z \in \{0, \dots, 2^{2n} - 1\}$ ($2^n$ models, $3n$ variables).

In a compiled d-DNNF over $V \sqcup W$, exact model counting over $(X, Y, Z)$ matches model counting over the full circuit if and only if the encoding is *parsimonious*: every valid $(X, Y, Z)$ triple extends to a unique assignment of the auxiliary variables $W$. Our ripple-carry adder, schoolbook multiplier, radix-$2^b$ finite-domain multiplier, and zero-auxiliary range comparators are all strictly parsimonious, verified by exhaustive brute-force comparison at small widths. Because IEEE-754 double-precision floating point loses integer exactness above $2^{53}$, all model counts in our experiments are evaluated using exact arbitrary-precision integer arithmetic in a single $O(|C|)$ bottom-up pass over the smooth compiled circuit.

## 2.3 Three Experimental Workloads

Representation hardness and search difficulty are easy to conflate if all experiments fix a single target number $a$. To keep them separate, every experiment in Sections 4–7 targets one of three workloads:

1. **Universal compilation ($XY = Z$):** All $2n$ output bits remain free. This measures circuit size, edge sharing, and variable-ordering effects directly.
2. **Partially conditioned compilation ($Z_S = a_S$):** We fix $k \in \{0, \dots, 2n\}$ output bits of a balanced odd semiprime $a = pq$ under three schedules—least-significant bits first (LSB-first), most-significant bits first (MSB-first), and alternating both ends (two-sided). Comparing schedules at the same $k$ separates circuit size from propagation difficulty.
3. **Instance-specific factoring ($XY = a$ with range bounds):** All $2n$ bits of $Z = a$ are fixed, optionally paired with symmetry breaking ($2 \le X \le \lfloor\sqrt{a}\rfloor$), an $X$-window ($X \in [l, r]$), or a coupled hyperbola box ($X \in [l, r] \land Y \in [\lceil a/r \rceil, \lfloor a/l \rfloor]$).

## 2.4 Compilation Platform and Verification Stack

<!-- Camera-ready / arXiv: restore package name ModeNexus (https://pypi.org/project/modenexus/) in the first sentence below. -->
All Boolean and native finite-domain compilation experiments run in a lightweight pure-Python top-down DPLL d-DNNF compiler with component caching [cite:darwiche2004new] (included in the anonymized supplementary material; package name withheld for double-blind review). Choosing a single transparent compiler rather than mixing heterogeneous solver backends lets us instrument exact decision counts, cache hits, and propagation behavior directly. In particular, to isolate the role of multi-valued constraint propagation on radix-$2^b$ arithmetic, we run a controlled ablation comparing *singleton-FD BCP* (where a finite-domain clause propagates only after all but one value of a variable are falsified) against *signed-CNF domain-narrowing BCP* [cite:beckert1999signed] (intersecting partial domain restrictions across clauses via variable-indexed clause bitmasks—an improvement added to the compiler after diagnosing the singleton-propagation bottleneck in Section 5.4). Every run enforces explicit wall-clock and node budgets; budget overruns are recorded explicitly as data rather than omitted.

Every theoretical claim and encoding invariant is backed by automated verification. Automated regression tests verify parsimony, comparator equivalence, exact model counting, and linear floor-sum evaluation against brute-force enumeration at small bit widths. Separately, a self-contained formalization in the Lean 4 interactive theorem prover [cite:moura2021lean4] (version 4.36.0, zero external library dependencies, using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`) machine-checks all wire lower bounds in Section 3, the range-comparator equivalences in Section 6, and the Euclidean `floor_sum` exclusion soundness in Section 7; Appendix A presents the exact formal definitions and theorem signatures, and the full source code, benchmark logs, and proof scripts are included in the supplementary material.
