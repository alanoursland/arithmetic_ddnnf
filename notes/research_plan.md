# arithmetic-ddnnf

## Arithmetic Knowledge Compilation, Exact Counting, and Representational Complexity

### 1. Project overview

This is an exploratory mathematical and computational research project investigating the knowledge-compilation complexity of integer arithmetic.

The project will study how arithmetic relations can be represented using Boolean and finite-domain constraints, compiled into deterministic decomposable negation normal form (d-DNNF), and subsequently queried through conditioning, exact model counting, satisfiability testing, and model enumeration.

Integer multiplication and factorization will serve as the primary case study. However, the broader subject is the relationship between mathematical structure, logical representation, decomposition, and computational complexity.

The project is motivated by three converging lines of investigation:

- Recent theoretical breakthroughs in subexponential exact model counting and deterministic integer factorization.
- Our independent exploration of geometric factorization, bounded divisor counting, and certified interval exclusion.
- A proposed unconditional exponential lower bound on DNNF representations of the universal integer multiplication relation.

The goal is not necessarily to discover a faster general-purpose factorization algorithm. Interesting theoretical results, negative results, structural explanations, and reproducible empirical findings are all worthwhile outcomes.

The existing ModeNexus knowledge-compilation library will serve as the primary experimental platform.

- https://github.com/alanoursland/modenexus
- https://pypi.org/project/modenexus/

This should be a standalone companion research repository rather than a modification of ModeNexus itself. General-purpose compiler improvements discovered during the investigation may eventually be contributed upstream.

---

## 2. Motivation from recent complexity theory

In October 2026, OpenAI and Anthropic independently published results establishing deterministic subexponential-time algorithms for fixed-width Boolean satisfiability and exact model counting, refuting the Exponential Time Hypothesis (ETH).

These results solve the stronger counting problem, #SAT, rather than merely deciding whether a satisfying assignment exists.

For a fixed clause width, the reported general running time, suppressing polynomial factors, is approximately:

`2^O(V log log V / sqrt(log V))`

where V is the number of Boolean variables.

For sparse formulas, OpenAI establishes the stronger exponent:

`2^O(V / sqrt(log V))`

The underlying techniques involve algebraic decomposition, Boolean tensor networks, low-rank representations, shared measurements, recursive contraction, and polynomial interpolation.

For the purposes of this exploratory project, assume that these recent results hold. Their independent verification and publication status should nevertheless be accurately documented when writing formal research papers.

These developments raise a fundamental question for knowledge compilation:

**What is the relationship between efficiently counting the models of a logical theory and efficiently constructing a reusable representation of those models?**

A d-DNNF supports efficient exact model counting once compiled. However, constructing the d-DNNF may require exponentially more resources than computing an individual count through other mathematical methods.

The new counting algorithms do not imply that compact d-DNNF representations exist. Algebraic counting can exploit cancellation, interpolation, and shared information that a decomposable Boolean representation cannot necessarily express.

Arithmetic relations provide a compelling test case for investigating this distinction.

### Relevant publications

OpenAI, *The Exponential Time Hypothesis is False*, October 2026:

https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026

Claude / Anthropic, *A 2^o(n) Time Algorithm for 3-SAT*, October 2026:

https://github.com/anthropics/formal-math/tree/main/eth

Both repositories include mathematical material and formalization artifacts that may be useful for understanding and reproducing their underlying techniques.

---

## 3. Relationship to integer factorization and bounded counting

Our original mathematical investigation began with the problem of factoring a known semiprime:

`a = b × c`

where b and c are unknown primes.

We developed a two-pointer search through an ordered prime database, beginning at the square root of a and moving outward according to whether the candidate product was smaller or larger than a.

Subsequent improvements included:

- Certified fixed-point logarithmic comparisons.
- Incremental product-error calculations.
- Adaptive jumps based on error magnitude and gradient.
- Exclusion of entire intervals of candidate primes.
- Geometric approximations of the factorization hyperbola.

These investigations eventually led to a more general formulation based on bounded divisor counting.

Define:

`C_a(l, r) = #{d ∈ Z : l ≤ d ≤ r and d divides a}`

For a semiprime a, restricting d to the interval from 2 through floor(sqrt(a)) gives exactly one possible divisor.

If we can efficiently compute C_a(l, r), or simply determine whether it is positive, we can locate the smaller prime factor through binary subdivision.

This requires only O(log a) bounded-count queries.

Although the original investigation relied on a database of primes, the bounded divisor-counting formulation does not require explicit primality constraints when a is known to be semiprime.

### Geometric formulation

Divisibility can be expressed using the identity:

`1[d divides a] = floor(a/d) − floor((a−1)/d)`

Therefore:

`C_a(l, r) = Σ(d=l..r) [floor(a/d) − floor((a−1)/d)]`

Geometrically, this counts integer lattice points in the narrow region:

`a−1 < xy ≤ a`

subject to the interval constraint on x.

Because xy is an integer, the only eligible points satisfy xy = a.

This identity connects factorization, exact model counting, lattice-point counting, and computational geometry.

A central research question is whether we can count or exclude these integer points without individually enumerating the possible divisors.

Relevant geometric methods include rational tangent bounds, continued fractions, convex hulls, and efficient sums of floors of affine functions.

### Connection to recent exact-counting research

Joseph Shunia's November 2026 paper, *An Improved Subexponential Bound for Deterministic Integer Factorization*, combines OpenAI's Boolean tensor-contraction theorem with a linear-size multiplication encoding developed by Akshima and collaborators.

The resulting factorization algorithm has a reported deterministic time bound of:

`2^O(n / sqrt(log n))`

with polynomial space, where n is the bit length of the target integer.

It operates by counting divisors with prescribed binary prefixes and progressively recovering the least prime factor.

https://hexagonmath.org/2610.00711v1

This is directly related to our bounded divisor-counting formulation.

However, ordinary Tseitin encodings of multiplication may introduce too many auxiliary variables to preserve the subexponential counting bound. Schoolbook multiplication typically uses quadratically many gates, and even near-linear circuit constructions may introduce enough variables to invalidate the desired asymptotic savings.

Consequently, representation choice is central to the investigation.

We should study the specialized multiplication tensor-network encoding as well as conventional Boolean encodings.

The goal is to understand whether knowledge compilation can exploit some of the same arithmetic structure, and where its representational restrictions prevent it from doing so.

---

## 4. Knowledge compilation as a model of arithmetic

Let X and Y be unsigned n-bit integers, and let Z be an unsigned 2n-bit integer.

Define the universal multiplication relation:

`M_n(X, Y, Z) ⇔ XY = Z`

The relation must represent full integer multiplication without truncation or overflow.

We would like to compile M_n into a reusable d-DNNF circuit and then perform different queries over that circuit.

| Conditioning evidence | Query |
|---|---|
| X and Y | Compute the product Z |
| X and Z | Determine Y, if an integral quotient exists |
| Z | Enumerate factor pairs |
| Partial bits of Z | Count compatible operand assignments |
| Z and a prefix of X | Count divisors with a prescribed prefix |
| Z and a numerical interval for X | Perform bounded divisor counting |
| Partial assignments to X, Y, and Z | Determine consistency and remaining possibilities |

The same compiled mathematical relation supports all of these computations.

This is an interesting example of computational reversibility through knowledge compilation.

Ordinary arithmetic algorithms exhibit a considerable asymmetry between multiplication and factorization. A compiled logical representation, however, can be conditioned in either direction.

Where does the original computational asymmetry manifest itself?

We hypothesize that much of the difficulty is transferred into the size and construction cost of the compiled representation.

ModeNexus is particularly appropriate for this investigation because its architecture explicitly separates expensive offline compilation from efficient online inference.

It also provides a useful analogy with our original factorization algorithm, which relied on expensive offline construction of a prime database.

Both approaches trade preprocessing and storage for subsequent query efficiency.

---

## 5. Proposed theoretical result: exponential DNNF lower bound for multiplication

During our investigation, Gemini Neon proposed a potentially important mathematical result.

The proposed theorem is that the universal multiplication relation M_n requires DNNF representations of size:

`Ω(2^(2n/3) / n)`

under a standard explicit Boolean circuit-size convention.

This lower bound would apply to arbitrary DNNF, not merely deterministic DNNF, structured DNNF, or OBDDs.

It would also apply regardless of which auxiliary variables are used to encode multiplication, provided that existentially projecting those variables out produces exactly M_n.

This is a candidate theorem requiring independent proof verification, careful treatment of size conventions, and a literature review. Do not assume its novelty.

### Proof outline

Suppose a DNNF circuit C represents multiplication over the variables X, Y, Z, and auxiliary variables W.

Existentially forgetting W preserves decomposability and does not increase circuit size. This produces a DNNF representation of the multiplication relation itself.

Existing DNNF lower-bound techniques relate decomposable circuits to covers of satisfying assignments by combinatorial rectangles.

We need a weighted version of the balanced-rectangle theorem in which balance is measured only across the 2n operand bits. The output bits receive weight zero.

Each resulting rectangle partitions the variables into sets A and B, with each side containing between approximately 2n/3 and 4n/3 operand bits.

Within a rectangle, express the arithmetic values as:

`x = x_A + x_B`

`y = y_A + y_B`

`z = z_A + z_B`

Every assignment in the rectangle satisfies:

`(x_A + x_B)(y_A + y_B) = z_A + z_B`

Take the alternating sum of this equation over four assignments formed by independently selecting two assignments on each side of the rectangle.

All local terms cancel, leaving:

`Δx_A Δy_B + Δy_A Δx_B = 0`

Define the corresponding variation vectors:

`α = (Δx_A, Δy_A)`

`β = (Δy_B, Δx_B)`

These satisfy:

`α · β = 0`

for every independently selectable pair of variations.

Consequently, the two variation spaces must be orthogonal subspaces of R².

There are three relevant cases:

1. One variation space is zero-dimensional. The other side can vary over at most 4n/3 operand bits.
2. Both variation spaces are axis-aligned one-dimensional subspaces. At least one complete operand is constant throughout the rectangle.
3. Both variation spaces are non-axis-aligned one-dimensional subspaces. The partial operand values on each side determine one another.

Because the output bits are determined by the operand assignments, they do not contribute additional independent models within a rectangle.

These cases imply that a balanced rectangle contains at most approximately:

`2^(4n/3)`

satisfying assignments.

The universal multiplication relation contains exactly:

`2^(2n)`

assignments.

Therefore, a rectangle cover requires at least:

`2^(2n/3)`

rectangles.

Combining this with the weighted DNNF rectangle-cover construction, including any necessary smoothing overhead, gives the proposed exponential circuit-size lower bound.

### Required theoretical work

Independently formalize and verify:

- Existential forgetting and its effect on circuit size.
- Binary fan-in normalization.
- The weighted balanced-rectangle lemma.
- The rectangle construction for shared DAG circuits.
- All orthogonal-subspace cases.
- The uniqueness of partial output assignments.
- The exact size overhead and resulting lower-bound statement.
- Whether stronger bounds are possible.
- Whether the result has already appeared in the literature.

Consider developing a machine-checkable Lean proof once the mathematical argument is sufficiently mature.

A particularly important reference is:

Bova, Capelli, Mengel, and Slivovsky, *Knowledge Compilation Meets Communication Complexity*, IJCAI 2016.

https://ijcai.org/proceedings/2016/147

Other relevant literature includes work by Darwiche, Pipatsrisawat, Jukna, Sauerhoff, Woelfel, Bollig, and researchers studying lower bounds for DNNF encodings of pseudo-Boolean constraints and arithmetic functions.

---

## 6. What the proposed lower bound means

If the theorem holds, no choice of Boolean encoding can produce a subexponential-sized explicit DNNF representing universal integer multiplication.

This includes:

- Schoolbook multiplication.
- Ripple-carry arithmetic.
- Wallace-tree multiplication.
- Carry-save arithmetic.
- Karatsuba-style encodings.
- Auxiliary carry variables.
- Arbitrary alternative Boolean encodings that preserve the multiplication relation under projection.

The lower bound would be representation-specific, not a general computational lower bound for multiplication or factorization.

It would not contradict the recent subexponential exact-counting results. Computing a numerical count and constructing a reusable decomposable representation are fundamentally different tasks.

It also would not automatically apply to tensor networks, arithmetic circuits, symbolic finite-domain representations, or other representations with more expressive local operations.

This distinction may be one of the project's primary theoretical contributions.

Even if the lower bound is already known, experimentally investigating its manifestation across different arithmetic encodings and compiler architectures could still be valuable.

---

## 7. Distinguish universal compilation from instance-specific compilation

The experimental investigation must distinguish two fundamentally different workloads.

### Universal compilation

Compile the complete relation:

`XY = Z`

All inputs and outputs remain variable.

This measures representation complexity, decomposition, circuit growth, and the cost of materializing a reusable arithmetic relation.

The proposed DNNF lower bound applies to this workload.

### Instance-specific compilation

Compile:

`XY = a`

where a is a fixed integer.

For a semiprime, imposing `2 ≤ X ≤ Y` produces exactly one projected satisfying assignment, assuming sufficient operand widths.

The final compiled representation over the factor bits can therefore be a simple conjunction of literals of size O(n).

If auxiliary variables remain in the representation, their number and semantics must also be accounted for.

The computational difficulty resides in discovering the assignment, rather than storing it.

This workload primarily measures the compiler as a search algorithm: its branching strategies, unit propagation, component decomposition, constraint propagation, and caching behavior.

These two workloads must not be conflated when interpreting empirical results.

A third, intermediate workload should also be investigated: compilation with only a subset of the product bits fixed. This may reveal how representational complexity changes as information is introduced.

---

## 8. Arithmetic encoding experiments

Develop interchangeable arithmetic encoders that represent identical mathematical relations using different logical structures.

Start with small, thoroughly tested implementations.

### Arithmetic operations

- Addition.
- Subtraction.
- Squaring.
- Multiplication.
- Multiplication by a fixed constant.
- Modular multiplication.
- Arithmetic comparisons.
- Multiplication with bounded operands.
- Multiplication with partially specified outputs.

Addition is a particularly important control case. Its carry state admits a compact finite-state representation and a linear-size OBDD under a suitable interleaved variable ordering.

Multiplication exhibits substantially more complex cross-variable interactions.

### Encoding strategies

Investigate:

- Schoolbook bit-level arithmetic.
- Ripple-carry adders.
- Column-oriented multiplication.
- Carry-save and Wallace-tree multiplication.
- Block-based arithmetic.
- Native finite-domain variables and carry constraints.
- Modular arithmetic constraints.
- Specialized tensor-network multiplication encodings.
- Hybrid Boolean and geometric constraints.

The purpose is to investigate how equivalent arithmetic relations interact with the decomposition mechanisms of knowledge compilers.

Do not assume that encodings optimized for hardware gate count or circuit depth will also be optimal for SAT solving or knowledge compilation.

Potential explanatory structural metrics include primal and incidence graph treewidth, separator sizes, variable connectivity, carry dependencies, and component-cache reuse.

---

## 9. Exact counting and auxiliary-variable correctness

Model-counting correctness is essential.

A conventional SAT encoding need only preserve satisfiability. An encoding used for exact counting must satisfy stronger requirements.

Where possible, construct parsimonious encodings in which each valid assignment to the arithmetic interface variables extends to exactly one satisfying assignment over auxiliary variables.

Otherwise, distinguish explicitly between:

- Counting complete assignments.
- Counting projected arithmetic assignments.
- Counting distinct operand pairs.
- Counting distinct possible product values.

Existential projection can destroy determinism in a d-DNNF. Do not assume that forgetting auxiliary variables automatically preserves the ability to perform exact model counting through ordinary deterministic circuit evaluation.

Every encoding should be validated against brute-force arithmetic enumeration at small operand widths.

Use exact integer counts as the reference. Floating-point or GPU-backed inference should be separately labeled and checked for numerical limitations.

---

## 10. Hybrid geometric and modular inference

This is the primary connection between the original factorization research and the knowledge-compilation investigation.

For an odd target integer a, both prime factors must be odd.

Given the lowest k bits of an odd candidate factor X, the corresponding lowest k bits of Y are uniquely determined by:

`Y ≡ a X^(-1) mod 2^k`

Thus modular arithmetic constrains the least significant bits of the operands.

Meanwhile, numerical interval constraints imply:

`l ≤ X ≤ r`

`ceil(a/r) ≤ Y ≤ floor(a/l)`

These constrain the most significant bits.

The combination creates a two-sided constraint-propagation mechanism:

- Modular arithmetic constrains residues from the least significant end.
- Geometric arithmetic constrains intervals from the most significant end.
- Logical compilation and search resolve the remaining ambiguity.

Investigate whether explicit arithmetic propagators, rather than relying entirely on conventional CNF unit propagation, improve instance-specific compilation.

Possible experiments include:

- LSB-first branching.
- MSB-first branching.
- Interleaved operand-bit branching.
- Adaptive selection of high or low bits.
- Certified interval exclusion using tangent and secant bounds.
- Efficient floor-sum bounds on lattice-point counts.
- Combined interval and modular residue representations.

A partially specified integer can be represented as an arithmetic progression intersected with an interval:

`X = u + 2^k t`

`l ≤ X ≤ r`

This offers a natural interface between logical constraint propagation and geometric integer search.

All exclusion rules must be mathematically sound. Approximate arithmetic must have certified error bounds or an exact fallback.

---

## 11. Experimental methodology

Use ModeNexus as the primary compiler and inference framework.

Review its existing documentation, public APIs, correctness contracts, native finite-domain compiler, compilation controls, statistics, DIMACS support, and external compiler interoperability before implementation.

Where practical, compare against established external compilers such as c2d, dsharp, and D4, using equivalent inputs and consistent evaluation conventions.

### Measurements

Record:

- Arithmetic operand width.
- Number of primary variables.
- Number of auxiliary variables.
- Number of clauses and literal occurrences.
- Constraint graph statistics.
- Compilation wall-clock time.
- Peak memory consumption.
- Compiled node and edge counts.
- Decisions, propagations, conflicts, and cache statistics when available.
- Component decomposition statistics.
- Conditioning time.
- Exact model-counting time.
- Enumeration time.
- Query throughput.
- Preprocessing cost.
- Amortized cost over repeated queries.

Always distinguish offline compilation from online inference.

Use explicit time, memory, and node-count budgets. A compilation that exceeds its budget is a meaningful experimental result, not missing data to silently discard.

### Scaling experiments

Start with operand widths between 2 and 8 bits, then increase toward 12 bits and beyond where feasible.

Do not assume that universal compilation will be practical at conventional cryptographic operand widths.

Generate reproducible instance families:

- Balanced semiprimes.
- Closely spaced prime factors.
- Unbalanced prime factors.
- Repeated prime factors.
- Prime target values.
- Highly composite target values.
- Random arithmetic relations.
- Partially conditioned multiplication relations.

Measure how compilation complexity changes as progressively more output bits become fixed.

Compare empirical circuit growth against the proposed lower bound and straightforward exponential-size upper constructions.

Fit scaling models cautiously. Small-instance empirical growth does not establish asymptotic complexity.

---

## 12. Relevant mathematical research

In addition to the recent SAT and tensor-network results, investigate the following literature.

### Knowledge compilation and communication complexity

Bova et al., *Knowledge Compilation Meets Communication Complexity*:

https://ijcai.org/proceedings/2016/147

This provides the general framework for obtaining DNNF lower bounds through balanced rectangle covers.

### Geometric integer factorization

Ghaith A. Hiary, *A Deterministic Algorithm for Integer Factorization*:

https://arxiv.org/abs/1408.2608

This algorithm uses local approximations of the factorization hyperbola to test whole intervals simultaneously, achieving a^(1/3+o(1)) complexity.

### Integer lattice geometry

Alcántara, Blanco, Criado, and Santos, *On the Convex Hull of Integer Points Above the Hyperbola*:

https://arxiv.org/abs/2501.19193

This paper investigates the geometry of integer points surrounding the multiplication hyperbola and its implications for deterministic factorization.

### Analytic divisor counting

Darren Li, *Computing the Divisor Summatory Function in N^(9/28+o(1))*:

https://arxiv.org/abs/2609.29949

This work uses analytic methods and exponential sums to improve bulk divisor summation. It illustrates the distinction between aggregate counting and localized divisor queries.

A fast algorithm for the full divisor summatory function does not automatically provide an efficient bounded divisor-counting oracle. Moreover, Li's boundary-correction procedure itself uses factorization.

### Other recent theoretical developments

The recent RH/GRH proofs, subexponential deterministic factoring results, and improvements in integer multiplication complexity provide additional context.

These may inform later research, but they are not prerequisites for the initial implementation or the proposed DNNF lower-bound proof.

---

## 13. Proposed repository structure

    arithmetic-ddnnf/
        README.md
        AGENTS.md
        pyproject.toml
        src/
            arithmetic_ddnnf/
                encodings/
                compilers/
                counting/
                geometry/
                propagation/
                instances/
                benchmarks/
        tests/
        experiments/
        results/
        notebooks/
        theory/
            multiplication_lower_bound.md
            weighted_rectangle_lemma.md
            bounded_divisor_counting.md
        docs/
            research_plan.md
            literature.md
            experimental_methodology.md
        paper/

Keep the implementation modular so that arithmetic encodings, compilation backends, search strategies, and evaluation methods can be exchanged independently.

Avoid duplicating functionality already available in ModeNexus.

Maintain a clear separation between experimental code, verified mathematical results, conjectures, and empirical observations.

---

## 14. Initial milestones

### Milestone 1: Establish the research foundation

Review ModeNexus and the relevant literature.

Preserve the proposed multiplication lower-bound proof and identify any mathematical gaps or prior results that already establish it.

Create the project structure and document research objectives.

### Milestone 2: Arithmetic encodings and correctness

Implement addition and schoolbook multiplication encodings.

Support universal, instance-specific, and partially conditioned relations.

Validate all encodings and exact counts against brute-force enumeration.

### Milestone 3: Baseline compilation benchmarks

Compile arithmetic relations with ModeNexus.

Measure circuit size, compilation cost, exact counting, and conditioning performance.

Compare addition and multiplication scaling.

### Milestone 4: Alternative arithmetic representations

Implement additional multiplication encodings and native finite-domain variants.

Investigate graph structure, decomposition, variable order, and caching.

Compare external compilation backends where available.

### Milestone 5: Bounded divisor counting

Implement interval and binary-prefix counting queries over compiled multiplication relations.

Demonstrate factor recovery through successive bounded-count queries.

Compare universal compilation with per-instance compilation and conventional factoring baselines.

### Milestone 6: Hybrid arithmetic propagation

Investigate combining modular residue constraints, geometric interval bounds, and Boolean compilation.

Benchmark whether these constraints improve search and compilation on fixed-product instances.

### Milestone 7: Recent algebraic counting methods

Study the OpenAI and Anthropic counting mechanisms in greater depth.

Investigate small-scale implementations of their decomposition and contraction ideas.

Explore which aspects of these algorithms are compatible with knowledge compilation and which require fundamentally different algebraic representations.

A full implementation of the recent subexponential counting algorithms is a longer-term research objective, not an initial deliverable.

### Milestone 8: Research publication

Assess the theoretical and experimental results.

Determine whether the lower-bound theorem is correct, novel, and independently publishable.

Develop a reproducible benchmark suite and prepare one or more academic papers if justified by the findings.

---

## 15. Research philosophy

This project is an investigation, not a predetermined demonstration that knowledge compilation is an efficient method of factoring large integers.

We are interested in understanding:

- Why some arithmetic relations decompose naturally while others resist decomposition.
- How representation choices affect computational difficulty.
- Why counting may be easier than constructing a representation of all solutions.
- Where the asymmetry between multiplication and factorization resides.
- Whether geometric, modular, logical, and algebraic methods can complement one another.
- What the recent subexponential counting results reveal about the limitations of existing knowledge-compilation languages.

A mathematical lower bound is a successful result.

A reproducible negative experimental result is a successful result.

An explanation of why a particular encoding performs poorly is a successful result.

The overarching objective is to understand the computational structure of arithmetic through the lens of knowledge compilation, exact counting, and representational complexity.

### Proposed paper title

**On the Knowledge-Compilation Complexity of Integer Arithmetic: Lower Bounds, Arithmetic Encodings, and Hybrid Inference**