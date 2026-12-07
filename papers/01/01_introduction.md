# Section 1: Introduction

*(Draft sketch for Paper 01. Includes the working Abstract.)*

---

## Abstract (Working Draft)

Knowledge compilation into deterministic decomposable negation normal form (d-DNNF) turns intractable inference queries—exact model counting, conditioning, and enumeration—into linear-time passes over a single reusable circuit. This raises a natural question for integer arithmetic: what happens when we compile the multiplication relation $M_n(X, Y, Z) \iff XY = Z$, where forward multiplication, division, factoring ($XY = a$), and bounded divisor counting all become symmetric conditioning queries on the same representation?

We investigate this question theoretically and empirically across three regimes: universal compilation, partially conditioned compilation, and instance-specific factorization.

1. **Unconditional DNNF lower bounds:** We prove that any arbitrary-fan-in, unstructured, non-deterministic DNNF $C$ (with arbitrary auxiliary variables $W$ and arbitrary encoding) whose existential projection equals $M_n$ requires $|E(C)| \ge 2^{n-3} = \Omega(2^n)$ wires ($n \ge 3$), and unsigned $n$-bit squaring ($S_n : X^2 = Z$) requires $|E(C)| \ge 2^n = \Omega(2^n)$ wires ($n \ge 1$), via a direct wire-injection bridge to Jukna's Sidon-set theorem (2017) paired with a mod-4 inverse restriction for $M_n$. Complementarily, an elementary integer-determinant argument proves sharp per-rectangle upper bounds ($2^{\lfloor 4n/3 \rfloor}$ and $2^{\lfloor 2n/3 \rfloor}$) across *every* operand-balanced partition of the full unconditioned relations, yielding smoothing-free $\Omega(2^{2n/3})$ and $\Omega(2^{n/3})$ wire bounds for all $n \ge 1, 2$. Both proof families are machine-checked end-to-end in core Lean 4 with zero external dependencies.
2. **Universal compilation and finite-domain (FD) encodings:** Using parsimonious Boolean and native radix-$2^b$ FD encodings in ModeNexus, we contrast strictly linear ripple-carry addition ($20n - 3$ nodes) against universal schoolbook multiplication ($\approx 2.0 \cdot 4^n$ nodes). Radix packing compresses fan-out without breaking $\Theta(4^n)$ edge scaling, and a controlled before/after upgrade to signed-CNF domain-narrowing BCP yields $4\text{--}10\times$ speedups on LSB/full-$Z$ factoring while leaving MSB carry-chain blindness unchanged.
3. **Partial conditioning and propagation barriers:** Sweeping $k = 0 \dots 2n$ fixed output bits reveals a sharp LSB–MSB asymmetry: LSB conditioning induces exact Hensel lifting via plain unit propagation ($2^{n-1} - 1$ decisions at $k = n$), whereas MSB conditioning suffers a $24\text{--}80\times$ search–representation gap even after controlling for branching order. Two-sided conditioning minimizes model count according to the hyperbolic-strip law $2^{n-1}\ln(2^{2n}/A_{\text{mid}})$. On instance-specific factoring ($n = 10, 12$) with zero-auxiliary range comparators, plain CNF propagation hits an exact $K - 1$ decision floor inside the feasible hyperbola strip.
4. **Certified geometric exclusion:** We prove that Hensel depth $k = 1$ (the odd lattice) uniquely minimizes piecewise-linear geometric work ($W(k) \propto \frac{1}{2}a^{1/3}2^{k/3}$) and implement an exact integer `floor_sum` branch-and-bound filter (whose soundness is also mechanized in Lean 4). It breaks the CNF floor by $15{,}000\times$ at $n = 12$ and scales to 56-bit semiprimes in pure Python, with terminal-block counts tracking the continuous Poisson curvature heuristic $2^{-1/3}\Gamma(2/3)\,a^{1/3} \approx 1.075\,a^{1/3}$ up to documented discrete-cutoff and skip-guard sensitivity.

---

## 1.1 Reversible Arithmetic via Knowledge Compilation

- **Motivation:** Standard arithmetic circuits compute a function $Z = f(X, Y)$ in one direction. Relational knowledge compilation encodes the graph $\{(X, Y, Z) : XY = Z\}$ into a single d-DNNF circuit $C$. Once compiled, $C$ supports in $O(|C|)$ time:
  - forward multiplication (condition on $X, Y$),
  - division and factoring (condition on $Z = a$),
  - prefix divisor counting (condition on $Z = a$ and a prefix of $X$),
  - bounded divisor counting (condition on $Z = a$ and $l \le X \le r$, or intersect with range constraints).
- **The tension:** Multiplication has $O(n^2)$ (and $O(n \log n)$) forward Boolean circuits, yet factoring is widely believed to be hard. Because a poly-size d-DNNF for $M_n$ would immediately yield a poly-time factoring algorithm via conditioning, $M_n$ *cannot* have poly-size d-DNNFs under standard cryptographic assumptions. Our goal is to move beyond conditional hardness: we want **unconditional** structural lower bounds on *general* (even non-deterministic) DNNF, paired with a fine-grained empirical and geometric map of *where* and *why* compilation breaks down.

## 1.2 Counting vs. Compiling: Three Regimes of Decomposition

- **Key conceptual distinction:** Recent progress in exact `#SAT` and tensor-network contraction shows that *computing a count* can be far easier than *materializing a reusable decomposable circuit*. Even within exact divisor counting ($XY = a$), different mathematical decompositions sit at sharply different complexity rungs:

| Regime | Mechanism | Scaling on $XY = Z$ / $XY = a$ | Proven vs. Empirical |
|---|---|---|---|
| **1. Logical decomposition (DNNF)** | Variable-disjoint $\land$-gates over $M_n(X,Y,Z)$ | $\Omega(2^n)$ wires proven (Sidon/Minkowski) & sharp $2^{\lfloor 4n/3 \rfloor}$ rectangle bound; $\Theta(4^n)$ empirical (schoolbook DPLL) | Unconditional theorems (Lean 4) + ModeNexus benchmarks |
| **2. Local logical propagation (CNF/FD DPLL)** | Unit propagation / domain narrowing on $XY = a$ | $\Theta(a^{1/2})$ decisions ($K - 1$ floor inside hyperbola strip) | Empirical ($n = 10, 12$) + structural diagnosis |
| **3. Piecewise-linear convex geometry (`floor_sum`)** | Secant/tangent lattice-point exclusion on odd lattice ($k = 1$) | $\Theta(a^{1/3} \log a)$ intervals, $\Theta(a^{1/3})$ terminal blocks | Soundness proven + scaling to 56-bit semiprimes |

- **Narrative bridge:** The gap between Regime 2 and Regime 3 is not merely an engineering trick—it offers a concrete geometric parallel to the compilation barrier in Regime 1. `floor_sum` counts lattice points under a *line* in $O(\log a)$, while approximating the *convex* hyperbola $y = a/x$ by linear chords hits the classical $a^{1/3}$ wall.

## 1.3 Summary of Contributions and Paper Organization

- Bulletized map of Sections 2–8, keeping strict epistemic separation between:
  - **Proved & machine-checked theorems** (Section 3, Section 7 soundness, Section 6 comparator equivalence),
  - **Controlled empirical findings** (Sections 4–6, Section 7 scaling),
  - **Heuristics and open gaps** (Poisson curvature constant audit, $2^{2n/3}$ vs. $4^n$ universal gap, CDCL / tensor-network comparisons in Section 8).
