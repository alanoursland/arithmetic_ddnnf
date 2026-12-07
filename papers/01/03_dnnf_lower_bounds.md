# Section 3: Exponential DNNF Lower Bounds for Universal Multiplication and Squaring

*(Draft sketch for Paper 01. Canonical proof: `theory/essential_certificates_lower_bound.md`; Lean 4 mechanization: `lean/ArithmeticDdnnf/`.)*

---

## 3.1 Main Theorems (Two Complementary Methods)

We prove unconditional exponential wire lower bounds for *arbitrary-fan-in, unstructured, non-deterministic* DNNFs with arbitrary auxiliary variables $W$ (independent of determinism, vtree/structuredness, or encoding) via two complementary methods:

**Theorem 1 (Sharp $\Omega(2^n)$ Wire Lower Bounds via Sidon Sets).** *For any arbitrary-fan-in DNNF $C$ with arbitrary auxiliaries $W$:*
- *Unsigned squaring ($S_n : X^2 = Z$, $n \ge 1$):* $|E(C)| \ge 2^n = \Omega(2^n)$.
- *Universal multiplication ($M_n : XY = Z$, $n \ge 3$):* $|E(C)| \ge 2^{n - 3} = \Omega(2^n)$.

*(For unbounded-fan-in simple DAGs with $|E(C)| \le |V(C)|^2$, these imply node lower bounds $\Omega(2^{n/2})$.)*

**Theorem 2 (Operand-Balanced Rectangle Bounds for Full Unconditioned $M_n$ and $S_n$).** *Under any variable partition $V = A \sqcup B$ balanced on the operand bits ($m_A, m_B \in [2n/3, 4n/3]$ for $M_n$, or $[n/3, 2n/3]$ for $S_n$), every monochromatic rectangle $R \subseteq M_n^{-1}(1)$ has size at most $2^{\lfloor 4n/3 \rfloor}$ and every $R \subseteq S_n^{-1}(1)$ has size at most $2^{\lfloor 2n/3 \rfloor}$ (both sharp). Covering $U$-essential models without global smoothing yields, for all $n \ge 1$ (resp. $n \ge 2$),*
$$|E(C)| \ge \frac{(2^n - 1)^2}{2 \cdot 2^{\lfloor 4n/3 \rfloor}} = \Omega\!\left(2^{2n/3}\right) \quad (M_n), \qquad |E(C)| \ge \frac{2^n}{2 \cdot 2^{\lfloor 2n/3 \rfloor}} = \Omega\!\left(2^{n/3}\right) \quad (S_n).$$

- **Why keep both:** Theorem 1 delivers the stronger $\Omega(2^n)$ wire exponent (via a DNNF-to-Minkowski bridge to Jukna's Sidon-set theorem plus a new mod-4 inverse restriction for $M_n$), whereas Theorem 2 establishes a sharp **per-rectangle size bound** across *every* balanced partition of the full unconditioned relation $M_n$ (which is not Sidon because rows of constant $X$ contain additive parallelograms) and covers $n = 1, 2$ explicitly.

## 3.2 Essential Coordinates and Trace-Local Smoothness

- **Definition ($U$-essential assignment):** For $U \subseteq V$ ($|U| = m \ge 2$), a model $\sigma \in f^{-1}(1)$ is *$U$-essential* if flipping any single bit in $U$ makes $f$ false.
  - For $M_n$: take $U = X \cup Y$ ($m = 2n$) and $S = \{XY = Z,\, X > 0,\, Y > 0\}$ ($|S| = (2^n - 1)^2$). Flipping $x_i$ changes $XY$ by $\pm 2^i Y \neq 0$; flipping $y_j$ changes $XY$ by $\pm 2^j X \neq 0$. (Zero operands are excluded because at $X = 0$ a certificate can omit $Y$.)
  - For $S_n$: take $U = X$ ($m = n$) and $S = S_n^{-1}(1)$ ($|S| = 2^n$), since $X \mapsto X^2$ is injective on $\{0, \dots, 2^n - 1\}$.
- **Step 1 (Forgetting & binarization without smoothing):** Replace all auxiliary literals in $W$ by $\top$ (preserving decomposability and computing $\exists W.\, C \equiv f$) and binarize into a binary DNNF $D$ with $|V(D)| \le 2|E(C)|$.
- **Step 2 (Full-support certificates & trace-local smoothness):** Any proof tree $T$ of $D$ satisfied by a $U$-essential $\sigma \in S$ must mention every $u \in U$ (otherwise flipping an unmentioned $u$ preserves $T$, contradicting essentiality). By $\land$-decomposability, every leaf of $T$ outside a sub-occurrence $g$ lies in a variable-disjoint sibling scope, so
  $$U_T(g) = \mathrm{Var}(D_g) \cap U.$$
  Thus every chosen $\lor$-edge along $T$ preserves operand-scope weight $|\mathrm{Var}(D_g) \cap U|$ *without* globally smoothing $D$.
- **Step 3 (Weighted balanced-gate cover on shared DAGs):** Walking down $T$ from weight $m$, following the chosen $\lor$-child and the heavier $\land$-child, stops at a gate $g$ with $|\mathrm{Var}(D_g) \cap U| \in [m/3, 2m/3]$. Because $g$ has nonempty variable scope ($\mathrm{Var}(D_g) \supseteq \mathrm{Var}(D_g) \cap U \neq \emptyset$), decomposability prevents $g$ from occurring twice in $T$; pairing $D_g$ with the union of its outside contexts yields a valid rectangle $R_g = P_g \times Q_g \subseteq f^{-1}(1)$ over $A_g = \mathrm{Var}(D_g)$ and $B_g = V \setminus A_g$. Hence at most $|V(D)| \le 2|E(C)|$ balanced rectangles cover $S$. *(In Lean 4, `DNNF.lean` formalizes this directly via an inductive `InContext` witness—no DAG unfolding required.)*

## 3.3 Integer-Determinant Rectangle Bound (Multiplication)

- Let $R = P \times Q \subseteq M_n^{-1}(1)$ be a nonempty rectangle with $m_A, m_B \in [2n/3, 4n/3]$. Write $x = x_A + x_B$, $y = y_A + y_B$, $z = z_A + z_B$ using original bit weights.
- **Alternating sum:** Over any $\alpha_1, \alpha_2 \in P$ and $\beta_1, \beta_2 \in Q$, the alternating sum of $(x_A + x_B)(y_A + y_B) = z_A + z_B$ cancels all single-side terms, leaving
  $$\Delta x_A \Delta y_B + \Delta y_A \Delta x_B = 0.$$
- **Elementary integer dichotomy (no $\mathbb{R}^2$ linear algebra):** Fix $(\alpha_0, \beta_0) \in P \times Q$, and set $u(\alpha) = (\Delta x_A, \Delta y_A)$, $v(\beta) = (\Delta x_B, \Delta y_B)$ relative to $(\alpha_0, \beta_0)$.
  1. *One side constant:* If $u \equiv (0,0)$, then fixing $\beta_0$ uniquely determines $z_A = (x_A + x_B)(y_A + y_B) - z_B$, so $|P| = 1$ and $|R| = |Q| \le 2^{m_B} \le 2^{\lfloor 4n/3 \rfloor}$ (symmetrically if $v \equiv (0,0)$).
  2. *Both sides vary:* Pick $u_1 = u(\alpha_1) \neq (0,0)$ and $v_1 = v(\beta_1) \neq (0,0)$. Combining $u_{1x} v_y + u_{1y} v_x = 0$ and $u_x v_y + u_y v_x = 0$ yields $D \cdot v_x = 0$ and $D \cdot v_y = 0$ for the integer determinant $D = u_{1x} u_y - u_{1y} u_x$. Evaluating at $v_1$ forces $D = 0$, so $u_{1x} u_y(\alpha) = u_{1y} u_x(\alpha)$ on $P$ and $u_{1x} v_y(\beta) = -u_{1y} v_x(\beta)$ on $Q$.
     - If $u_{1x} \neq 0$, then the $n$ bits of $X$ alone uniquely determine $Y$ (and hence $Z$) on both sides simultaneously, giving $|R| \le 2^n \le 2^{\lfloor 4n/3 \rfloor}$.
     - If $u_{1x} = 0$, then $u_{1y} \neq 0$, and symmetrically the $n$ bits of $Y$ alone determine $(X, Y, Z)$, again giving $|R| \le 2^n \le 2^{\lfloor 4n/3 \rfloor}$.
- **Union bound:** $(2^n - 1)^2 \le |V(D)| \cdot 2^{\lfloor 4n/3 \rfloor} \le 2|E(C)| \cdot 2^{\lfloor 4n/3 \rfloor}$.

## 3.4 Cross-Term Rectangle Bound (Squaring)

- For $R = P \times Q \subseteq S_n^{-1}(1)$ with $m_A, m_B \le \lfloor 2n/3 \rfloor$, the alternating sum of $(x_A + x_B)^2 = z_A + z_B$ gives
  $$2\,\Delta x_A\,\Delta x_B = 0.$$
- Since $\mathbb{Z}$ has no zero divisors, either $x_A$ is constant on $P$ or $x_B$ is constant on $Q$. Output injectivity ($z_A = (x_A + x_B)^2 - z_B$) makes the constant side a singleton, so $|R| \le 2^{\lfloor 2n/3 \rfloor}$. Covering all $2^n$ models yields Theorem 2.

## 3.5 Sharp $\Omega(2^n)$ Bounds via Minkowski / Sidon Sets

- **DNNF-to-Minkowski bridge on isolated models (`SidonLowerBound.lean`):**
  - First forget auxiliaries $W$ and condition any fixed bits (both operations preserve decomposability and never increase $|E(C)|$; Darwiche 2001; Darwiche & Marquis 2002).
  - Suppose every surviving model $\sigma$ is *isolated* under single-bit flips of all free variables. Interpret each gate as a subset of $\mathbb{Z}^3$: positive literal $v_i \mapsto \{e_i\}$ (positional bit weight), negative literal and $\top \mapsto \{0\}$, $\bot \mapsto \emptyset$, $\lor \mapsto \cup$, $\land \mapsto +$ (Minkowski sum). By isolation and decomposability, the root computes the exact shifted integer-tuple set $A$.
  - **Direct wire injection (sharpening Jukna 2017, §3):** Call a gate *heavy* if its Minkowski set has $\ge 2$ elements. If $A$ is **Sidon** ($a + b = c + d \implies \{a, b\} = \{c, d\}$), then every heavy gate contributes to $A$ under a *unique* translation shift, and every heavy $\land$-gate has at least one heavy child. Descending from the root to the first non-heavy $\lor$-child wire charges each $a \in A$ injectively to an $\lor$-gate wire of $C$, giving $|A| \le |E(C)|$ directly (saving a factor of 2 over binary-gate counting).
- **Squaring ($S_n$, $n \ge 1$):** Every model of $X^2 = Z$ is isolated, and the integer parabola $\{(x, 0, x^2) : 0 \le x < 2^n\}$ is Sidon ($u + v = s + t$ and $u^2 + v^2 = s^2 + t^2 \implies \{u, v\} = \{s, t\}$), yielding $|E(C)| \ge 2^n$.
- **Multiplication ($M_n$, $n \ge 3$) via mod-4 inverse restriction:** Fix $x_{n-1} = 0$, $x_1 = 0$, $x_0 = 1$ ($0 < x < 2^{n-1},\; x \equiv 1 \pmod 4$) and $z_0 = 1, z_1 = \dots = z_{n-1} = 0$ ($xy \equiv 1 \pmod{2^n}$). Each of the $2^{n-3}$ allowed $x$ has a unique odd inverse $y \bmod 2^n$, so all $2^{n-3}$ surviving models are isolated.
  - *Sidon proof:* Any additive parallelogram $(h_1, k_1), (h_2, k_2)$ with $h_1, h_2 \neq 0$ satisfies $h_1 k_2 + h_2 k_1 = 0$ from the product coordinate. From $x_1 y_1 \equiv x_2 y_2 \equiv 1 \pmod{2^n}$, we have $x_1 x_2 k_i \equiv -h_i \pmod{2^n}$. Since $0 < |h_i| < 2^{n-1}$, $r_i = v_2(h_i) \le n - 2$, so dividing by $2^{r_i}$ leaves a congruence modulo $4$: $x_1 x_2 K_i \equiv -H_i \pmod 4$. Because $x_1 \equiv x_2 \equiv 1 \pmod 4$, $K_i \equiv -H_i \pmod 4$ with $H_i$ odd. Dividing $h_1 k_2 + h_2 k_1 = 0$ by $2^{r_1 + r_2}$ gives $H_1 K_2 + H_2 K_1 \equiv -2 H_1 H_2 \equiv 2 \pmod 4$, contradiction!
  - Hence $|E(C)| \ge 2^{n-3}$ for all $n \ge 3$.

## 3.6 Sharpness, Lean 4 Mechanization, and Relation to Prior Work

- **Exhaustive biclique sharpness (`results/rectangle_audit.json`):** Enumerating all balanced partitions confirms the per-rectangle bounds of Theorem 2 are exact:
  - $M_n$: max rectangle $= 2, 4, \mathbf{16}$ at $n = 1, 2, 3$ (matching $2^{\lfloor 4n/3 \rfloor} = 2, 4, \mathbf{16}$).
  - $S_n$: max rectangle $= \mathbf{2, 4, 4, 8}$ at $n = 2, 3, 4, 5$ (matching $2^{\lfloor 2n/3 \rfloor} = \mathbf{2, 4, 4, 8}$).
- **Lean 4 formalization (`lean/ArithmeticDdnnf/`):** Core Lean 4.36.0 (zero Mathlib, ~6s `lake build`, axioms restricted to `propext`, `Classical.choice`, `Quot.sound`) machine-checks **both** Theorem 1 (`SidonLowerBound.lean`: `multiplication_sidon_lower_bound`, `squaring_sidon_lower_bound`) and Theorem 2 (`MultiDAG.lean`, `LowerBound.lean`, `DNNF.lean`, `RectangleBounds.lean`: `multiplication_multidag_lower_bound`, `squaring_multidag_lower_bound`) end-to-end for arbitrary-fan-in DNNF wire count `C.wireCount`.
- **Relation to prior work:**
  - *DNNF rectangle-cover framework:* Theorem 2 specializes the multi-partition balanced-rectangle cover of Bova, Capelli, Mengel, and Slivovsky (IJCAI 2016, Theorems 1 & 6)—itself building on Pipatsrisawat & Darwiche (AAAI 2008, 2010), Beame & Liew (UAI 2015), and Raz & Yehudayoff (2009)—together with linear-time existential forgetting in DNNF (Darwiche, JACM 2001; Darwiche & Marquis, JAIR 2002). Our trace-local smoothness step on $U$-essential models is a modest refinement removing the $O(n)$ global-smoothing loss (Darwiche 2001; Shih et al. 2019).
  - *Minkowski / Sidon circuits:* Theorem 1 builds on Jukna's Sidon-set lower bound for Minkowski circuits (American Mathematical Monthly 124(8), 2017, §3; antecedents in Schnorr and Gashkov–Sergeev), bridged to arbitrary-fan-in DNNFs with existential auxiliaries and paired with our mod-4 inverse restriction for multiplication.
  - *Arithmetic complexity in weaker models:* Prior exponential bounds for multiplication target strictly weaker classes—OBDDs for the middle bit (Bryant 1991; Woelfel 2005) and for the *graph* of multiplication (Sawitzki; Bollig, IPL 2008 & Inf. Comput. 2011), deterministic FBDDs (Ponzio 1998; Bollig & Woelfel, STOC 2001), restricted nondeterministic read-once branching programs (Bollig 2001; Bollig & Woelfel 2002), and sequential branching-program time-space tradeoffs for graphs of arithmetic functions (Mansour, Nisan & Tiwari 1990/1993; Sauerhoff & Woelfel, STOC 2003). None of these implies a lower bound for unstructured, non-deterministic DNNF.
  - *Single-bit direction:* Since conditioning ($z_i = 1$) and forgetting ($Z \setminus \{z_i\}$) preserve DNNF without increasing wires, $\mathrm{wire}_{\mathrm{DNNF}}(\mathrm{MULT}_{i,n}) \le \mathrm{wire}_{\mathrm{DNNF}}(M_n)$. Thus a general-DNNF bound for a single product bit would imply one for $M_n$, but not vice versa; we are unaware of any general-DNNF lower bound for an individual product bit, and our proofs leave that problem open. Similarly, because DNNF lacks poly-time conjunction ($\mathbf{\land BC}$, Darwiche & Marquis 2002), multiplication and squaring bounds are independent in DNNF.
