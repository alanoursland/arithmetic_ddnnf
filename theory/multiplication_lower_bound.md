# Exponential DNNF Lower Bound for Universal Integer Multiplication

**Status:** Complete mathematical proof audited for gaps; literature novelty check in progress (see Section 5).  
**Update:** A sharper smoothing-free version removing the $1/n$ factor ($\Omega(2^{2n/3})$ for multiplication and $\Omega(2^{n/3})$ for squaring via trace-local smoothness on $U$-essential certificates) is recorded separately in [essential_certificates_lower_bound.md](essential_certificates_lower_bound.md).

---

## 1. Definitions and Size Conventions

Let $n \ge 1$. Let $X = \{x_0, \dots, x_{n-1}\}$, $Y = \{y_0, \dots, y_{n-1}\}$, and $Z = \{z_0, \dots, z_{2n-1}\}$ be pairwise disjoint sets of Boolean variables, with $U := X \cup Y$ ($|U| = 2n$) and $V := X \cup Y \cup Z$ ($|V| = 4n$).

For any assignment $\sigma \in \{0,1\}^V$, define the unsigned integers
$$x(\sigma) := \sum_{i=0}^{n-1} \sigma(x_i) 2^i, \qquad y(\sigma) := \sum_{i=0}^{n-1} \sigma(y_i) 2^i, \qquad z(\sigma) := \sum_{k=0}^{2n-1} \sigma(z_k) 2^k.$$

The **universal $n$-bit integer multiplication relation** $M_n : \{0,1\}^V \to \{0,1\}$ is
$$M_n(\sigma) = 1 \iff x(\sigma) \cdot y(\sigma) = z(\sigma).$$
Because $0 \le x(\sigma) y(\sigma) \le (2^n - 1)^2 < 2^{2n}$, every pair $(x, y) \in \{0, \dots, 2^n - 1\}^2$ has a unique $2n$-bit product $z$, so
$$|M_n^{-1}(1)| = 2^{2n}.$$

### Circuit Model and Size Convention
A **Decomposable Negation Normal Form (DNNF)** circuit $C$ over variables $V \cup W$ (where $W$ is any finite set of auxiliary variables disjoint from $V$) is a rooted directed acyclic graph whose leaves are labeled by constants $\{\top, \bot\}$ or literals over $V \cup W$, and whose internal gates are labeled by $\land$ or $\lor$, such that for every $\land$-gate $g$ with children $c_1, \dots, c_d$, the variable sets $\mathrm{Var}(C_{c_1}), \dots, \mathrm{Var}(C_{c_d})$ of the subcircuits rooted at its children are pairwise disjoint.

We measure circuit size by the **number of edges (wires)** $|E(C)|$, which is the standard explicit circuit-size convention in knowledge compilation (e.g., Bova et al. 2016) and equals node count up to a constant factor for bounded-fan-in circuits. (For unbounded-fan-in node count $|V(C)|$, note that $|E(C)| \le |V(C)|^2$, yielding the immediate corollary $|V(C)| = \Omega(2^{n/3}/\sqrt{n})$.)

---

## 2. Main Theorem

> **Theorem 1 (Exponential DNNF Lower Bound for $M_n$).**
> Let $n \ge 1$, and let $C$ be any DNNF circuit over $V \cup W$ (for any finite set of auxiliary variables $W$) such that $\exists W.\, C \equiv M_n$. Then
> $$|E(C)| \ge \frac{2^{2n/3} - 8n}{2n + 2} = \Omega\!\left(\frac{2^{2n/3}}{n}\right).$$

The bound applies to **arbitrary** DNNFs—without assuming determinism (d-DNNF), structuredness (vtree/SDD), decision structure, or any restriction on the auxiliary encoding $W$.

---

## 3. Proof

### Lemma 1 (Existential Forgetting)
*There exists a DNNF $C'$ over $V$ (with no auxiliary variables and no $\top$/$\bot$ constants) computing $M_n$ such that $|E(C')| \le |E(C)|$.*

**Proof.** By Darwiche (2001), replacing every literal $w$ and $\neg w$ ($w \in W$) in $C$ by $\top$ produces a DNNF computing $\exists W.\, C \equiv M_n$: existential quantification distributes over $\lor$ and, by decomposability, over $\land$ (since each $w \in W$ occurs in at most one child of any $\land$-gate). Standard bottom-up constant simplification ($\top \land \phi \mapsto \phi$, $\bot \lor \phi \mapsto \phi$, $\bot \land \phi \mapsto \bot$, $\top \lor \phi \mapsto \top$) eliminates all $\top, \bot$ leaves (since $M_n$ is non-constant for $n \ge 1$) without increasing $|E(\cdot)|$ or violating decomposability. $\square$

---

### Lemma 2 (Binarization and $U$-Smoothing)
*A DNNF $C'$ over $V$ is **$U$-smooth** if every $\lor$-gate $g$ has $\mathrm{Var}(C'_c) \cap U = \mathrm{Var}(C'_{c'}) \cap U$ for all children $c, c'$ of $g$, and the root $r$ satisfies $\mathrm{Var}(C'_r) \cap U = U$. From $C'$, one can construct a binary-fan-in, $U$-smooth DNNF $C''$ computing $M_n$ with*
$$|V(C'')| \le (2n + 2)\,|E(C')| + 8n.$$

**Proof.**
1. **Binarization:** Replace each internal gate of fan-in $d \ge 3$ by a binary tree of $d - 1$ gates of the same type. This preserves decomposability and semantics. Let $C_{\mathrm{bin}}$ be the resulting binary DNNF. Every non-root node has at least one incoming edge, and binarizing a $d$-ary gate replaces $d$ edges with $2d - 2$ edges and adds $d - 2$ internal nodes; summing over all gates gives $|V(C_{\mathrm{bin}})| \le 2|E(C')|$ and the number of binary $\lor$-gates is $|V_\lor(C_{\mathrm{bin}})| \le |E(C')|$.
2. **$U$-Smoothing:** Create $2n$ shared tautology gadgets $t_u := (u \lor \neg u)$ for each $u \in U$, costing $3 \cdot 2n = 6n$ nodes. Process $C_{\mathrm{bin}}$ bottom-up: at each binary $\lor$-gate $g = c_1 \lor c_2$, let $S_1 = \mathrm{Var}(c_1) \cap U$ and $S_2 = \mathrm{Var}(c_2) \cap U$. Pad $c_1$ with a binary $\land$-chain of $\{t_u : u \in S_2 \setminus S_1\}$ and $c_2$ with $\{t_u : u \in S_1 \setminus S_2\}$. Because $S_2 \setminus S_1$ and $S_1 \setminus S_2$ are disjoint subsets of $U$, $|S_2 \setminus S_1| + |S_1 \setminus S_2| \le |U| = 2n$, so each binary $\lor$-gate adds at most $2n$ binary $\land$-nodes. Finally, pad the root with at most $2n$ binary $\land$-nodes so its $U$-scope equals $U$. Every added $\land$-node conjoins disjoint variables, preserving decomposability. Thus
$$|V(C'')| \le |V(C_{\mathrm{bin}})| + 2n\,|V_\lor(C_{\mathrm{bin}})| + 6n + 2n \le (2n + 2)\,|E(C')| + 8n. \qquad \square$$

---

### Lemma 3 (Weighted Balanced-Rectangle Cover)
*For any $U$-smooth binary DNNF $C''$ computing $M_n$, there exists a family $\{R_g\}_{g \in \mathcal{G}}$ of at most $|V(C'')|$ combinatorial rectangles over $V$ such that:*
1. *$M_n^{-1}(1) = \bigcup_{g \in \mathcal{G}} R_g$, and*
2. *each $R_g = P_g \times Q_g$ is defined over a partition $V = A_g \sqcup B_g$ satisfying*
$$\frac{2n}{3} \le |A_g \cap U| \le \frac{4n}{3} \quad \text{and} \quad \frac{2n}{3} \le |B_g \cap U| \le \frac{4n}{3}.$$

**Proof.** For each gate $g \in V(C'')$, define $A_g := \mathrm{Var}(C''_g)$, $B_g := V \setminus A_g$, and $W(g) := |A_g \cap U|$. Let $\mathcal{G} := \{g \in V(C'') : \frac{2n}{3} \le W(g) \le \frac{4n}{3}\}$; clearly $|\mathcal{G}| \le |V(C'')|$.

A **proof tree** (certificate) $T$ of $C''$ is a tree obtained from the root $r$ by selecting one child at each $\lor$-gate and both children at each $\land$-gate. An assignment $\sigma \in \{0,1\}^V$ satisfies $C''$ if and only if $\sigma$ satisfies all leaves of some proof tree $T$ of $C''$.

For each $g \in \mathcal{G}$, define:
- $P_g := \{\alpha \in \{0,1\}^{A_g} : \alpha \text{ satisfies } C''_g\}$,
- $Q_g := \{\beta \in \{0,1\}^{B_g} : \text{there exists a proof tree } T \text{ of } C'' \text{ containing } g \text{ whose leaves outside } T_g \text{ are satisfied by } \beta\}$,
- $R_g := P_g \times Q_g \subseteq \{0,1\}^V$.

**Soundness ($R_g \subseteq M_n^{-1}(1)$):** Let $\alpha \in P_g$ (witnessed by a proof tree $T_{\mathrm{in}}$ of $C''_g$) and $\beta \in Q_g$ (witnessed by a proof tree $T$ of $C''$ containing $g$). Every $\land$-gate $a$ on the path from the root of $T$ to $g$ has its sibling subcircuit disjoint from $\mathrm{Var}(C''_g) = A_g$ by decomposability of $C''$. Therefore every leaf of $T$ outside $T_g$ mentions only variables in $B_g$, while every leaf of $T_{\mathrm{in}}$ mentions only variables in $A_g$. Replacing $T_g$ with $T_{\mathrm{in}}$ in $T$ produces a valid proof tree $T'$ of $C''$ all of whose leaves are satisfied by $\alpha \cup \beta$. Hence $C''(\alpha \cup \beta) = 1$, i.e., $\alpha \cup \beta \in M_n^{-1}(1)$.

**Coverage ($M_n^{-1}(1) \subseteq \bigcup_{g \in \mathcal{G}} R_g$):** Let $\sigma \in M_n^{-1}(1)$ and fix a proof tree $T$ of $C''$ satisfied by $\sigma$. Walk down $T$ starting at the root $r$ (where $W(r) = 2n > \frac{4n}{3}$):
- At an $\lor$-node $v$ with chosen child $c$ in $T$, $U$-smoothness gives $W(c) = W(v)$; move to $c$.
- At an $\land$-node $v$ with children $c_1, c_2$, decomposability gives $W(v) = W(c_1) + W(c_2)$; move to a child maximizing $W(\cdot)$, which satisfies $W(c_i) \ge W(v)/2$.

Stop at the first node $u^*$ in $T$ with $W(u^*) \le \frac{4n}{3}$. Because leaves have $W(\ell) \le 1 \le \frac{4n}{3}$, this walk terminates at some gate $g = g(u^*)$. Its parent $p$ in $T$ must be an $\land$-node with $W(p) > \frac{4n}{3}$, so $W(g) \ge W(p)/2 > \frac{2n}{3}$. Thus $g \in \mathcal{G}$, and since $\sigma|_{A_g}$ satisfies $T_{u^*}$ (hence $C''_g$) and $\sigma|_{B_g}$ satisfies $T \setminus T_{u^*}$, we have $\sigma \in P_g \times Q_g = R_g$. Finally, $|B_g \cap U| = 2n - W(g) \in [\frac{2n}{3}, \frac{4n}{3}]$. $\square$

---

### Lemma 4 (Partial Outputs Are Determined by Partial Operands)
*Let $R = P \times Q \subseteq M_n^{-1}(1)$ be a nonempty rectangle over partition $V = A \sqcup B$. Define partial integer values*
$$x_A(\alpha) = \sum_{x_i \in A \cap X} \alpha(x_i) 2^i, \quad y_A(\alpha) = \sum_{y_j \in A \cap Y} \alpha(y_j) 2^j, \quad z_A(\alpha) = \sum_{z_k \in A \cap Z} \alpha(z_k) 2^k,$$
*and analogously $x_B(\beta), y_B(\beta), z_B(\beta)$. Then the maps $\alpha \mapsto (x_A(\alpha), y_A(\alpha))$ on $P$ and $\beta \mapsto (x_B(\beta), y_B(\beta))$ on $Q$ are injective.*

**Proof.** Fix any $\beta_0 \in Q$. For every $\alpha \in P$, $(\alpha, \beta_0) \in M_n^{-1}(1)$ implies
$$z_A(\alpha) = (x_A(\alpha) + x_B(\beta_0))(y_A(\alpha) + y_B(\beta_0)) - z_B(\beta_0).$$
By uniqueness of binary representation, $(x_A(\alpha), y_A(\alpha))$ uniquely determines $\alpha|_{A \cap X}$, $\alpha|_{A \cap Y}$, and $z_A(\alpha)$ (hence $\alpha|_{A \cap Z}$), so it uniquely determines $\alpha \in \{0,1\}^A$. Injectivity on $Q$ is symmetric. $\square$

---

### Lemma 5 (Size Bound on $U$-Balanced Rectangles)
*Every $U$-balanced rectangle $R = P \times Q \subseteq M_n^{-1}(1)$ satisfies $|R| \le 2^{4n/3}$.*

**Proof.** If $R = \emptyset$, the bound is trivial. Otherwise let $m_A = |A \cap U|$ and $m_B = |B \cap U|$, so $m_A + m_B = 2n$ and $m_A, m_B \le \frac{4n}{3}$.

For any $\alpha_1, \alpha_2 \in P$ and $\beta_1, \beta_2 \in Q$, all four combinations $(\alpha_i, \beta_j)$ satisfy
$$(x_A(\alpha_i) + x_B(\beta_j))(y_A(\alpha_i) + y_B(\beta_j)) = z_A(\alpha_i) + z_B(\beta_j).$$
Taking the alternating sum $(1,1) - (1,2) - (2,1) + (2,2)$ cancels all $z_A$, $z_B$, $x_A y_A$, and $x_B y_B$ terms, yielding
$$\bigl(x_A(\alpha_1) - x_A(\alpha_2)\bigr)\bigl(y_B(\beta_1) - y_B(\beta_2)\bigr) + \bigl(y_A(\alpha_1) - y_A(\alpha_2)\bigr)\bigl(x_B(\beta_1) - x_B(\beta_2)\bigr) = 0.$$

Define the difference-vector subspaces of $\mathbb{R}^2$:
$$V_A := \mathrm{span}_{\mathbb{R}}\bigl\{(x_A(\alpha_1) - x_A(\alpha_2),\; y_A(\alpha_1) - y_A(\alpha_2)) : \alpha_1, \alpha_2 \in P\bigr\},$$
$$V_B := \mathrm{span}_{\mathbb{R}}\bigl\{(y_B(\beta_1) - y_B(\beta_2),\; x_B(\beta_1) - x_B(\beta_2)) : \beta_1, \beta_2 \in Q\bigr\}.$$
The alternating-sum identity states that $V_A \perp V_B$ in $\mathbb{R}^2$, hence $\dim(V_A) + \dim(V_B) \le 2$.

- **Case 1 ($\dim V_A = 0$ or $\dim V_B = 0$):** If $\dim V_A = 0$, then $(x_A(\alpha), y_A(\alpha))$ is constant on $P$, so $|P| = 1$ by Lemma 4, while $|Q| \le 2^{m_B} \le 2^{4n/3}$ (also by Lemma 4). Thus $|R| = |P|\cdot|Q| \le 2^{4n/3}$. The case $\dim V_B = 0$ is symmetric.
- **Case 2 ($\dim V_A = \dim V_B = 1$, axis-aligned):** If $V_A = \mathrm{span}\{(1,0)\}$ and $V_B = \mathrm{span}\{(0,1)\}$, then $y_A$ is constant on $P$ and $y_B$ is constant on $Q$. By Lemma 4, $|P| \le 2^{|A \cap X|}$ and $|Q| \le 2^{|B \cap X|}$, so $|R| \le 2^{|A \cap X| + |B \cap X|} = 2^n \le 2^{4n/3}$. The swapped axis case ($x_A, x_B$ constant) likewise gives $|R| \le 2^n$.
- **Case 3 ($\dim V_A = \dim V_B = 1$, non-axis-aligned):** There exists $c \in \mathbb{R} \setminus \{0\}$ such that $y_A(\alpha) - y_A(\alpha_0) = c\,(x_A(\alpha) - x_A(\alpha_0))$ for all $\alpha \in P$. Hence $x_A(\alpha)$ and $y_A(\alpha)$ uniquely determine each other on $P$, so by Lemma 4,
$$|P| \le \min\bigl(2^{|A \cap X|},\; 2^{|A \cap Y|}\bigr) \le 2^{(|A \cap X| + |A \cap Y|)/2} = 2^{m_A/2}.$$
Symmetrically, $V_B = V_A^\perp$ has slope $-1/c \neq 0$, giving $|Q| \le 2^{m_B/2}$. Therefore
$$|R| = |P| \cdot |Q| \le 2^{(m_A + m_B)/2} = 2^n \le 2^{4n/3}.$$

In all cases, $|R| \le 2^{4n/3}$. $\square$

---

### Proof of Theorem 1
Combining Lemmas 1–5, $M_n^{-1}(1)$ has size $2^{2n}$ and is covered by at most $|V(C'')| \le (2n + 2)|E(C)| + 8n$ rectangles, each of size at most $2^{4n/3}$. Therefore
$$(2n + 2)|E(C)| + 8n \ge \frac{2^{2n}}{2^{4n/3}} = 2^{2n/3},$$
which rearranges to $|E(C)| \ge \frac{2^{2n/3} - 8n}{2n + 2} = \Omega(2^{2n/3}/n)$. $\square$

---

## 4. Audit Notes & Structural Observations

1. **Why $U$-smoothing is necessary in Lemma 3:** In an *unsmoothed* DNNF, an $\lor$-gate $v = v_1 \lor v_2$ can have $W(v) > \frac{4n}{3}$ while the specific child $v_i$ chosen by a proof tree drops abruptly to $W(v_i) < \frac{2n}{3}$. $U$-smoothing eliminates this jump at the cost of a factor of $(2n + 2)$, which is the sole source of the $1/n$ factor.
2. **Tightness of Case 1 vs. Cases 2–3:** Cases 2 and 3 both yield the much stronger bound $|R| \le 2^n$. Only Case 1 reaches $2^{4n/3}$, and the threshold $\tau = \frac{2}{3}$ uniquely minimizes $\max(2\tau, 2 - \tau) = \frac{4}{3}$ for a binary split.
3. **What the theorem does *not* say:**
   - It applies to the **universal** relation $M_n(X, Y, Z)$, **not** to instance-specific factoring $XY = a$ (whose projected d-DNNF over $X, Y$ for a semiprime $a$ has size $O(n)$).
   - It does **not** contradict subexponential `#SAT` or tensor-network factoring: exact counting via algebraic cancellation or tensor contraction does not materialize a decomposable Boolean representation of all $2^{2n}$ solutions.
4. **Comparison with ModeNexus empirical baseline (`results/baseline_add_vs_mul.json`):**
   - Universal ripple-carry addition (`interleaved`) scales **strictly linearly**: $\text{nodes}(n) = 20n - 3$, $\text{edges}(n) = 32n - 12$ for $n = 2 \dots 8$.
   - Universal schoolbook multiplication (`minfill`) grows exponentially: 56 ($n=2$), 185 ($n=3$), 603 ($n=4$), 2,243 ($n=5$), 8,568 ($n=6$) nodes. Dividing by $4^n = 2^{2n}$ yields `nodes / 4^n` = 3.50, 2.89, 2.36, 2.19, 2.09—converging toward $\approx 2.0 \cdot 4^n$ as the zero-operand fraction $(2^{n+1} - 1)/4^n$ vanishes.
   - **Theoretical–empirical gap:** Theorem 1 establishes an unconditional floor of $\Omega(2^{2n/3}/n)$ ($\approx 1.59^n$), whereas schoolbook DPLL compilation sits at the trivial $\Theta(4^n)$ ceiling. Whether *any* alternative encoding, variable order, or compiler architecture can pull the empirical growth base meaningfully below $4$—or whether the true DNNF complexity of $M_n$ is closer to $2^n$ or $2^{2n}$—is a central open question for the empirical program.

---

## 5. Literature Positioning (Preliminary)

- **Bova, Capelli, Mengel, Slivovsky (IJCAI 2016 / JAIR 2016),** *Knowledge Compilation Meets Communication Complexity*: Establishes the general framework reducing DNNF size to balanced rectangle covers (and d-DNNF size to balanced rectangle partitions). Lemma 3 above is a weighted specialization of their rectangle-cover reduction, weighting only the $2n$ operand bits $U$ while giving the $2n$ output bits $Z$ weight $0$.
- **Bryant (1991), Bollig & Woelfel (2001), Bollig & Sauerhoff (2000/2006):** Establish exponential lower bounds (up to $\Omega(2^{n/4})$ for BP1s and $2^{\Omega(n/\log n)}$ for restricted nondeterministic read-once branching programs) for the **single middle output bit** $\mathrm{MUL}_{n-1,n}$ of integer multiplication.
- **Why the full relation $M_n(X, Y, Z)$ is cleaner:** Knowing all $2n$ output bits yields the exact integer identity $(x_A + x_B)(y_A + y_B) = z_A + z_B$, enabling the elementary alternating-sum / orthogonal-subspace proof in Lemma 5 without universal hashing or discrepancy machinery, while holding for *unrestricted* DNNFs (strictly stronger than OBDDs, FBDDs, and read-once branching programs).
- **Remaining check before publication:** Verify whether this exact orthogonal-subspace argument for the full multiplication graph $M_n(X, Y, Z)$ in DNNF has appeared in subsequent knowledge-compilation or communication-complexity papers (e.g., Capelli, Mengel, Slivovsky, Beame–Liew, or pseudo-Boolean / arithmetic compilation literature).
