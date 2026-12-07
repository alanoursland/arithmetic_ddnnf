# Removing Smoothing Through Essential Operand Certificates

**Status:** Independent proof proposal audited for mathematical soundness (see also [multiplication_lower_bound.md](multiplication_lower_bound.md), preserved intact for comparison). The core binary-DNNF lower bounds, rectangle bounds, and trace-local smoothness lemmas are machine-checked in Lean 4 ([lean/ArithmeticDdnnf/LowerBound.lean](../lean/ArithmeticDdnnf/LowerBound.lean)); the arbitrary-fan-in binarization step ($|V(D)| \le 2|E(C)|$) and literature novelty audit remain outside Lean.

## Result

Under the explicit wire-size convention ($|E(C)|$ = number of edges/wires), any DNNF $C$ with arbitrary auxiliary variables $W$ whose existential projection equals universal $n$-bit integer multiplication ($M_n : XY = Z$) satisfies, for all $n \ge 1$,

$$|E(C)| \ge \frac{(2^n - 1)^2}{2 \cdot 2^{\lfloor 4n/3 \rfloor}} = \Omega\!\left(2^{2n/3}\right).$$

The gain over the $U$-smoothed proof in [multiplication_lower_bound.md](multiplication_lower_bound.md) is a factor of $n$: global smoothing is unnecessary when covering only assignments with nonzero operands, which still number $(2^n - 1)^2$.

The same argument yields an explicit wire lower bound for the graph of unsigned $n$-bit squaring ($S_n : X^2 = Z$, with $n$ input bits and $2n$ output bits):

$$|E(C)| \ge \frac{2^n}{2 \cdot 2^{\lfloor 2n/3 \rfloor}} = \Omega\!\left(2^{n/3}\right) \qquad (n \ge 2).$$

Neither result assumes determinism, a vtree/structuredness, or any specific arithmetic encoding. For unbounded-fan-in circuits without parallel wires, $|E(C)| \le |V(C)|^2$ additionally gives node bounds $\Omega(2^{n/3})$ and $\Omega(2^{n/6})$, respectively. Bounded-fan-in node size has the same asymptotic lower bound as wire size. *(Note: for $m \ge 4$, every balanced gate is strictly internal, tightening the denominator constant from $2$ to $1$.)*

---

## 1. Essential Coordinates Force Full Certificates

Let $f$ be a Boolean function over $V$, and let $U \subseteq V$ be a subset of $m \ge 2$ variables. Call a satisfying assignment $\sigma$ **$U$-essential** if flipping any single bit in $U$ while keeping all other bits fixed makes $f$ false. Let $S$ be any set of such assignments.

A proof tree of an NNF selects one child at $\lor$-gates and all children at $\land$-gates; its leaves form a conjunction implying $f$. A proof tree satisfied by a $U$-essential assignment must mention every variable in $U$: otherwise flipping an unmentioned bit preserves all tree leaves, contradicting essentiality.

- **Multiplication ($M_n$):** Take $U = X \cup Y$ ($m = 2n$) and $S = \{XY = Z,\; X > 0,\; Y > 0\}$ ($|S| = (2^n - 1)^2$). Flipping $x_i$ changes the product by $\pm 2^i Y \neq 0$; flipping $y_j$ changes it by $\pm 2^j X \neq 0$. Hence every $\sigma \in S$ is $U$-essential. (Zero operands are excluded because at $X = 0$, a certificate may omit $Y$ completely.)
- **Squaring ($S_n$):** Take $U = X$ ($m = n$). Every satisfying assignment ($|S| = 2^n$) is $U$-essential because unsigned squaring is injective on $\{0, \dots, 2^n - 1\}$, including $X = 0$.

---

## 2. Trace-Local Smoothness Without Modifying the Circuit

First forget auxiliaries $W$ by replacing their literals with $\top$ and simplify constants. This preserves DNNF and does not increase wire count. Remove unary gates and unreachable gates, then binarize. As in the existing proof, the resulting binary DNNF $D$ has at most $2|E(C)|$ nodes. **No smoothing is performed.**

Fix a proof tree $T$ satisfied by a $U$-essential assignment $\sigma \in S$. For each occurrence of a gate $g$ in $T$, let $U_T(g)$ denote the operand variables actually mentioned in its selected subtree. Then

$$U_T(g) = \mathrm{Var}(D_g) \cap U.$$

**Proof.** The inclusion $U_T(g) \subseteq \mathrm{Var}(D_g) \cap U$ is immediate. For the reverse, every leaf of $T$ outside $g$'s subtree lies in a sibling of an $\land$-ancestor of $g$ in $T$. Decomposability makes that sibling's variable scope disjoint from $\mathrm{Var}(D_g)$. If a variable in $\mathrm{Var}(D_g) \cap U$ were omitted below $g$, it could occur nowhere in $T$, contradicting full operand support at the root. $\square$

Consequently, along $T$, every chosen $\lor$-edge preserves operand-scope weight $|\mathrm{Var}(D_g) \cap U|$ even though $D$ need not be globally smooth. Children of $\land$-gates have disjoint scopes, so their weights sum to their parent's weight.

Walk down $T$ starting at the root (weight $m$): at $\lor$-gates follow $T$'s selected child; at binary $\land$-gates follow a child of greatest operand weight. Stop at the first gate with weight $\le 2m/3$. Leaves have weight $\le 1 \le 2m/3$, so this terminates. The crossing occurs at an $\land$-gate, so the selected child has weight $> m/3$. Thus a gate $g$ with scope weight in $[m/3, 2m/3]$ lies on every such $T$.

*(This replaces global $U$-smoothing. It guarantees coverage of $S$, without claiming a balanced-gate cover of arbitrary models of an unsmoothed DNNF.)*

---

## 3. Shared-DAG Contexts Still Give One Rectangle per Gate

For each balanced gate $g \in \mathcal{G}$, set $A_g = \mathrm{Var}(D_g)$ and $B_g = V \setminus A_g$. Let $P_g$ be all satisfying assignments of $D_g$ on $A_g$, and let $Q_g$ consist of assignments on $B_g$ satisfying the outside leaves of some root proof tree containing $g$.

All outside leaves mention only $B_g$ by the $\land$-sibling decomposability argument above. Substituting any satisfying proof of $D_g$ into any such context is sound; therefore $R_g = P_g \times Q_g \subseteq f^{-1}(1)$. Taking the union of contexts does not change the partition or introduce dependence on the choice of assignment in $P_g$.

A balanced gate has nonempty operand scope ($|\mathrm{Var}(D_g) \cap U| \ge m/3 > 0$), so it cannot occur twice in a single unfolded proof tree: two occurrences would diverge at an $\land$-ancestor whose child scopes would overlap. This justifies speaking of its outside context even when $D$ shares gates.

Every $\sigma \in S$ belongs to $R_g$ for some balanced gate $g \in \mathcal{G}$, and $|\mathcal{G}| \le |V(D)| \le 2|E(C)|$.

---

## 4. Multiplication: Integer-Determinant Rectangle Bound

Let $R = P \times Q \subseteq M_n^{-1}(1)$ be a nonempty rectangle over $V = A \sqcup B$ with $m_A = |A \cap (X \cup Y)|$ and $m_B = |B \cap (X \cup Y)|$ both in $[2n/3, 4n/3]$. Write $x = x_A + x_B$, $y = y_A + y_B$, and $z = z_A + z_B$ using original bit weights. For any $\alpha_1, \alpha_2 \in P$ and $\beta_1, \beta_2 \in Q$, taking the alternating sum of $(x_A + x_B)(y_A + y_B) = z_A + z_B$ cancels all single-side terms ($x_A y_A$, $x_B y_B$, $z_A$, $z_B$) and leaves

$$\Delta x_A \Delta y_B + \Delta y_A \Delta x_B = 0,$$

where $(\Delta x_A, \Delta y_A) = (x_A(\alpha_1) - x_A(\alpha_2),\, y_A(\alpha_1) - y_A(\alpha_2))$ and $(\Delta x_B, \Delta y_B) = (x_B(\beta_1) - x_B(\beta_2),\, y_B(\beta_1) - y_B(\beta_2))$.

No linear algebra over $\mathbb{R}^2$ is needed. Fix a base pair $(\alpha_0, \beta_0) \in P \times Q$, and write $u(\alpha) = (x_A(\alpha) - x_A(\alpha_0),\, y_A(\alpha) - y_A(\alpha_0))$ and $v(\beta) = (x_B(\beta) - x_B(\beta_0),\, y_B(\beta) - y_B(\beta_0))$. Every pair $(\alpha, \beta)$ satisfies $u_x v_y + u_y v_x = 0$. Pick any $\alpha_1 \in P$ with $u_1 = u(\alpha_1)$:

1. **One side has zero operand variation** (all $u(\alpha) = 0$, or symmetrically all $v(\beta) = 0$): fixing $\beta_0$, $z_A = (x_A + x_B)(y_A + y_B) - z_B$ is uniquely determined by $(x_A, y_A)$, so $|P| = 1$ and $|R| = |Q| \le 2^{m_B} \le 2^{\lfloor 4n/3 \rfloor}$ (and symmetrically if $v \equiv 0$).
2. **Both sides vary:** Pick $\alpha_1 \in P$ with $u_1 \neq (0, 0)$ and $\beta_1 \in Q$ with $v_1 \neq (0, 0)$. For any $\alpha \in P$ and $\beta \in Q$, combining $u_{1x} v_y + u_{1y} v_x = 0$ and $u_x v_y + u_y v_x = 0$ eliminates $v_x$ and $v_y$ via the integer determinant $D = u_{1x} u_y - u_{1y} u_x$:
   $$D \cdot v_x = 0, \qquad D \cdot v_y = 0.$$
   Evaluating at $\beta_1$ (where $v_{1x} \neq 0$ or $v_{1y} \neq 0$) forces $D = 0$, i.e., $u_{1x} u_y(\alpha) = u_{1y} u_x(\alpha)$ for every $\alpha \in P$; and by the same equation with $u_1$, $u_{1x} v_y(\beta) = -u_{1y} v_x(\beta)$ for every $\beta \in Q$.
   - If $u_{1x} \neq 0$: $x_A(\alpha)$ uniquely determines $y_A(\alpha)$ on $P$, and $x_B(\beta)$ uniquely determines $y_B(\beta)$ on $Q$. Hence the $n$ bits of $X$ alone uniquely determine all of $(X, Y, Z)$ across $R$, so $|R| \le 2^n \le 2^{\lfloor 4n/3 \rfloor}$.
   - If $u_{1x} = 0$, then $u_{1y} \neq 0$: symmetrically, the $n$ bits of $Y$ alone uniquely determine $(X, Y, Z)$ across $R$, so again $|R| \le 2^n \le 2^{\lfloor 4n/3 \rfloor}$.

Covering the $(2^n - 1)^2$ nonzero-operand models gives

$$(2^n - 1)^2 \le 2|E(C)| \cdot 2^{\lfloor 4n/3 \rfloor} \implies |E(C)| \ge \frac{(2^n - 1)^2}{2 \cdot 2^{\lfloor 4n/3 \rfloor}} = \Omega(2^{2n/3}).$$

---

## 5. Squaring: The Cross Term Forces One Side to Be Constant

Let $R = P \times Q \subseteq S_n^{-1}(1)$ be a nonempty rectangle over $V = A \sqcup B$. Write $x = x_A + x_B$ and $z = z_A + z_B$ using original bit weights. Applying the alternating sum to $(x_A + x_B)^2 = z_A + z_B$ over four independently selectable assignments gives

$$2\bigl(x_A(\alpha_1) - x_A(\alpha_2)\bigr)\bigl(x_B(\beta_1) - x_B(\beta_2)\bigr) = 0.$$

Since $\mathbb{Z}$ is an integral domain of characteristic $0$, either $x_A$ is constant on $P$ or $x_B$ is constant on $Q$. Fixing the other side gives $z_A = (x_A + x_B)^2 - z_B$, so $x_A$ uniquely determines $\alpha \in \{0,1\}^A$ (and symmetrically on $B$). Under an input-balanced partition ($|A \cap X|, |B \cap X| \le \lfloor 2n/3 \rfloor$), $|R| \le 2^{\lfloor 2n/3 \rfloor}$.

Applying Sections 2–3 with $m = n \ge 2$ and $|S| = 2^n$ proves

$$|E(C)| \ge \frac{2^n}{2 \cdot 2^{\lfloor 2n/3 \rfloor}} = \Omega(2^{n/3}).$$

---

## 6. Exhaustive Small-Instance Sharpness Checks

Exact biclique-intersection enumeration over all balanced partitions confirms tightness of the rectangle-size bounds:

| Relation | Width $n$ | Balanced partitions | Largest rectangle | Bound ($2^{\lfloor 4n/3 \rfloor}$ / $2^{\lfloor 2n/3 \rfloor}$) |
|---|---:|---:|---:|---:|
| Multiplication | 1 | 4 | 2 | 2 |
| Multiplication | 2 | 48 | 4 | 4 |
| Multiplication | 3 | 1,600 | **16** | **16** |
| Squaring | 2 | 16 | **2** | **2** |
| Squaring | 3 | 192 | **4** | **4** |
| Squaring | 4 | 768 | **4** | **4** |
| Squaring | 5 | 10,240 | **8** | **8** |

Multiplication attains $2^{4n/3} = 16$ at $n = 3$, and squaring attains $2^{\lfloor 2n/3 \rfloor}$ at every tested width $n = 2 \dots 5$, showing the per-rectangle size estimate itself is sharp.
