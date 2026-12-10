<!-- P1 Section 3. Budget: approximately 2.0 pages. -->

# 3. Exponential DNNF Lower Bounds for Universal Multiplication and Squaring

Why is addition easy to compile into a small decomposable circuit while multiplication is not? In ripple-carry addition $X + Y = Z$, splitting the bits at column $k$ leaves only a single carry bit crossing the cut, so the low and high halves decouple cleanly. In multiplication $XY = Z$, every input bit of $X$ interacts with every input bit of $Y$, and the product $Z$ couples them nonlinearly. In this section we turn that intuition into unconditional exponential wire lower bounds for *arbitrary-fan-in, unstructured, non-deterministic* DNNFs with arbitrary auxiliary variables $W$.

We present two complementary proofs. The first bridges arbitrary-fan-in DNNFs directly to Sidon-set lower bounds for Minkowski circuits [cite:gashkov1987monotone, cite:gashkov2012monotone, cite:jukna2016tropical, cite:jukna2017minkowski], yielding $\Omega(2^n)$ wire lower bounds for both squaring and multiplication. The second uses a balanced-rectangle cover [cite:duris2004multipartition, cite:bova2016knowledge] paired with an elementary integer-determinant argument to prove sharp capacity bounds on *every* monochromatic rectangle of the full unconditioned relations $M_n$ and $S_n$. Both proofs are machine-checked end-to-end in core Lean 4 (Appendix A).

## 3.1 Main Theorems

**Theorem 1 ($\Omega(2^n)$ Wire Lower Bounds via Sidon Sets).** *Let $C$ be any arbitrary-fan-in DNNF over $V \sqcup W$ (with arbitrary auxiliary variables $W$). If $\exists W.\, C \equiv S_n$ (unsigned $n$-bit squaring, $n \ge 1$), then*
$$|E(C)| \ge 2^n.$$
*If $\exists W.\, C \equiv M_n$ (universal $n$-bit multiplication, $n \ge 3$), then*
$$|E(C)| \ge 2^{n - 3}.$$

For simple unbounded-fan-in DAGs ($|E(C)| \le |V(C)|^2$), Theorem 1 immediately yields node lower bounds $|V(C)| \ge 2^{n/2}$ for squaring and $|V(C)| \ge 2^{(n-3)/2}$ for multiplication.

**Theorem 2 (Sharp Operand-Balanced Rectangle Bounds for Full $M_n$ and $S_n$).** *Let $V = A \sqcup B$ be any variable partition balanced on the operand bits: $|A \cap (X \cup Y)|, |B \cap (X \cup Y)| \in [2n/3, 4n/3]$ for $M_n$, or $|A \cap X|, |B \cap X| \in [n/3, 2n/3]$ for $S_n$. Every nonempty rectangle $R = P \times Q \subseteq M_n^{-1}(1)$ has size $|R| \le 2^{\lfloor 4n/3 \rfloor}$, and every nonempty $R \subseteq S_n^{-1}(1)$ has size $|R| \le 2^{\lfloor 2n/3 \rfloor}$ (both bounds are sharp). Covering $U$-essential models without global smoothing gives, for all $n \ge 1$ for $M_n$ and all $n \ge 2$ for $S_n$ (where $[n/3, 2n/3] \cap \mathbb{Z} \neq \emptyset$),*
$$|E(C)| \ge \frac{(2^n - 1)^2}{2 \cdot 2^{\lfloor 4n/3 \rfloor}} = \Omega\!\left(2^{2n/3}\right) \quad (M_n), \qquad |E(C)| \ge \frac{2^n}{2 \cdot 2^{\lfloor 2n/3 \rfloor}} = \Omega\!\left(2^{n/3}\right) \quad (S_n).$$

The two theorems serve distinct roles. Theorem 1 achieves the stronger $\Omega(2^n)$ wire exponent by conditioning $M_n$ onto a Sidon subset of $2^{n-3}$ models. Theorem 2 applies directly to the *full unconditioned* relation $M_n$ (which is not Sidon because fixing $X$ produces many additive parallelograms), proves a sharp per-rectangle capacity bound across every balanced partition, and covers $n = 1, 2$ explicitly.

## 3.2 Proof of Theorem 1: Direct Wire Injection via Sidon Sets

We first establish a general wire lower bound $|E(C)| \ge |A|$ whenever a conditioned relation has *isolated* models whose decoded integer tuples $A \subset \mathbb{Z}^3$ form a **Sidon set** ($a + b = c + d \implies \{a, b\} = \{c, d\}$). On standard Minkowski circuits built from nonempty singletons, Gashkov's $|A| - 1$ binary-union lower bound [cite:gashkov1987monotone, cite:gashkov2012monotone] and Jukna's shift-and-edge-charging proof [cite:jukna2016tropical, cite:jukna2017minkowski] already yield at least $|A|$ fan-in wires after binarization whenever $|A| \ge 2$. Conditioning a DNNF in-place, however, introduces $\bot \mapsto \emptyset$ leaves without constant folding so that $|E(C')| = |E(C)|$ is preserved exactly; adapting Jukna's unique-shift and wire-charging steps (Steps 3–4 below) directly to $\emptyset$-annihilated subgraphs and arbitrary fan-in avoids pruning or binarizing $C'$, providing a self-contained proof tailored for Lean 4 mechanization.

**Part A: Direct wire injection for isolated Sidon sets.**

1. **In-place forgetting and bit conditioning.** Let $C'$ be obtained from $C$ by replacing every auxiliary literal leaf ($w, \neg w$ for $w \in W$) in-place with $\top$, and replacing every conditioned primary literal leaf in-place with $\top$ or $\bot$ according to the fixed bit assignment (without constant folding). Because leaf replacements do not alter any gate's child list or variable-disjointness of $\land$-siblings [cite:darwiche2001dnnf, cite:darwiche2002map], $C'$ remains decomposable over the remaining free primary variables $V_{\text{free}}$ and satisfies
   $$|E(C')| = |E(C)|.$$
2. **Minkowski evaluation onto a translated Sidon set.** Assume every surviving model of $C'$ is *isolated*: flipping any single bit in $V_{\text{free}}$ falsifies the conditioned relation. In a decomposable circuit, any accepting trace that omitted some $v \in V_{\text{free}}$ would remain satisfied after flipping $v$, contradicting isolation; hence every accepting trace mentions each $v \in V_{\text{free}}$ exactly once. Assign each gate $g$ of $C'$ a subset $S_g \subset \mathbb{Z}^3$ inductively:
   $$
   \begin{aligned}
   S_g &= \{\mathrm{wt}(v)\} && \text{if } g \text{ is a positive free literal } v \in V_{\text{free}}, \\
   S_g &= \{0\} && \text{if } g \text{ is a negative free literal } \neg v \text{ or } \top, \\
   S_g &= \emptyset && \text{if } g \text{ is } \bot, \\
   S_g &= S_{c_1} \cup \dots \cup S_{c_r} && \text{if } g = c_1 \lor \dots \lor c_r, \\
   S_g &= S_{c_1} + \dots + S_{c_r} && \text{if } g = c_1 \land \dots \land c_r \quad (A + B = \{a + b : a \in A, b \in B\},\; A + \emptyset = \emptyset).
   \end{aligned}
   $$
   Because fixed $1$-bits were replaced by $\top \mapsto \{0\}$, the root computes the fixed translate $A' = A - c_{\text{fixed}}$ of the surviving models' full integer tuples $A$ (where $c_{\text{fixed}}$ sums the weights of all conditioned $1$-bits). Since $a + b = c + d \iff (a - c_{\text{fixed}}) + (b - c_{\text{fixed}}) = (c - c_{\text{fixed}}) + (d - c_{\text{fixed}})$, $A'$ is Sidon with $|A'| = |A|$.
3. **Unique translation shift at heavy gates.** Call a gate $g$ *heavy* if $|S_g| \ge 2$. Every heavy $\land$-gate has at least one heavy child (a Minkowski sum of sets of size $\le 1$ has size $\le 1$). Moreover, if a heavy gate $g$ with distinct elements $x_1 \neq x_2$ in $S_g$ contributed to $A'$ under two shifts $t_1, t_2$ (meaning $S_g + t_1 \subseteq A'$ and $S_g + t_2 \subseteq A'$), then
   $$
   \begin{aligned}
   (x_1 + t_1) + (x_2 + t_2) &= (x_1 + t_2) + (x_2 + t_1) && \text{(rearrange terms in } \mathbb{Z}^3\text{)} \\
   \{x_1 + t_1,\, x_2 + t_2\} &= \{x_1 + t_2,\, x_2 + t_1\} && \text{(Sidon property of } A'\text{)}
   \end{aligned}
   $$
   Since $x_1 \neq x_2$ forbids $x_1 + t_1 = x_2 + t_1$, this forces $x_1 + t_1 = x_1 + t_2$ and hence $t_1 = t_2$. Every reachable heavy gate $g$ therefore has a *unique* shift $t(g)$ such that $S_g + t(g) \subseteq A'$.
4. **Charging each model to a heavy-to-non-heavy $\lor$-wire.** Assume $|A'| \ge 2$, so the root is heavy with $t(\text{root}) = 0$. For each $a \in A'$, walk downward from the root maintaining a heavy gate $g$ with $a - t(g) \in S_g$:
   - *At a heavy $\land$-gate $g = c_1 \land \dots \land c_r$:* decompose $a - t(g) = s_1 + \dots + s_r$ with $s_j \in S_{c_j}$ and descend into a heavy child $c_p$ (whose unique shift is $t(c_p) = t(g) + \sum_{j \neq p} s_j$).
   - *At a heavy $\lor$-gate $g = c_1 \lor \dots \lor c_r$:* pick a child $c_p$ with $a - t(g) \in S_{c_p}$. If $c_p$ is heavy, descend into $c_p$ (with $t(c_p) = t(g)$); if $c_p$ is *not* heavy ($|S_{c_p}| \le 1$), **stop and charge $a$ to the wire $(g, p)$**.
5. **Injectivity of the wire charge.** Because every leaf has $|S_{\text{leaf}}| \le 1$ (not heavy) and $C'$ is acyclic, every $a \in A'$ terminates at some $\lor$-wire $(g, p)$ with $g$ heavy and $|S_{c_p}| \le 1$. If $a_1, a_2 \in A'$ are charged to the same wire $(g, p)$, then both $a_1 - t(g)$ and $a_2 - t(g)$ lie in $S_{c_p}$; since $|S_{c_p}| \le 1$, we have $a_1 - t(g) = a_2 - t(g)$ and thus $a_1 = a_2$. Hence
   $$|A| = |A'| \le |E(C')| = |E(C)|.$$

**Part B: Application to unsigned squaring ($S_n$, $n \ge 1$).**

1. **Isolation.** Keep all $3n$ bits free ($c_{\text{fixed}} = 0$) and embed each model as $(x, 0, x^2) \in \mathbb{Z}^3$. Because $z = x^2$ is the graph of an injective function on $\{0, \dots, 2^n - 1\}$, flipping any bit of $X$ changes $x^2$ while leaving $z$ fixed, and flipping any bit of $Z$ changes $z$ while leaving $x^2$ fixed; thus all $2^n$ models are isolated.
2. **Sidon property of the parabola.** Suppose $(u, 0, u^2) + (v, 0, v^2) = (s, 0, s^2) + (t, 0, t^2)$, so $u + v = s + t$ and $u^2 + v^2 = s^2 + t^2$. Then
   $$
   \begin{aligned}
   2(u - s)(u - t)
     &= 2u^2 - 2u(s + t) + 2st && \text{(expand product)} \\
     &= 2u^2 - 2u(u + v) + (s + t)^2 - (s^2 + t^2) && \text{(use } s + t = u + v \text{ and } 2st = (s + t)^2 - (s^2 + t^2)\text{)} \\
     &= -2uv + (u + v)^2 - (u^2 + v^2) && \text{(substitute } s + t = u + v \text{ and } s^2 + t^2 = u^2 + v^2\text{)} \\
     &= 0 && \text{(expand } (u + v)^2 = u^2 + 2uv + v^2 \text{ and cancel)}
   \end{aligned}
   $$
   Thus $u = s$ or $u = t$, forcing $\{u, v\} = \{s, t\}$.
3. **Wire bound.** Since $|A| = 2^n \ge 2$ for all $n \ge 1$, Part A yields $|E(C)| \ge 2^n$.

**Part C: Application to universal multiplication ($M_n$, $n \ge 3$) via a mod-4 inverse restriction.**

Full $M_n$ is not Sidon, so we condition $n + 3$ primary bits: fix $x_{n-1} = 0$, $x_1 = 0$, $x_0 = 1$ (enforcing $0 < x < 2^{n-1}$ and $x \equiv 1 \pmod 4$) and fix $z_0 = 1, z_1 = \dots = z_{n-1} = 0$ (enforcing $xy \equiv 1 \pmod{2^n}$). Each of the $2^{n-3}$ allowed odd values of $x$ has a unique modular inverse $y \in [0, 2^n - 1]$ modulo $2^n$, and because $x > 0$ and $y > 0$, flipping any free bit of $X$, $Y$, or $Z$ falsifies $xy = z$. Thus all $2^{n-3}$ surviving models are isolated.

*Lemma (Sidon property of the restricted triples $A_n$).* For $n \ge 3$, $A_n = \{(x, y, xy) : 0 < x < 2^{n-1},\; x \equiv 1 \pmod 4,\; 0 \le y < 2^n,\; xy \equiv 1 \pmod{2^n}\}$ is Sidon in $\mathbb{Z}^3$.

*Proof.* Assume for contradiction that $v_1 + v_4 = v_2 + v_3$ in $A_n$ with $v_1 \neq v_2$ and $v_1 \neq v_3$, where $v_i = (x_i, y_i, x_i y_i)$.

1. **Nonzero operand shifts.** Define $(h_1, k_1) = (x_2 - x_1,\, y_2 - y_1)$ and $(h_2, k_2) = (x_3 - x_1,\, y_3 - y_1)$. Because $x$ uniquely determines $y \equiv x^{-1} \pmod{2^n}$ on $A_n$, $v_1 \neq v_2$ and $v_1 \neq v_3$ imply $h_1 \neq 0$ and $h_2 \neq 0$, while $v_4 = v_2 + v_3 - v_1$ gives $(x_4, y_4) = (x_1 + h_1 + h_2,\, y_1 + k_1 + k_2)$.
2. **Cross-term orthogonality.** Equating the product coordinates $x_1 y_1 + x_4 y_4 = x_2 y_2 + x_3 y_3$ cancels all single-step terms:
   $$
   \begin{aligned}
   x_1 y_1 + (x_1 + h_1 + h_2)(y_1 + k_1 + k_2)
     &= (x_1 + h_1)(y_1 + k_1) + (x_1 + h_2)(y_1 + k_2) && \text{(from } z_1 + z_4 = z_2 + z_3\text{)} \\
   2x_1 y_1 + x_1(k_1 + k_2) + (h_1 + h_2)y_1 + (h_1 + h_2)(k_1 + k_2)
     &= 2x_1 y_1 + x_1(k_1 + k_2) + (h_1 + h_2)y_1 + h_1 k_1 + h_2 k_2 && \text{(expand products)} \\
   h_1 k_2 + h_2 k_1
     &= 0 && \text{(cancel common terms)}
   \end{aligned}
   $$
3. **2-adic relation between $h_i$ and $k_i$.** Using $x_1 y_1 \equiv x_2 y_2 \equiv 1 \pmod{2^n}$, relate $k_1$ to $h_1$:
   $$
   \begin{aligned}
   x_1 x_2 k_1
     &= x_1 x_2 y_2 - x_1 x_2 y_1 && \text{(substitute } k_1 = y_2 - y_1\text{)} \\
     &= x_1(x_2 y_2 - 1) - x_2(x_1 y_1 - 1) - (x_2 - x_1) && \text{(add and subtract } x_1 - x_2\text{)} \\
     &\equiv 0 - 0 - h_1 \equiv -h_1 \pmod{2^n} && \text{(since } x_i y_i \equiv 1 \pmod{2^n}\text{)}
   \end{aligned}
   $$
4. **Extract powers of $2$.** Write $h_1 = 2^{r_1} H_1$ with $H_1$ odd. Since $0 < x_1, x_2 < 2^{n-1}$, we have $0 < |h_1| < 2^{n-1}$, so $r_1 \le n - 2$ and $4 \cdot 2^{r_1} \mid 2^n$. Because $x_1 x_2$ is odd, Step 3 forces $2^{r_1} \mid k_1$; writing $k_1 = 2^{r_1} K_1$ and dividing Step 3 by $2^{r_1}$ leaves congruence modulo $4$:
   $$
   \begin{aligned}
   x_1 x_2 K_1 &\equiv -H_1 \pmod 4 && \text{(divide Step 3 by } 2^{r_1}\text{, using } 2^{r_1 + 2} \mid 2^n\text{)} \\
   K_1 &\equiv -H_1 \pmod 4 && \text{(since } x_1 \equiv x_2 \equiv 1 \pmod 4\text{)}
   \end{aligned}
   $$
   By the identical argument on $(h_2, k_2)$, writing $h_2 = 2^{r_2} H_2$ ($H_2$ odd) yields $k_2 = 2^{r_2} K_2$ with $K_2 \equiv -H_2 \pmod 4$.
5. **Contradiction modulo $4$.** Dividing $h_1 k_2 + h_2 k_1 = 0$ (Step 2) by $2^{r_1 + r_2}$ gives $H_1 K_2 + H_2 K_1 = 0$ in $\mathbb{Z}$, yet reducing modulo $4$ yields
   $$
   \begin{aligned}
   0 = H_1 K_2 + H_2 K_1
     &\equiv H_1(-H_2) + H_2(-H_1) \pmod 4 && \text{(substitute Step 4)} \\
     &\equiv -2 H_1 H_2 \equiv 2 \pmod 4 && \text{(since } H_1 H_2 \text{ is odd)}
   \end{aligned}
   $$
   a contradiction. $\square$

For $n \ge 4$, $|A_n| = 2^{n-3} \ge 2$, so Part A yields $|E(C)| \ge 2^{n-3}$ (and for $n = 3$, $|E(C)| \ge 1 = 2^{3-3}$ holds because no $0$-wire circuit computes $M_3$). $\square$

## 3.3 Proof of Theorem 2: Trace-Local Smoothness and Integer-Determinant Rectangles

To bound the rectangle structure of the *full unconditioned* relations $M_n$ and $S_n$ without global smoothing overhead, we specialize the multi-partition balanced-rectangle cover of Bova et al. [cite:bova2016knowledge] with balance measured on the operand bits $U$ ($U = X \cup Y$ of size $m = 2n$ for $M_n$; $U = X$ of size $m = n$ for $S_n$).

**Part A: Trace-local smoothness and balanced-rectangle cover (no global smoothing).**

1. **$U$-essential models.** Call a satisfying assignment $\sigma$ *$U$-essential* if flipping any single bit in $U$ falsifies the relation.
   - For $M_n$, every model in $S = \{XY = Z,\, X > 0,\, Y > 0\}$ ($|S| = (2^n - 1)^2$) is $U$-essential because flipping $x_i$ changes $XY$ by $\pm 2^i Y \neq 0$ and flipping $y_j$ changes $XY$ by $\pm 2^j X \neq 0$.
   - For $S_n$, all $2^n$ models are $U$-essential because $x \mapsto x^2$ is injective on $\{0, \dots, 2^n - 1\}$.
2. **Forgetting auxiliaries and binarization.** Forget all auxiliaries $W$ in-place and fold reachable $k$-ary gates into left-associated binary gates, obtaining an equivalent binary DNNF $D$ over $V$ with $|V(D)| \le 2|E(C)|$.
3. **Trace-local operand scope.** Let $T$ be any accepting proof tree of $D$ for a $U$-essential model $\sigma \in S$. By $U$-essentiality, $T$ mentions every variable of $U$. For any gate $g$ visited by $T$, every leaf of $T$ outside $g$'s subtree descends from an $\land$-sibling whose circuit scope is disjoint from $\mathrm{Var}(D_g)$. Therefore $T$'s subtree at $g$ must itself supply every variable in $\mathrm{Var}(D_g) \cap U$:
   $$\mathrm{Var}(T_g) \cap U = \mathrm{Var}(D_g) \cap U.$$
   Operand-scope weight $w(g) = |\mathrm{Var}(D_g) \cap U|$ is thus preserved across chosen $\lor$-edges of $T$ automatically, without globally smoothing $D$.
4. **Balanced-gate extraction.** Walk down $T$ from the root ($w = m$), following the chosen child at $\lor$-gates and the heavier child at $\land$-gates. Since weight drops by at most half at each step, the walk visits a gate $g$ with $w(g) \in [m/3, 2m/3]$ (nonempty for all $m \ge 2$).
5. **Cover cardinality.** Because $\mathrm{Var}(D_g) \supseteq \mathrm{Var}(D_g) \cap U \neq \emptyset$, decomposability forbids $g$ from appearing twice in $T$. Pairing each balanced gate $g$ with its outside proof-tree contexts yields at most $|V(D)| \le 2|E(C)|$ operand-balanced monochromatic rectangles $R_g = P_g \times Q_g$ covering $S$.

**Part B: Integer-determinant rectangle bound for $M_n$ and $S_n$.**

Let $R = P \times Q \subseteq M_n^{-1}(1)$ be a nonempty rectangle over $V = A \sqcup B$ with operand weights $m_A = |A \cap U|$ and $m_B = |B \cap U|$ in $[2n/3, 4n/3]$. Decompose $x = x_A + x_B$, $y = y_A + y_B$, and $z = z_A + z_B$ by summing bit weights in $A$ and $B$.

1. **Alternating-sum orthogonality.** For any two rows $\alpha_1, \alpha_2 \in P$ and two columns $\beta_1, \beta_2 \in Q$, taking the alternating sum of $(x_{Ai} + x_{Bj})(y_{Ai} + y_{Bj}) = z_{Ai} + z_{Bj}$ across the four corners of $R$ cancels all single-side terms:
   $$
   \begin{aligned}
   0 &= (z_{A1} + z_{B1}) - (z_{A1} + z_{B2}) - (z_{A2} + z_{B1}) + (z_{A2} + z_{B2}) && \text{(alternating sum of } Z\text{)} \\
     &= \bigl[(x_{A1} + x_{B1})(y_{A1} + y_{B1}) - (x_{A1} + x_{B2})(y_{A1} + y_{B2})\bigr] \\
     &\quad - \bigl[(x_{A2} + x_{B1})(y_{A2} + y_{B1}) - (x_{A2} + x_{B2})(y_{A2} + y_{B2})\bigr] && \text{(use } XY = Z \text{ on } P \times Q\text{)} \\
     &= \bigl[x_{A1}(y_{B1} - y_{B2}) + y_{A1}(x_{B1} - x_{B2})\bigr] \\
     &\quad - \bigl[x_{A2}(y_{B1} - y_{B2}) + y_{A2}(x_{B1} - x_{B2})\bigr] && \text{(cancel } x_{Ai}y_{Ai} \text{ and } x_{Bj}y_{Bj}\text{)} \\
     &= (x_{A1} - x_{A2})(y_{B1} - y_{B2}) + (y_{A1} - y_{A2})(x_{B1} - x_{B2}) && \text{(factor by } \Delta y_B \text{ and } \Delta x_B\text{)}
   \end{aligned}
   $$
   Fix a base pair $(\alpha_0, \beta_0) \in P \times Q$, and set $u(\alpha) = (x_A(\alpha) - x_A(\alpha_0),\, y_A(\alpha) - y_A(\alpha_0))$ and $v(\beta) = (x_B(\beta) - x_B(\beta_0),\, y_B(\beta) - y_B(\beta_0))$, so that $u_x(\alpha) v_y(\beta) + u_y(\alpha) v_x(\beta) = 0$ for all $(\alpha, \beta) \in P \times Q$. Also note that inside $R$, $(x_A, y_A)$ uniquely determines $z_A = (x_A + x_B(\beta_0))(y_A + y_B(\beta_0)) - z_B(\beta_0)$, and symmetrically $(x_B, y_B)$ determines $z_B$.
2. **Case 1: One side has zero operand variation.** If $u(\alpha) = (0, 0)$ for all $\alpha \in P$, then $(x_A, y_A, z_A)$ is constant on $P$, so $|P| = 1$ and $|R| = |Q| \le 2^{m_B} \le 2^{\lfloor 4n/3 \rfloor}$ (and symmetrically if $v \equiv (0, 0)$ on $Q$).
3. **Case 2: Both sides vary.** Choose $\alpha_1 \in P$ with $u_1 = u(\alpha_1) \neq (0, 0)$ and $\beta_1 \in Q$ with $v_1 = v(\beta_1) \neq (0, 0)$. For any $\alpha \in P$ and $\beta \in Q$, form the integer determinant $D(\alpha) = u_{1x} u_y(\alpha) - u_{1y} u_x(\alpha)$:
   $$
   \begin{aligned}
   D(\alpha) \cdot v_x(\beta)
     &= u_{1x}\,u_y(\alpha)\,v_x(\beta) - u_{1y}\,u_x(\alpha)\,v_x(\beta) && \text{(expand } D(\alpha)\text{)} \\
     &= u_{1x}\bigl(u_x(\alpha)v_y(\beta) + u_y(\alpha)v_x(\beta)\bigr) - u_x(\alpha)\bigl(u_{1x}v_y(\beta) + u_{1y}v_x(\beta)\bigr) && \text{(add and subtract } u_{1x}u_x(\alpha)v_y(\beta)\text{)} \\
     &= u_{1x} \cdot 0 - u_x(\alpha) \cdot 0 = 0 && \text{(by Step 1 at } \alpha \text{ and } \alpha_1\text{)}
   \end{aligned}
   $$
   By the symmetric combination, $D(\alpha) \cdot v_y(\beta) = 0$. Evaluating at $\beta = \beta_1$ where $(v_{1x}, v_{1y}) \neq (0, 0)$ forces $D(\alpha) = 0$ for all $\alpha \in P$, yielding two coupled linear equations across $P$ and $Q$:
   $$u_{1x}\,u_y(\alpha) = u_{1y}\,u_x(\alpha) \quad (\alpha \in P) \qquad \text{and} \qquad u_{1x}\,v_y(\beta) = -u_{1y}\,v_x(\beta) \quad (\beta \in Q).$$
   If $u_{1x} \neq 0$, then $x_A(\alpha)$ determines $y_A(\alpha)$ on $P$ and $x_B(\beta)$ determines $y_B(\beta)$ on $Q$, so the $n$ bits of $X$ alone uniquely determine $(X, Y, Z)$ across $R$, giving $|R| \le 2^n \le 2^{\lfloor 4n/3 \rfloor}$. If $u_{1x} = 0$, then $u_{1y} \neq 0$, so the $n$ bits of $Y$ alone determine $(X, Y, Z)$, giving the same bound.
4. **Squaring specialization and final cover bound.** For $S_n$ ($Y = X$, $m_A, m_B \in [n/3, 2n/3]$), setting $y = x$ in Step 1 collapses the cross-term identity to $2(x_{A1} - x_{A2})(x_{B1} - x_{B2}) = 0$, immediately forcing either $x_A$ constant on $P$ or $x_B$ constant on $Q$, so $|R| \le 2^{\lfloor 2n/3 \rfloor}$. Combining these per-rectangle limits with the $\le 2|E(C)|$ rectangle cover of Part A gives $(2^n - 1)^2 \le 2|E(C)| \cdot 2^{\lfloor 4n/3 \rfloor}$ for $M_n$ and $2^n \le 2|E(C)| \cdot 2^{\lfloor 2n/3 \rfloor}$ for $S_n$. $\square$

## 3.4 Sharpness, Lean 4 Verification, and Relation to Prior Work

**All-width sharpness proof and exhaustive checks.** The per-rectangle capacity bounds of Theorem 2 are attained at *every* admissible bit width. For $M_n$ ($n \ge 1$), place all $2n$ output bits $Z$ together with $k = \lfloor 4n/3 \rfloor$ operand bits of $X \cup Y$ in $A$, and place the remaining $2n - k = \lceil 2n/3 \rceil$ operand bits in $B$ (both operand counts lie in $[2n/3, 4n/3]$ for every $n \ge 1$). Fix $Q = \{\beta_0\}$ by setting all operand bits in $B$ to $0$, and let $P$ range over all $2^k$ assignments to $A$'s operand bits, pairing each with the unique $2n$-bit binary product $Z = XY < 2^{2n}$. Then $R = P \times Q \subseteq M_n^{-1}(1)$ is an operand-balanced monochromatic rectangle of size $|R| = 2^{\lfloor 4n/3 \rfloor} \cdot 1 = 2^{\lfloor 4n/3 \rfloor}$. The identical construction placing $Z$ and $\lfloor 2n/3 \rfloor$ bits of $X$ in $A$ attains $|R| = 2^{\lfloor 2n/3 \rfloor}$ for $S_n$ across all $n \ge 2$. Exhaustively enumerating every operand-balanced partition at small widths (Appendix B, Table B.1) independently confirms that no balanced partition exceeds $2, 4, \mathbf{16}$ on $M_{1..3}$ or $\mathbf{2, 4, 4, 8}$ on $S_{2..5}$.

**Lean 4 mechanization.** Both Theorem 1 and Theorem 2—including existential forgetting, bit conditioning, direct wire injection, reachability-restricted binarization ($|V(D)| \le 2|E(C)|$), and trace-local smoothness—are machine-checked end-to-end for arbitrary-fan-in DAG wire counts in core Lean 4.36.0 with zero external dependencies and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` (see Appendix A for exact circuit definitions and theorem signatures).

**Relation to prior work.** Theorem 2 specializes the multi-partition balanced-rectangle cover of Bova, Capelli, Mengel, and Slivovsky [cite:bova2016knowledge] (building on Ďuriš, Hromkovič, Jukna, Sauerhoff, and Schnitger [cite:duris2004multipartition], Pipatsrisawat and Darwiche [cite:pipatsrisawat2008structured, cite:pipatsrisawat2010lower], Beame and Liew [cite:beame2015limits], and Raz and Yehudayoff [cite:raz2009multilinear]) together with linear-time existential forgetting [cite:darwiche2001dnnf, cite:darwiche2002map]. Eliminating global smoothing via $U$-essentiality is a modest technical refinement removing the usual $O(n)$ smoothing factor [cite:darwiche2001dnnf, cite:shih2019smoothing]. Theorem 1 builds on the Sidon-set lower-bound framework for monotone and Minkowski circuits due to Gashkov [cite:gashkov1987monotone], Gashkov and Sergeev [cite:gashkov2012monotone], and Jukna [cite:jukna2016tropical, cite:jukna2017minkowski]. Two details of our bridge to DNNF are essential. First, evaluating an unsmoothed DNNF over the idempotent Minkowski semiring $(\mathcal{P}(\mathbb{Z}^3), \cup, +)$ does not follow directly from standard algebraic model counting [cite:kimmig2017amc] (Theorem 5), because literal labels fail neutrality ($\{\mathrm{wt}(v)\} \cup \{0\} \neq \{0\}$ for $\mathrm{wt}(v) \neq 0$); model isolation supplies variable-completeness along every accepting trace without $O(n)$ global smoothing. Second, Jukna's relative Sidon bound for a subset $B \subseteq A$ [cite:jukna2016tropical] requires sums from $B$ to avoid collisions against *all* pairs in $A$, which fails inside full $M_n$; literal-conditioning $n + 3$ bits in-place inside the DNNF eliminates $M_n \setminus A_n$ before Minkowski evaluation, leaving the $2^{n-3}$ mod-4 modular-inverse triples $A_n$—whose lifted-triple Sidon lemma in Part C we have not found in prior work. (Note also that conditioning $M_n$ onto any functional graph $y = f(x)$ leaves at most $2^n$ surviving triples, so closing the gap to the $O(4^n)$-wire upper bound of Section 4 would require a non-functional restriction or non-Sidon technique.)

Prior exponential lower bounds for integer multiplication apply to strictly weaker classes: OBDDs for the middle bit [cite:bryant1991multiplication, cite:woelfel2005obdd] and for the graph of multiplication [cite:bollig2008graph, cite:bollig2011larger], deterministic read-once branching programs [cite:ponzio1998readonce, cite:bollig2001stoc], restricted nondeterministic read-once branching programs [cite:bollig2001restricted, cite:bollig2002mfcs], and sequential time-space tradeoffs for graphs of arithmetic functions [cite:mansour1993hashing, cite:sauerhoff2003graphs]. None of those bounds implies a lower bound for unstructured, non-deterministic DNNF. Conversely, in *general* Boolean circuits—where $\land$-gates may share variables across children and negations may sit above internal gates—forward $n$-bit multiplication requires only $O(n \log n)$ wires [cite:harvey2021nlogn] (and $O\bigl(n(\log n)^{1-\kappa}\bigr)$ time on multitape Turing machines [cite:openai2026subnlogn]). Tseitin-encoding such a circuit introduces auxiliary gate variables $W$ to represent $M_n$ as a near-linear CNF, yet shared wires across clauses violate decomposability; because Theorem 1 holds for *arbitrary* auxiliary sets $W$, no fast-multiplier encoding can escape the $2^{n-3}$ DNNF wire barrier. Finally, because conditioning ($z_i = 1$) and forgetting ($Z \setminus \{z_i\}$) preserve DNNF without increasing wires, $\mathrm{wire}_{\mathrm{DNNF}}(\mathrm{MULT}_{i,n}) \le \mathrm{wire}_{\mathrm{DNNF}}(M_n)$. A general-DNNF lower bound for a single product bit would therefore imply one for $M_n$, but not vice versa; we are unaware of any general-DNNF lower bound for an individual product bit, and our proofs leave that question open. Likewise, because $S_n \equiv \exists Y.\, \bigl(M_n \land (X = Y)\bigr)$ and DNNF does not support polynomial-time conjunction [cite:darwiche2002map], the multiplication and squaring lower bounds do not follow directly from one another in DNNF.
