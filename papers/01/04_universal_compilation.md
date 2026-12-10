<!-- P1 Section 4. Budget: approximately 1.0 page. -->

# 4. Universal Compilation: Addition Versus Multiplication and Finite-Domain Encodings

Section 3 showed that any decomposable circuit for $n$-bit multiplication needs at least $2^{n-3}$ wires. At the other extreme, $M_n$ admits an explicit $O(4^n)$-wire (and $O(4^n)$-node) structured d-DNNF with zero auxiliary variables: build a depth-$2n$ binary decision tree over the $4^n$ input pairs $(X, Y)$ ($O(4^n)$ wires), prebuild the $2^n$ literal conjunctions for the low half $Z_{\text{lo}}$ and $2^n$ conjunctions for the high half $Z_{\text{hi}}$ of $Z$ ($2n \cdot 2^n$ wires total), and join the matching $(Z_{\text{lo}}, Z_{\text{hi}})$ pair at each leaf with one binary $\land$-gate ($2 \cdot 4^n$ wires). Where does an actual top-down d-DNNF compiler land inside this proven $[2^{n-3},\; O(4^n)]$ wire bracket? For addition, the compiler reuses carry states across bit positions and builds a linear circuit of $20n - 3$ nodes. For schoolbook multiplication across $n = 2\text{--}6$, almost no mid-tree reuse occurs: the compiled circuit produces $2.09\text{--}3.50 \times 4^n$ nodes (and unshared flat-leaf literal edges). Grouping bits into base-4 or base-8 chunks (finite-domain limbs) at $n = 6$ does not uncover hidden sharing either—it only widens the branches of the tree. Standard multiplier encodings thus compile near the $4^n$-leaf lookup ceiling, leaving open whether any alternative encoding can approach the $2^n$ lower bound.

## 4.1 Addition Control Case Versus Schoolbook Multiplication

Before measuring multiplication, we verify that the top-down DPLL compiler recovers compact circuits when bounded-width carry structure exists. Table 2 contrasts our parsimonious ripple-carry adder $A_n : X + Y = Z$ against universal schoolbook multiplication $M_n : XY = Z$ across $n = 2 \dots 8$. Under an interleaved LSB-to-MSB variable order, compiled d-DNNF size for addition grows **strictly linearly**:
$$\text{nodes}(n) = 20n - 3, \qquad \text{edges}(n) = 32n - 12.$$
At $n = 8$, compilation completes in 6.4 ms (157 nodes, 244 edges). Because each column passes only a single carry bit to the next—giving the ripple-carry encoding constant pathwidth and treewidth [cite:amarilli2020width]—component caching reuses every residual subproblem immediately.

**Table 2.** Universal ripple-carry addition ($A_n$, interleaved order) versus universal schoolbook multiplication ($M_n$, min-fill and interleaved orders; $4^n$ models, 10s budget; `—` indicates $M_n$ was swept up to $n = 6$).

| $n$ | $4^n$ | $A_n$ Nodes / Edges | $A_n$ Time | $M_n$ (`minfill`) Nodes (`nodes/4^n`) | $M_n$ (`minfill`) Edges (Time) | $M_n$ (`interleaved`) Edges (Time) |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 16 | 37 / 52 | 0.6 ms | 56 (3.500) | 103 (1.0 ms) | 115 (1.0 ms) |
| 3 | 64 | 57 / 84 | 1.0 ms | 185 (2.891) | 605 (7.9 ms) | 672 (8.3 ms) |
| 4 | 256 | 77 / 116 | 2.1 ms | 603 (2.355) | 3,769 (94.5 ms) | 3,519 (50.5 ms) |
| 5 | 1,024 | 97 / 148 | 2.4 ms | 2,243 (2.190) | 19,869 (1.26s) | 17,755 (0.52s) |
| 6 | 4,096 | 117 / 180 | 3.9 ms | 8,568 (2.092) | 94,536 (8.96s) | 86,915 (2.10s) |
| 7 | 16,384 | 137 / 212 | 5.7 ms | — | — | — |
| 8 | 65,536 | 157 / 244 | 6.4 ms | — | — | — |

Universal schoolbook multiplication $M_n : XY = Z$ behaves very differently. Normalizing compiled `minfill` node counts by the total model count $4^n = 2^{2n}$ yields 3.50 ($n = 2$), 2.89 ($n = 3$), 2.36 ($n = 4$), 2.19 ($n = 5$), and 2.09 ($n = 6$), tracking an unshared binary tree over $4^n$ models ($2 \cdot 4^n - 1$ internal $\lor$-decision and leaf $\land$-conjunction gates, with unshared flat-leaf conjunctions contributing $\Theta(n^2)$ literal wires per model). The small excess above $2.0$ at narrow widths comes from the $2|V \sqcup W| = \Theta(n^2)$ shared literal leaf nodes (and minor intermediate $\land$-decompositions) amortized over $4^n$—for instance, $2 + 24/16 = 3.50$ at $n = 2$ (12 total variables) down to $2 + 216/4096 = 2.053$ at $n = 6$ (108 total variables), partially offset in decision count by zero-operand short-circuiting. Comparing variable orders at $n = 6$, the fixed `interleaved` order is $4.3\times$ faster than `minfill` (2.10 s vs. 8.96 s) and produces fewer edges (86,915 vs. 94,536). Because mid-tree component caching gets almost no hits on $M_n$ regardless of variable order, `minfill`'s dynamic graph heuristics spend time searching for decompositions that do not exist.

## 4.2 Native Finite-Domain and Radix-$2^b$ Block Encodings

A natural question is whether packing $b$ adjacent bits into a single radix-$2^b$ limb ($r = 4$ or $r = 8$) exposes coarser algebraic sharing on $M_6$ ($4^6 = 4{,}096$ models). To test this cleanly, we benchmark four parsimonious encodings of $M_6$ under signed-CNF domain-narrowing BCP (Table 3; see Appendix B.4 for the comparison against singleton-only FD propagation): Boolean CNF (`bool_cnf`), an identical domain-2 FD translation (`fd_bin`), radix-4 limbs (`fd_radix4`, $L = 3$ limbs), and radix-8 limbs (`fd_radix8`, $L = 2$ limbs).

**Table 3.** Universal 6-bit multiplication ($M_6$, $4^6 = 4{,}096$ models) across Boolean and native radix-$2^b$ finite-domain encodings under signed-CNF domain-narrowing BCP (15s budget).

| Family | Strategy | Vars / Cl | Time | Decisions | Nodes (`nodes/4^n`) | Edges (`edges/4^n`) |
|---|---|---:|---:|---:|---:|---:|
| `bool_cnf` | `interleaved` | 108 / 486 | 2.60s | 2,876 | 8,845 (2.159) | 86,915 (21.219) |
| `fd_bin` | `interleaved` | 108 / 486 | **1.12s** | 2,876 | 8,845 (2.159) | 86,915 (21.219) |
| `fd_bin` | `dtree` | 108 / 486 | 1.76s | 3,666 | 8,713 (2.127) | 97,807 (23.879) |
| `fd_bin` | `minfill` | 108 / 486 | 3.94s | 8,121 | 8,568 (2.092) | 94,536 (23.080) |
| `fd_radix4` | `interleaved` | 56 / 878 | 1.71s | 1,232 | 5,750 (1.404) | 115,974 (28.314) |
| `fd_radix8` | `interleaved` | 22 / 1,234 | 1.25s | 550 | **4,724 (1.153)** | 58,735 (14.340) |
| `fd_radix8` | `minfill` | 22 / 1,234 | 3.41s | 6,679 | 6,407 (1.564) | **45,503 (11.109)** |

On identical binary CNF (`fd_bin`), Table 3 shows that the FD engine produces node-for-node identical circuits (8,845 nodes, 86,915 edges) while running $2.3\times$ faster than `bool_cnf` via bitmask clause indexing (1.12 s vs. 2.60 s), and domain-agnostic `dtree` beats `minfill` by $2.2\times$ without hand-crafted ordering. Crucially, tracking $\text{edges} / 4^n$ alongside $\text{nodes} / 4^n$ prevents misreading fan-out compression as subcircuit sharing: on `fd_radix4`, $\text{nodes} / 4^n$ drops from 2.16 to 1.40 purely because each decision node branches 4 ways instead of 2, while $\text{edges} / 4^n$ actually *increases* from 21.2 to 28.3. On `fd_radix8` ($L = 2$ limbs), both $\text{nodes} / 4^n$ (1.15) and $\text{edges} / 4^n$ (14.34, or 11.11 under `minfill`) drop only because each leaf conjunction references 22 limb variables instead of 108 bits; decision counts still follow the unshared tree $(r^{2L} - 1)/(r - 1)$.
