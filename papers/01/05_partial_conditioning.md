<!-- P1 Section 5. Budget: approximately 1.1 pages. -->

# 5. Partial Output Conditioning and the LSB–MSB Asymmetry

Section 4 compiled the entire multiplication table at once. What happens when some bits of the product $Z$ are already known? Fixing bits of $Z$ rules out most input pairs, so the final compiled circuit becomes much smaller. One might expect that when the final circuit is small, the compiler can also build it quickly. That turns out to be false. Whether we fix $k$ low bits of $Z$, $k$ high bits, or a mix of both, the resulting circuits end up nearly the same small size (Figure 1a), yet the compiler's search effort differs by up to $80\times$ (Figure 1b). Known low bits let the compiler deduce operand bits cleanly from right to left, because low product bits do not depend on higher columns. Known high bits, by contrast, leave the compiler stuck guessing: until the low bits are chosen, unknown carries rippling upward can still alter the high bits of the product.

We evaluate balanced odd semiprimes at $n = 6$ ($37 \times 59 = 2{,}183$), $n = 7$ ($71 \times 113 = 8{,}023$), and $n = 8$ ($131 \times 229 = 29{,}999$) under three conditioning schedules: fixing least-significant bits first (LSB-first), fixing most-significant bits first (MSB-first), and alternating both ends (two-sided). Figure 1 and Table 4 report the representative $n = 7$ sweep across $k \in \{1, \dots, 14\}$ fixed output bits (see Appendix B, Table B.2 for the corresponding $n = 6$ and $n = 8$ sweeps).

![Figure 1: Representation size versus top-down DPLL search cost across k fixed output bits at n = 7 (Z = 8,023 = 71 × 113).](figures/fig1_partial_z_asymmetry.svg)

**Figure 1.** Partial output conditioning at $n = 7$ ($Z = 8{,}023 = 71 \times 113$) under interleaved LSB-to-MSB variable ordering: **(a)** compiled d-DNNF node counts track surviving model volume closely across all three schedules ($1.16\times$ gap at $k = 7$), whereas **(b)** top-down DPLL search effort diverges by $80\times$ at $k = 7$ (5,026 decisions for MSB-first vs. 63 for LSB-first).

**Table 4.** Partial output conditioning at $n = 7$ ($Z = 8{,}023 = 71 \times 113$) under interleaved LSB-to-MSB operand ordering across $k$ fixed output bits (models / compiled nodes / DPLL decisions / compile time).

| $k$ fixed | LSB-First (Models / Nodes / Dec / Time) | MSB-First (Models / Nodes / Dec / Time) | Two-Sided (Models / Nodes / Dec / Time) |
|---:|---:|---:|---:|
| 2 | 2,048 / 5,802 / 1,838 / 1.83s | 4,065 / 12,077 / 7,626 / 9.60s | 3,467 / 8,766 / 3,098 / 3.45s |
| 4 | 512 / 1,769 / 495 / 0.43s | 780 / 2,628 / 6,769 / 8.63s | 506 / 1,780 / 1,047 / 1.73s |
| 7 | 64 / 468 / 63 / 0.14s | 86 / 543 / 5,026 / 6.48s | 54 / 440 / 234 / 0.32s |
| 10 | 14 / 307 / 60 / 0.14s | 10 / 289 / 854 / 1.84s | 6 / 267 / 101 / 0.20s |
| 12 | 6 / 267 / 52 / 0.14s | 2 / 213 / 222 / 0.46s | 2 / 213 / 52 / 0.11s |
| 14 | 2 / 213 / 52 / 0.11s | 2 / 213 / 52 / 0.11s | 2 / 213 / 52 / 0.11s |

## 5.1 LSB Conditioning: Exact Hensel Lifting via Plain Unit Propagation

Fixing the low bits of an odd product $Z = a$ propagates cleanly through a ripple-carry multiplier. The lowest bit $z_0 = 1$ forces $x_0 = y_0 = 1$ immediately, cutting the search space by a factor of $4$. At every subsequent column $i$, the partial-product equation $x_0 y_i + y_0 x_i + c_i \equiv z_i \pmod 2$ is linear in the two new bits once the carry $c_i$ is known: branching on $x_i$ determines $y_i$ uniquely via plain unit propagation.

Our measurements confirm that LSB-first conditioning executes exact 2-adic Hensel lifting with zero wasted branches. At $k = n$ fixed bits, the number of surviving models is exactly $2^{n-1}$ (32, 64, and 128 for $n = 6, 7, 8$) and the compiler makes exactly $2^{n-1} - 1$ decisions (31, 63, and 127). Even here, however, the compiled d-DNNF exhibits no internal subcircuit sharing: $\text{edges} / \text{models}$ grows quadratically (54.2, 67.3, and 82.6 for $n = 6, 7, 8$) because each of the $2^{n-1}$ surviving assignments terminates in a flat conjunction referencing $\Theta(n^2)$ literals. Beyond $k = n$, decisions plateau near $2^{n-1}$ (105 decisions in 0.35 s at $n = 8, k = 16$; Table B.2), catching upper-bit contradictions only near the leaves.

## 5.2 Two-Sided Conditioning and the Hyperbolic-Strip Model Count

Alternating low and high bits (two-sided conditioning) combines two independent geometric filters. Fixing $z_0 = 1$ forces both factors to be odd (halving the density in each coordinate), while fixing the top $k_{\text{msb}}$ bits constrains the product $XY$ to an interval $[A_{\text{lo}}, A_{\text{hi}}]$ of width $2^{2n - k_{\text{msb}}}$ centered at $A_{\text{mid}}$. Integrating the area of the hyperbolic strip $\{(x, y) \in [0, 2^n)^2 : A_{\text{lo}} \le xy \le A_{\text{hi}}\}$ over odd pairs yields the analytic estimate at $k = n$:
$$\#\text{models}(\text{two-sided}) \approx 2^{n-1} \ln\!\left(\frac{2^{2n}}{A_{\text{mid}}}\right).$$
This formula matches the exact compiled model counts closely across all three widths: 18.4 predicted versus 16 observed ($n = 6$), 52.9 versus 54 ($n = 7$), and 97.0 versus 96 ($n = 8$). Under this continuous approximation, the predicted count drops below LSB-first's $2^{n-1}$ whenever the quantized strip midpoint satisfies $A_{\text{mid}} > 2^{2n}/e \approx 0.368 \cdot 2^{2n}$ (subject to discrete lattice variation near the threshold). On our three measured semiprimes (each with $A_{\text{mid}} > 2^{2n}/e$), two-sided conditioning leaves fewer models than either one-sided schedule—producing the smallest compiled circuit at $n = 7, k = 7$ (440 nodes), yet still taking $3.7\times$ more search decisions than LSB-first (234 vs. 63; Table 4) because its high-bit constraints run into MSB carry-chain blindness.

## 5.3 MSB Carry-Chain Blindness and Branching-Order Controls

Fixing the high bits first (MSB-first) exposes a wide gap between representation size and search effort (Figure 1). Across midpoint conditioning ($k = n$), this decision gap widens sharply across the measured widths: $31\times$ at $n = 6$ (964 vs. 31 decisions; Table B.2), $80\times$ at $n = 7$ (5,026 vs. 63 decisions and 6.48 s vs. 0.14 s, despite nearly identical circuit sizes of 543 vs. 468 nodes; Table 4), and $>33\times$ at $n = 8$ ($>4{,}187$ decisions before the 10 s timeout vs. 127 decisions in 0.47 s; Table B.2), as LSB-first takes $2^{n-1} - 1$ branches while MSB-first branches across unresolved lower-bit carry states.

One might suspect that this gap is merely a variable-ordering mismatch—branching on low bits while only high output bits are constrained. To test that hypothesis, we re-ran MSB-first conditioning with an MSB-to-LSB operand order (`msb_operands`) that branches on the high bits of $X$ and $Y$ first (Appendix B, Table B.3). At $n = 7, k = 7$, `msb_operands` cuts decisions by $2.6\times$ (5,026 down to 1,961; 6.62 s down to 3.35 s) and edges by 30% by refuting extreme overflow and underflow quadrants where carry bits are forced independently of incoming carries. Even under this matched order, however, MSB-first still takes $31\times$ more decisions and $24\times$ more time than LSB-first (63 decisions, 0.14 s). Along the diagonal boundary $xy \approx A$, carries ripple upward from unassigned low bits, so local unit propagation cannot tell whether a high-bit partial assignment will overflow or underflow. Dynamic `minfill` performs worst of all on fixed-$Z$ instances (9.21 s and 3,741 decisions at $n = 7, k = 14$, versus 0.12 s and 52 decisions for interleaved order).

## 5.4 Does Multi-Valued Limb Propagation Overcome MSB Blindness?

Could coarser multi-valued propagation across radix-$2^b$ limbs push high-bit bounds further down the multiplier than single-bit unit propagation? Testing `fd_radix4` and `fd_radix8` under full signed-CNF domain-narrowing BCP [cite:beckert1999signed] rules out that possibility as well (Appendix B, Table B.4):
- **On LSB conditioning and full-$Z$ factoring, limb domain narrowing works cleanly:** At $n = 9$, `fd_radix8` requires only 37 decisions (0.42 s) on midpoint LSB conditioning versus 255 decisions (0.54 s) for binary `fd_bin`—and 37 versus 208 decisions on full-$Z$ factoring—because an invalid even limb immediately narrows the partner limb's domain to empty at depth 1.
- **On MSB conditioning, limb domain narrowing achieves virtually zero backward pruning:** At $n = 6$ on midpoint MSB conditioning ($k = 6$), `fd_radix4` explores 1,350 of 1,365 possible limb decisions and `fd_radix8` explores 578 of 585 under `msb_operands` (1,232 and 550 under `interleaved`)—making the *exact same* decision counts as incomplete singleton-only propagation (Appendix B.4).

MSB carry-chain blindness is therefore structural to local clause propagation on ripple-carry multipliers: neither MSB-first branching nor multi-valued domain narrowing can prune along $xy \approx A$ while carries from low bits remain undetermined.
