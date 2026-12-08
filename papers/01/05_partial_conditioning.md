<!-- P1 Section 5. Budget: approximately 1.1 pages. -->

# 5. Partial Output Conditioning and the LSB–MSB Asymmetry

Universal compilation leaves all $2n$ output bits of $Z$ free, whereas factoring fixes all $2n$ bits. Sweeping the number of fixed output bits $k$ from $0$ to $2n$ connects those two endpoints and separates two effects that are easily confused: the size of the *resulting representation* (how many models and nodes survive) versus the *search cost* required to find it (how many decisions unit propagation takes).

We evaluate balanced odd semiprimes at $n = 6$ ($37 \times 59 = 2{,}183$), $n = 7$ ($71 \times 113 = 8{,}023$), and $n = 8$ ($131 \times 229 = 29{,}999$) under three conditioning schedules: fixing least-significant bits first (LSB-first), fixing most-significant bits first (MSB-first), and alternating both ends (two-sided). Table 4 reports the representative $n = 7$ sweep across $k \in \{2, 4, 7, 10, 12, 14\}$ fixed output bits (see Appendix B, Table B.2 for the corresponding $n = 6$ and $n = 8$ sweeps).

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

Our measurements confirm that LSB-first conditioning executes exact 2-adic Hensel lifting with zero wasted branches. At $k = n$ fixed bits, the number of surviving models is exactly $2^{n-1}$ (`32`, `64`, and `128` for $n = 6, 7, 8$) and the compiler makes exactly $2^{n-1} - 1$ decisions (`31`, `63`, and `127`). Even here, however, the compiled d-DNNF exhibits no internal subcircuit sharing: `edges / models` grows quadratically (`54.2`, `67.3`, and `82.6` for $n = 6, 7, 8$) because each of the $2^{n-1}$ surviving assignments terminates in a flat conjunction referencing $\Theta(n^2)$ literals. Beyond $k = n$, decisions plateau near $2^{n-1}$ (`105` decisions in `0.35s` at $n = 8, k = 16$; Table B.2), catching upper-bit contradictions only near the leaves.

## 5.2 Two-Sided Conditioning and the Hyperbolic-Strip Model Count

Alternating low and high bits (two-sided conditioning) combines two independent geometric filters. Fixing $z_0 = 1$ forces both factors to be odd (halving the density in each coordinate), while fixing the top $k_{\text{msb}}$ bits constrains the product $XY$ to an interval $[A_{\text{lo}}, A_{\text{hi}}]$ of width $2^{2n - k_{\text{msb}}}$ centered at $A_{\text{mid}}$. Integrating the area of the hyperbolic strip $\{(x, y) \in [0, 2^n)^2 : A_{\text{lo}} \le xy \le A_{\text{hi}}\}$ over odd pairs yields the analytic estimate at $k = n$:
$$\#\text{models}(\text{two-sided}) \approx 2^{n-1} \ln\!\left(\frac{2^{2n}}{A_{\text{mid}}}\right).$$
This formula matches the exact compiled model counts closely across all three widths: `18.4` predicted versus `16` observed ($n = 6$), `52.9` versus `54` ($n = 7$), and `97.0` versus `96` ($n = 8$). Whenever $a > 2^{2n}/e \approx 0.368 \cdot 2^{2n}$, two-sided conditioning leaves strictly fewer models than either one-sided schedule.

## 5.3 MSB Carry-Chain Blindness and Branching-Order Controls

Fixing the high bits first (MSB-first) exposes a wide gap between representation size and search effort. At $n = 7, k = 7$ under the default interleaved LSB-to-MSB variable order (Table 4), MSB-first produces nearly the same circuit size as LSB-first (`543` vs. `468` nodes), yet requires `80×` more decisions (`5,026` vs. `63`) and `46×` more time (`6.48s` vs. `0.14s`).

One might suspect that this gap is merely a variable-ordering mismatch—branching on low bits while only high output bits are constrained. To test that hypothesis, we re-ran MSB-first conditioning with an MSB-to-LSB operand order (`msb_operands`) that branches on the high bits of $X$ and $Y$ first (Appendix B, Table B.3). At $n = 7, k = 7$, `msb_operands` cuts decisions by `2.6×` (`5,026` down to `1,961`, `6.62s` down to `3.35s`) and edges by `30%` by refuting extreme overflow and underflow quadrants where carry bits are forced independently of incoming carries. Even under this matched order, however, MSB-first still takes `31×` more decisions and `24×` more time than LSB-first (`63` decisions, `0.14s`). Along the diagonal boundary $xy \approx A$, carries ripple upward from unassigned low bits, so local unit propagation cannot tell whether a high-bit partial assignment will overflow or underflow. Dynamic `minfill` performs worst of all on fixed-$Z$ instances (`9.21s` and `3,741` decisions at $n = 7, k = 14$, versus `0.12s` and `52` decisions for interleaved order).

## 5.4 Diagnosing MSB Blindness with Signed-CNF Domain-Narrowing BCP

Our finite-domain benchmarks provide an even cleaner natural experiment (Appendix B, Table B.4). In ModeNexus `0.2.0`, FD unit propagation only fired when a clause reduced a variable's domain to a single value; it did not intersect partial domain restrictions across clauses. As a result, multi-valued limbs received almost no backward pruning: at $n = 6$ on midpoint MSB conditioning ($k = 6$, under `msb_operands`), `fd_radix4` explored `1,350` of `1,365` possible decisions (`4.65s`) and `fd_radix8` explored `578` of `585` (`1.36s`), while at $n = 9$ on full-$Z$ factoring (`interleaved`), `fd_radix8` took `4.07s` (`333` decisions) against `0.79s` (`208` decisions) for binary `fd_bin`.

Upgrading ModeNexus to full signed-CNF domain-narrowing BCP—intersecting partial domain restrictions across clauses—separates the two regimes cleanly:
- **On LSB and full-$Z$ factoring, multi-valued domain narrowing works as intended:** Runtime improves by `3.9×–10.3×` and decisions drop by `5×–9×`. At $n = 9$ on midpoint LSB conditioning, `fd_radix8` drops from `4.17s` (`333` decisions) to `0.42s` (`37` decisions), overtaking binary `fd_bin` (`0.54s`), because an invalid even limb immediately intersects the partner limb's domain to empty at depth 1.
- **On MSB conditioning, decisions do not budge:** At $n = 6$ on midpoint MSB conditioning, `fd_radix4` and `fd_radix8` make the *exact same* number of decisions before and after the upgrade (`1,350` and `578` under `msb_operands`; `1,232` and `550` under `interleaved`), even though faster clause indexing cuts wall-clock time by `1.3×–2.5×`.

This before-and-after control confirms that MSB carry-chain blindness is structural: neither MSB-first branching nor multi-valued signed-CNF domain narrowing can prune along $xy \approx A$ when carries arrive from unassigned low bits.
