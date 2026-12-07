<!-- P1 Section 5. Budget: approximately 1.1 pages. -->

# 5. Partial Output Conditioning and the LSB–MSB Asymmetry

Universal compilation leaves all $2n$ output bits of $Z$ free, whereas factoring fixes all $2n$ bits. Sweeping the number of fixed output bits $k$ from $0$ to $2n$ connects those two endpoints and separates two effects that are easily confused: the size of the *resulting representation* (how many models and nodes survive) versus the *search cost* required to find it (how many decisions unit propagation takes).

We evaluate balanced odd semiprimes at $n = 6$ ($37 \times 59 = 2{,}183$), $n = 7$ ($71 \times 113 = 8{,}023$), and $n = 8$ ($131 \times 229 = 29{,}999$) under three conditioning schedules: fixing least-significant bits first (`lsb_first`), fixing most-significant bits first (`msb_first`), and alternating both ends (`two_sided`) (`results/partial_z_curve.json`, `results/msb_order_control.json`, `results/fd_partial_z_factoring.json`).

## 5.1 LSB Conditioning: Exact Hensel Lifting via Plain Unit Propagation

Fixing the low bits of an odd product $Z = a$ propagates cleanly through a ripple-carry multiplier. The lowest bit $z_0 = 1$ forces $x_0 = y_0 = 1$ immediately, cutting the search space by a factor of $4$. At every subsequent column $i$, the partial-product equation $x_0 y_i + y_0 x_i + c_i \equiv z_i \pmod 2$ is linear in the two new bits once the carry $c_i$ is known: branching on $x_i$ determines $y_i$ uniquely via plain unit propagation.

Our measurements confirm that `lsb_first` executes exact 2-adic Hensel lifting with zero wasted branches. At $k = n$ fixed bits, the number of surviving models is exactly $2^{n-1}$ (`32`, `64`, and `128` for $n = 6, 7, 8$) and the compiler makes exactly $2^{n-1} - 1$ decisions (`31`, `63`, and `127`). Even here, however, the compiled d-DNNF exhibits no internal subcircuit sharing: `edges / models` grows quadratically (`54.2`, `67.3`, and `82.6` for $n = 6, 7, 8$) because each of the $2^{n-1}$ surviving assignments terminates in a flat conjunction referencing $\Theta(n^2)$ literals. Beyond $k = n$, decisions plateau near $2^{n-1}$ (`105` decisions in `0.35s` at $n = 8, k = 16$), catching upper-bit contradictions only near the leaves.

## 5.2 Two-Sided Conditioning and the Hyperbolic-Strip Model Count

Alternating low and high bits (`two_sided`) combines two independent geometric filters. Fixing $z_0 = 1$ forces both factors to be odd (halving the density in each coordinate), while fixing the top $k_{\text{msb}}$ bits constrains the product $XY$ to an interval $[A_{\text{lo}}, A_{\text{hi}}]$ of width $2^{2n - k_{\text{msb}}}$ centered at $A_{\text{mid}}$. Integrating the area of the hyperbolic strip $\{(x, y) \in [0, 2^n)^2 : A_{\text{lo}} \le xy \le A_{\text{hi}}\}$ over odd pairs yields the analytic estimate at $k = n$:
$$\#\text{models}(\text{two\_sided}) \approx 2^{n-1} \ln\!\left(\frac{2^{2n}}{A_{\text{mid}}}\right).$$
This formula matches the exact compiled model counts closely across all three widths: `18.4` predicted versus `16` observed ($n = 6$), `52.9` versus `54` ($n = 7$), and `97.0` versus `96` ($n = 8$). Whenever $a > 2^{2n}/e \approx 0.368 \cdot 2^{2n}$, two-sided conditioning leaves strictly fewer models than either one-sided schedule.

## 5.3 MSB Carry-Chain Blindness and Branching-Order Controls

Fixing the high bits first (`msb_first`) exposes a wide gap between representation size and search effort. At $n = 7, k = 7$ under the default `interleaved` LSB-to-MSB variable order, `msb_first` produces nearly the same circuit size as `lsb_first` (`543` vs. `468` nodes), yet requires `80×` more decisions (`5,026` vs. `63`) and `46×` more time (`6.48s` vs. `0.14s`).

One might suspect that this gap is merely a variable-ordering mismatch—branching on low bits while only high output bits are constrained. To test that hypothesis, we re-ran `msb_first` with an `msb_operands` order that branches on the high bits of $X$ and $Y$ first (`results/msb_order_control.json`). At $n = 7, k = 7$, `msb_operands` cuts decisions by `2.6×` (`5,026` down to `1,961`, `6.62s` down to `3.35s`) and edges by `30%` by refuting extreme overflow and underflow quadrants where carry bits are forced independently of incoming carries. Even under this matched order, however, `msb_first` still takes `31×` more decisions and `24×` more time than `lsb_first` (`63` decisions, `0.14s`). Along the diagonal boundary $xy \approx A$, carries ripple upward from unassigned low bits, so local unit propagation cannot tell whether a high-bit partial assignment will overflow or underflow. Dynamic `minfill` performs worst of all on fixed-$Z$ instances (`9.21s` and `3,741` decisions at $n = 7, k = 14$, versus `0.12s` and `52` decisions for `interleaved`).

## 5.4 Diagnosing MSB Blindness with Signed-CNF Domain-Narrowing BCP

Our finite-domain benchmarks provide an even cleaner natural experiment (`results/fd_partial_z_factoring_0.2.0.json` vs. `results/fd_partial_z_factoring.json`). In ModeNexus `0.2.0`, FD unit propagation only fired when a clause reduced a variable's domain to a single value; it did not intersect partial domain restrictions across clauses. As a result, multi-valued limbs received almost no backward pruning: at $n = 6$ on `msb_mid`, `fd_radix4` explored `1,350` of `1,365` possible decisions (`4.65s`) and `fd_radix8` explored `578` of `585` (`1.36s`), while at $n = 9$ on `full_z`, `fd_radix8` took `4.07s` (`333` decisions) against `0.79s` (`208` decisions) for binary `fd_bin`.

Upgrading ModeNexus to full signed-CNF domain-narrowing BCP—intersecting partial domain restrictions across clauses—separates the two regimes cleanly:
- **On LSB and full-$Z$ factoring, multi-valued domain narrowing works as intended:** Runtime improves by `3.9×–10.3×` and decisions drop by `5×–9×`. At $n = 9$ on `lsb_mid`, `fd_radix8` drops from `4.17s` (`333` decisions) to `0.42s` (`37` decisions), overtaking binary `fd_bin` (`0.54s`), because an invalid even limb immediately intersects the partner limb's domain to empty at depth 1.
- **On MSB conditioning, decisions do not budge:** On $n = 6$ `msb_mid`, `fd_radix4` and `fd_radix8` make the *exact same* number of decisions before and after the upgrade (`1,350` and `578`), even though faster clause indexing cuts wall-clock time by `1.3×–2.1×`.

This before-and-after control confirms that MSB carry-chain blindness is structural: neither MSB-first branching nor multi-valued signed-CNF domain narrowing can prune along $xy \approx A$ when carries arrive from unassigned low bits.
