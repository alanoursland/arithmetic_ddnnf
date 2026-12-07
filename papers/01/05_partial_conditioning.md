# Section 5: Partial Output Conditioning and the LSB–MSB Asymmetry

*(Draft sketch for Paper 01. Data sources: `results/partial_z_curve.json`, `results/msb_order_control.json`, `results/fd_partial_z_factoring_0.2.0.json`, `results/fd_partial_z_factoring.json`.)*

---

## 5.1 Experimental Setup: Sweeping $k = 0 \dots 2n$ Fixed Output Bits

- **Benchmarks:** Balanced odd semiprimes at $n = 6$ ($37 \times 59 = 2{,}183$), $n = 7$ ($71 \times 113 = 8{,}023$), and $n = 8$ ($131 \times 229 = 29{,}999$).
- **Schedules:** For each $k \in \{0, \dots, 2n\}$, condition on $k$ bits of $Z = a$ under:
  1. `lsb_first`: fix $z_0, \dots, z_{k-1}$;
  2. `msb_first`: fix $z_{2n-1}, \dots, z_{2n-k}$;
  3. `two_sided`: alternate LSB and MSB bits.
- *(Planned **Figure 1:** Model count, compiled nodes, and wall-clock time across $k = 0 \dots 2n$ for all three schedules.)*

## 5.2 LSB Conditioning: Exact Hensel Lifting via Plain BCP

- **Mechanism:** Fixing $z_0 = 1$ forces $x_0 = y_0 = 1$ immediately ($4\times$ model drop). Thereafter, conditioning on $z_i$ and branching on $x_i$ determines $y_i$ uniquely via the linear equation $x_0 y_i + y_0 x_i + c_i \equiv z_i \pmod 2$.
- **Exact empirical match:** At $k = n$, plain unit propagation performs exact 2-adic Hensel lifting:
  - Model count $= 2^{n-1}$ (`32`, `64`, `128` for $n = 6, 7, 8$).
  - Decision count $= 2^{n-1} - 1$ (`31`, `63`, `127`)—zero wasted branches.
- **Zero internal sharing:** Even at $k = n$, `edges / models` grows quadratically (`54.2 -> 67.3 -> 82.6` for $n = 6, 7, 8$) because each of the $2^{n-1}$ models terminates in a flat leaf conjunction over $\Theta(n^2)$ variables.
- **Upper-half plateau ($k > n$):** Decisions plateau near $2^{n-1}$ (`105` at $k = 16$ for $n = 8$, `0.35s`)—high-$Z$ contradictions are only caught near the leaves.

## 5.3 Two-Sided Conditioning and the Hyperbolic-Strip Law

- **Analytic model count at $k = n$:** Fixing $z_0 = 1$ halves the parity density while fixing the top $k_{\text{msb}}$ bits constrains $XY$ to an interval $[A_{\text{lo}}, A_{\text{hi}}]$ of width $2^{2n - k_{\text{msb}}}$ centered at $A_{\text{mid}}$. Integrating the area of the hyperbolic strip $\{(x, y) \in [0, 2^n)^2 : A_{\text{lo}} \le xy \le A_{\text{hi}}\}$ gives
  $$\#\text{models}(\text{two\_sided}) \approx 2^{n-1} \ln\!\left(\frac{2^{2n}}{A_{\text{mid}}}\right).$$
- **Empirical agreement:** Predictions vs. exact counts at $k = n$:
  - $n = 6$: `18.4` predicted vs. `16` observed;
  - $n = 7$: `52.9` predicted vs. `54` observed;
  - $n = 8$: `97.0` predicted vs. `96` observed.
- **Crossover criterion:** `two_sided` strictly beats both one-sided schedules on model count whenever $a > 2^{2n}/e \approx 0.368 \cdot 2^{2n}$.

## 5.4 MSB Carry-Chain Blindness (Controlled for Branching Order)

- **Raw separation:** At $n = 7, k = 7$ (under `interleaved_lsb` order), `msb_first` yields nearly the same compiled circuit size as `lsb_first` (`543` vs. `468` nodes) yet requires **$80\times$ more decisions** (`5,026` vs. `63`) and **$46\times$ more time** (`6.48s` vs. `0.14s`).
- **Branching-order control (`msb_order_control.json`):** Switching to `msb_operands` cuts `msb_first` decisions by $2.6\times$ (`5,026 -> 1,961`, `6.62s -> 3.35s`) and edges by $30\%$ by immediately refuting extreme overflow/underflow quadrants where carry bits are forced regardless of $c_{\text{in}}$.
- **Residual barrier:** Even with optimal MSB branching, `msb_first` still takes **$31\times$ more decisions and $24\times$ more time** than `lsb_first` (`63` dec, `0.14s`), stalling along the diagonal boundary $xy \approx A$ where carries ripple upward from unassigned low bits. (`minfill` performs worst of all on fixed-$Z$ instances: `9.21s`, `3,741` dec at $n = 7, k = 14$ vs. `0.12s`, `52` dec for `interleaved_lsb`.)

## 5.5 Structural Diagnosis via Signed-CNF Domain-Narrowing BCP

- **Original bottleneck in ModeNexus `0.2.0` (`fd.py:434`):** Singleton-only FD BCP failed to intersect partial domain restrictions, causing `fd_radix4` and `fd_radix8` to suffer near-zero pruning on both LSB and MSB queries (`1,350/1,365` and `578/585` decisions on `msb_mid` at $n = 6$; `4.07s` vs. `0.79s` for `fd_bin` on $n = 9$ `full_z`).
- **Controlled before/after experiment (signed-CNF domain-narrowing BCP):** Upgrading ModeNexus to full signed-CNF domain intersection + bitmask/indexed FD compilation produces a clean natural experiment:
  - **LSB and full-$Z$ factoring improve dramatically ($4\text{--}10\times$ faster, $5\text{--}9\times$ fewer decisions):** At $n = 9$, `fd_radix8` drops from `4.17s` (`333` dec) to **`0.42s` (`37` dec)** on `lsb_mid`—beating binary `fd_bin` (`0.54s`)—and from `4.07s` to `0.40s` on `full_z`, because invalid even limbs immediately intersect the partner limb's domain to $\emptyset$ at depth 1.
  - **MSB carry-chain blindness is completely unaffected:** On $n = 6$ `msb_mid`, decisions remain **strictly unchanged** (`1,350` for `fd_radix4`, `578` for `fd_radix8`), even though runtime improves $1.3\text{--}2.1\times$ from faster clause indexing.
- **Conclusion:** MSB carry-chain blindness is not an artifact of branching order or singleton-only FD propagation—it is a structural property of local CNF/FD propagation on ripple-carry multiplication.
