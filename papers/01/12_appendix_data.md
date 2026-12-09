<!-- P1 Appendix B: Extended Experimental Tables. -->

# Appendix B. Extended Experimental Tables

This appendix provides the complete empirical sweeps referenced in Sections 3, 4, 5, and 7 so that all quantitative claims can be inspected directly within the paper.

## B.1 Exhaustive Balanced-Partition Rectangle Sharpness Audit (Section 3.4)

Table B.1 reports exhaustive enumeration over every operand-balanced variable partition $V = A \sqcup B$ at small bit widths ($|A \cap (X \cup Y)| \in [2n/3, 4n/3]$ for $M_n$; $|A \cap X| \in [n/3, 2n/3]$ for $S_n$), comparing the largest monochromatic 1-rectangle $|R|$ against the theoretical upper bound of Theorem 2 ($2^{\lfloor 4n/3 \rfloor}$ for $M_n$ and $2^{\lfloor 2n/3 \rfloor}$ for $S_n$). Every bound is attained with equality.

**Table B.1.** Exhaustive sharpness verification of Theorem 2's per-rectangle capacity bounds.

| Relation | Width $n$ | Total Models | $U$-Essential Models | Balanced Partitions Checked | Observed Max $\|R\|$ | Theorem 2 Bound |
|---|---:|---:|---:|---:|---:|---:|
| $M_n$ ($XY = Z$) | 1 | 4 | 1 | 4 | **2** | $2^{\lfloor 4/3 \rfloor} = \mathbf{2}$ |
| $M_n$ ($XY = Z$) | 2 | 16 | 9 | 48 | **4** | $2^{\lfloor 8/3 \rfloor} = \mathbf{4}$ |
| $M_n$ ($XY = Z$) | 3 | 64 | 49 | 1,600 | **16** | $2^{\lfloor 12/3 \rfloor} = \mathbf{16}$ |
| $S_n$ ($X^2 = Z$) | 2 | 4 | 4 | 16 | **2** | $2^{\lfloor 4/3 \rfloor} = \mathbf{2}$ |
| $S_n$ ($X^2 = Z$) | 3 | 8 | 8 | 192 | **4** | $2^{\lfloor 6/3 \rfloor} = \mathbf{4}$ |
| $S_n$ ($X^2 = Z$) | 4 | 16 | 16 | 768 | **4** | $2^{\lfloor 8/3 \rfloor} = \mathbf{4}$ |
| $S_n$ ($X^2 = Z$) | 5 | 32 | 32 | 10,240 | **8** | $2^{\lfloor 10/3 \rfloor} = \mathbf{8}$ |

## B.2 Partial Output Conditioning at $n = 6$ and $n = 8$ (Sections 5.1–5.2)

Complementing the $n = 7$ sweep in Table 4, Table B.2 reports partial output conditioning at $n = 6$ ($Z = 2{,}183 = 37 \times 59$) and $n = 8$ ($Z = 29{,}999 = 131 \times 229$) under interleaved LSB-to-MSB operand ordering and a 10 s compile budget. At $k = n$, LSB-first conditioning yields exactly $2^{n-1}$ models in $2^{n-1} - 1$ decisions (32 / 31 at $n = 6$; 128 / 127 at $n = 8$), whereas two-sided conditioning tracks $2^{n-1}\ln(2^{2n}/A_{\text{mid}})$ (16 vs. 18.4 predicted at $n = 6$; 96 vs. 97.0 predicted at $n = 8$).

**Table B.2.** Partial output conditioning at $n = 6$ ($Z = 2{,}183$) and $n = 8$ ($Z = 29{,}999$) under interleaved LSB-to-MSB ordering (10s budget; *timeout* indicates `status = budget_exceeded` at 10s, with decisions completed before timeout shown in parentheses).

| Width $n$ | $k$ fixed | LSB-First (Models / Nodes / Dec / Time) | MSB-First (Models / Nodes / Dec / Time) | Two-Sided (Models / Nodes / Dec / Time) |
|---:|---:|---:|---:|---:|
| 6 | 0 | 4,096 / 8,845 / 2,876 / 1.79s | 4,096 / 8,845 / 2,876 / 2.10s | 4,096 / 8,845 / 2,876 / 1.73s |
| 6 | 3 | 256 / 951 / 248 / 0.17s | 289 / 1,075 / 1,220 / 1.04s | 80 / 441 / 172 / 0.18s |
| 6 | 6 | 32 / 297 / 31 / 0.07s | 35 / 309 / 964 / 0.84s | 16 / 238 / 88 / 0.09s |
| 6 | 9 | 12 / 232 / 31 / 0.05s | 2 / 163 / 170 / 0.25s | 4 / 194 / 24 / 0.04s |
| 6 | 12 | 2 / 163 / 20 / 0.04s | 2 / 163 / 20 / 0.04s | 2 / 163 / 20 / 0.03s |
| 8 | 0 | *timeout* (6,638 dec) | *timeout* (6,437 dec) | *timeout* (6,009 dec) |
| 8 | 4 | 2,048 / 6,277 / 1,968 / 2.64s | *timeout* (4,637 dec) | 2,044 / 6,448 / 4,184 / 9.34s |
| 8 | 8 | 128 / 749 / 127 / 0.47s | *timeout* (4,187 dec) | 96 / 654 / 902 / 1.91s |
| 8 | 12 | 10 / 389 / 121 / 0.37s | 14 / 409 / 1,685 / 6.16s | 6 / 331 / 205 / 0.55s |
| 8 | 16 | 2 / 243 / 105 / 0.35s | 2 / 243 / 105 / 0.38s | 2 / 243 / 105 / 0.34s |

## B.3 MSB Branching-Order Control Sweep (Section 5.3)

Table B.3 compares default LSB-to-MSB branching (`interleaved_lsb`), MSB-to-LSB operand branching (`msb_operands`), and dynamic `minfill` under MSB-first output conditioning at $n = 6$ ($Z = 2{,}183$) and $n = 7$ ($Z = 8{,}023$) with a 10s compile budget.

**Table B.3.** Variable-ordering control on MSB-first output conditioning (10s budget).

| Width $n$ | $k$ fixed | Models | `interleaved_lsb` (Nodes / Edges / Dec / Time) | `msb_operands` (Nodes / Edges / Dec / Time) | `minfill` (Dec / Time) |
|---:|---:|---:|---:|---:|---:|
| 6 | 2 | 472 | 1,625 / 27,321 / 1,244 / 1.07s | 1,607 / 24,238 / 652 / 0.70s | 5,146 / 6.08s |
| 6 | 4 | 162 | 692 / 10,615 / 1,171 / 0.97s | 692 / 7,801 / 594 / 0.72s | 4,919 / 5.79s |
| 6 | 6 | 35 | 309 / 2,746 / 964 / 0.85s | 309 / 2,145 / 481 / 0.48s | 4,624 / 5.62s |
| 6 | 8 | 6 | 207 / 579 / 357 / 0.45s | 207 / 498 / 326 / 0.35s | 3,960 / 5.22s |
| 6 | 10 | 2 | 163 / 206 / 87 / 0.13s | 163 / 206 / 230 / 0.26s | 3,601 / 4.81s |
| 6 | 12 | 2 | 163 / 205 / 20 / 0.04s | 163 / 198 / 95 / 0.11s | 1,524 / 2.36s |
| 7 | 4 | 780 | 2,628 / 59,663 / 6,769 / 7.40s | 2,553 / 44,320 / 2,479 / 3.86s | *timeout* (8,985 dec) |
| 7 | 7 | 86 | 543 / 8,523 / 5,026 / 6.62s | 543 / 5,999 / 1,961 / 3.35s | *timeout* (7,950 dec) |
| 7 | 10 | 10 | 289 / 1,226 / 854 / 1.98s | 289 / 1,051 / 1,204 / 2.24s | *timeout* (4,124 dec) |
| 7 | 12 | 2 | 213 / 282 / 222 / 0.49s | 213 / 280 / 901 / 1.79s | *timeout* (3,938 dec) |
| 7 | 14 | 2 | 213 / 281 / 52 / 0.12s | 213 / 272 / 356 / 0.63s | 3,741 / 9.21s |

## B.4 Finite-Domain Propagation Ablation: Singleton-FD Versus Signed-CNF (Sections 4.2 and 5.4)

On universal $M_6$ compilation (Section 4.2, 15s budget), singleton-FD BCP and signed-CNF domain-narrowing BCP explore the exact same decision counts across all configurations (2,876 on `fd_bin` `interleaved`, 3,666 on `fd_bin` `dtree`, 8,121 on `fd_bin` `minfill`, 1,232 on `fd_radix4` `interleaved`, and 550 on `fd_radix8` `interleaved`), while variable-indexed bitmask clause indexing reduces wall-clock runtime from 1.62s to 1.12s (`fd_bin` `interleaved`), 1.90s to 1.76s (`fd_bin` `dtree`), 6.92s to 3.94s (`fd_bin` `minfill`), 3.70s to 1.71s (`fd_radix4`), 2.09s to 1.25s (`fd_radix8`), and rescues `fd_radix8` `minfill` from a $>15$s timeout down to 3.41s (6,679 decisions).

On conditioned workloads (Section 5.4), Table B.4 compares singleton-only FD propagation (`Singleton-FD BCP`) against signed-CNF domain-narrowing propagation (`Signed-CNF BCP`) across $n = 6$ ($Z = 2{,}183$), $n = 8$ ($Z = 29{,}999$), and $n = 9$ ($Z = 122{,}767 = 263 \times 467$) on midpoint LSB conditioning (`lsb_mid`, $k = n$), midpoint MSB conditioning (`msb_mid`, $k = n$), and full-$Z$ factoring (`full_z`, $k = 2n$) with a 12s budget: signed-CNF domain narrowing cuts LSB and full-$Z$ decisions by $5\times\text{--}9\times$ ($3.9\times\text{--}10.3\times$ faster), whereas MSB decision counts remain identical under both schemes.

**Table B.4.** Finite-domain compilation under singleton-FD BCP versus signed-CNF domain-narrowing BCP (12s budget).

| $n$ | Family | Workload | Order | Singleton-FD Dec (Time) | Signed-CNF Dec (Time) | Models / Nodes / Edges |
|---:|---|---|---|---|---:|---:|
| 6 | `fd_bin` | `lsb_mid` | `interleaved` | 31 (0.05s) | 31 (0.04s) | 32 / 297 / 1,734 |
| 6 | `fd_radix4` | `lsb_mid` | `interleaved` | 55 (0.17s) | **11 (0.04s)** | 32 / 215 / 1,267 |
| 6 | `fd_radix8` | `lsb_mid` | `interleaved` | 45 (0.15s) | **5 (0.06s)** | 32 / 151 / 582 |
| 6 | `fd_radix4` | `msb_mid` | `interleaved` | 1,232 (3.18s) | **1,232** (1.25s) | 35 / 238 / 1,803 |
| 6 | `fd_radix4` | `msb_mid` | `msb_operands` | 1,350 (4.65s) | **1,350** (2.22s) | 35 / 230 / 1,595 |
| 6 | `fd_radix8` | `msb_mid` | `interleaved` | 550 (1.65s) | **550** (1.37s) | 35 / 170 / 720 |
| 6 | `fd_radix8` | `msb_mid` | `msb_operands` | 578 (1.36s) | **578** (1.01s) | 35 / 162 / 621 |
| 8 | `fd_bin` | `lsb_mid` | `interleaved` | 127 (0.46s) | 127 (0.24s) | 128 / 749 / 10,575 |
| 8 | `fd_radix4` | `lsb_mid` | `interleaved` | 215 (1.50s) | **43 (0.33s)** | 128 / 528 / 8,704 |
| 8 | `fd_bin` | `full_z` | `interleaved` | 105 (0.34s) | 105 (0.19s) | 2 / 243 / 369 |
| 8 | `fd_radix4` | `full_z` | `interleaved` | 215 (2.08s) | **43 (0.28s)** | 2 / 146 / 207 |
| 9 | `fd_bin` | `lsb_mid` | `interleaved` | 255 (1.18s) | 255 (0.54s) | 256 / 1,233 / 25,178 |
| 9 | `fd_radix8` | `lsb_mid` | `interleaved` | 333 (4.17s) | **37 (0.42s)** | 256 / 645 / 9,749 |
| 9 | `fd_bin` | `full_z` | `interleaved` | 208 (0.79s) | 208 (0.31s) | 2 / 308 / 469 |
| 9 | `fd_radix8` | `full_z` | `interleaved` | 333 (4.06s) | **37 (0.40s)** | 2 / 80 / 109 |

## B.5 Unguarded `floor_sum` Scaling and Curvature-Constant Sensitivity Audit (Section 7.4)

Table B.5a reports the unguarded $k = 1$ `floor_sum` sweep ($L = 4$, curvature skip disabled $C = 0$) from 16 to 44 product bits, showing linear growth of $\text{tested} / a^{1/3}$ in $\log a$ ($+0.67$ to $+0.73$ per $+4$ product bits).

To understand why the number of terminal direct-check blocks $D = T + S - 2P + 1$ scales near $a^{1/3}$ largely independently of the leaf cutoff $L$, one can model surviving parent blocks of width $2L$ odd candidates around $x$ by a continuous Poisson lattice-point occupancy heuristic with mean sliver area $\lambda(x) \approx 4aL^3 / x^3$, giving

$$D \;\approx\; \frac{1}{2L}\int_0^\infty \bigl(1 - e^{-4aL^3/x^3}\bigr)\,dx \;=\; 2^{-1/3}\Gamma(2/3)\,a^{1/3} \;\approx\; 1.0748\,a^{1/3},$$

where $L$ cancels to leading order under $u = 4aL^3 / x^3$. Table B.5b tests whether $1.0748$ acts as an exact asymptotic constant under discrete algorithmic parameters by sweeping $L \in \{4, 8, 16, 24, 32, 48\}$ across three 48-bit prime-ratio families ($65{:}85$ with $a = 10{,}905{,}241 \times 14{,}260{,}643$, $57{:}91$ with $a = 9{,}563{,}017 \times 15{,}267{,}271$, and $73{:}97$ with $a = 12{,}247{,}369 \times 16{,}273{,}919$, all at $C = 8$) alongside 44-bit and 56-bit curvature-skip controls ($C = 8$ vs. $C = 0$ at $L = 24$). Across $L$, $D / a^{1/3}$ shifts from $0.96\text{--}0.99$ ($L = 4$) to $1.04\text{--}1.07$ ($L = 24\text{--}48$) with flat dyadic-level plateaus; disabling the curvature skip guard ($C = 0$) at 56 bits lowers $D / a^{1/3}$ from $1.0703$ to $1.0637$ (a shift of $0.0066$, larger than the $0.0045$ gap to $1.0748$). Thus $2^{-1/3}\Gamma(2/3) \approx 1.0748$ serves strictly as a heuristic scale rather than an exact discrete constant.

**Table B.5a.** Unguarded $k = 1$ `floor_sum` scaling across 16–44 product bits ($L = 4, C = 0$).

| Product Bits | Semiprime $p \times q$ | Odd Candidates | Tested ($T$) | Pruned ($P$) | Direct Checks | $\text{tested} / a^{1/3}$ | Time |
|---:|---|---:|---:|---:|---:|---:|---:|
| 16 | $167 \times 223$ | 95 | 31 | 3 | 78 | 0.928 | 0.14 ms |
| 20 | $673 \times 877$ | 383 | 123 | 22 | 240 | 1.466 | 0.58 ms |
| 24 | $2{,}663 \times 3{,}491$ | 1,524 | 437 | 122 | 578 | 2.078 | 2.10 ms |
| 28 | $10{,}651 \times 13{,}931$ | 6,090 | 1,455 | 454 | 1,633 | 2.748 | 7.20 ms |
| 32 | $42{,}611 \times 55{,}711$ | 24,360 | 4,577 | 1,655 | 3,784 | 3.431 | 28.9 ms |
| 36 | $170{,}393 \times 222{,}823$ | 97,425 | 13,895 | 5,315 | 9,730 | 4.134 | 89.6 ms |
| 40 | $681{,}589 \times 891{,}311$ | 389,713 | 41,179 | 16,480 | 24,486 | 4.862 | 281.8 ms |
| 44 | $2{,}726{,}299 \times 3{,}565{,}169$ | 1,558,822 | 119,293 | 49,228 | 62,065 | 5.590 | 747.4 ms |

**Table B.5b.** Sensitivity of normalized terminal direct-check blocks $D / a^{1/3}$ to discrete leaf cutoff $L$ (at 48 product bits, $C = 8$) and curvature skip threshold $C$ (at 44 and 56 product bits, $L = 24$; continuous Poisson heuristic reference $2^{-1/3}\Gamma(2/3) \approx 1.0748$).

| Experiment / Family | $L = 4$ | $L = 8$ | $L = 16$ | $L = 24$ | $L = 32$ | $L = 48$ |
|---|---:|---:|---:|---:|---:|---:|
| 48-bit ratio $65{:}85$ ($C = 8$) | 0.9770 | 1.0255 | 1.0479 | 1.0589 | 1.0589 | 1.0390 |
| 48-bit ratio $57{:}91$ ($C = 8$) | 0.9629 | 1.0216 | 1.0486 | 1.0583 | 1.0583 | 1.0456 |
| 48-bit ratio $73{:}97$ ($C = 8$) | 0.9875 | 1.0329 | 1.0632 | 1.0632 | 1.0706 | 1.0706 |
| **Curvature-skip control ($L = 24$)** | **44-bit ($C = 8$)** | **44-bit ($C = 0$)** | **$\Delta_{44}$** | **56-bit ($C = 8$)** | **56-bit ($C = 0$)** | **$\Delta_{56}$** |
| $D / a^{1/3}$ (Terminal blocks $D$) | 1.0521 (22,454) | 1.0446 (22,294) | −0.0075 | 1.0703 (365,454) | 1.0637 (363,208) | **−0.0066** |
