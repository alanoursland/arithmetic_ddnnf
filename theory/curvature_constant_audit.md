# What the Poisson Curvature Constant Measures

**Status:** Reconstruction of a heuristic and a controlled deterministic sensitivity experiment. Neither an average-case theorem nor an inference from independent Poisson observations. No ModeNexus installation is needed.

---

## 1. The 365,454 Objects Are Terminal Blocks

The original 56-bit run recorded `8,693,432` direct divisor checks. Its number of terminal direct-check blocks can be recovered exactly from tree counters. Write $T = \text{intervals\_tested}$, $S = \text{intervals\_skipped}$, and $P = \text{intervals\_pruned}$. For a completed search without early stopping, the number of internal tree nodes is $I = T - P + S$. A full binary tree has $I + 1$ leaves, consisting of $P$ pruned intervals and $D$ terminal direct-check blocks, so

$$D = T + S - 2P + 1.$$

For the recorded 56-bit run,

$$D = 1{,}022{,}871 + 557{,}894 - 2(607{,}656) + 1 = 365{,}454.$$

Thus $D / a^{1/3} = 1.070275$, whereas $\text{direct\_checks} / a^{1/3} \approx 25.46$. The mean terminal block contains `23.788` candidates. Referring to both quantities simply as "leaves" obscures the interpretation.

The audit script independently verifies the tree identity by tracing entry to direct-check blocks on the 44-bit reference run and recording the histogram of actual terminal widths. *(The identity does not apply unchanged when interrupted by `stop_after_first=True`.)*

---

## 2. Reconstructing the Continuous Poisson Integral

Let $x$ denote a divisor's numerical value, $L$ the number of odd candidates in a terminal block, and $w = 2L$ the candidate count in its parent. In the odd-index coordinate $t$,

$$f(t) = \frac{a}{2(2t+1)} - \frac{1}{2}, \qquad f''(t) = \frac{4a}{(2t+1)^3}.$$

For a short parent centered near $x$, the leading continuous area between its secant and midpoint tangent is

$$\lambda(x) \approx \frac{a w^3}{2 x^3} = \frac{4 a L^3}{x^3}.$$

Assuming the strip's lattice-point count is Poisson with mean $\lambda(x)$, the parent survives exclusion with probability $\approx 1 - e^{-\lambda(x)}$. There are $1/(4L)$ parents per unit $x$ and two terminal children per surviving parent, giving

$$D \approx \frac{1}{2L} \int_0^{\sqrt{a}} \bigl(1 - e^{-4aL^3/x^3}\bigr)\,dx.$$

Extending the upper limit to $\infty$ and using $\int_0^\infty (1 - e^{-b/x^3})\,dx = b^{1/3}\Gamma(2/3)$ produces

$$D \approx 2^{-1/3}\Gamma(2/3)\,a^{1/3}, \qquad 2^{-1/3}\Gamma(2/3) = 1.0747641207672394.$$

This explains where the proposed constant comes from and why $L$ cancels in the continuous approximation, but it does **not** establish that a fixed integer leaf cutoff has this exact asymptotic coefficient.

---

## 3. Corrections Already Visible Within the Heuristic

For $w$ equally spaced sample points, the endpoint span is $w - 1$ rather than $w$. For a local quadratic curve and the implementation's floor midpoint, the summed tangent/secant gap has leading mean

$$\lambda_w(x) \approx \frac{a w \bigl((w - 1)^2 + \epsilon_w\bigr)}{2 x^3}, \qquad \epsilon_w = \begin{cases} 1 & w \text{ even}, \\ 0 & w \text{ odd}. \end{cases}$$

Repeating the idealized calculation for uniform parent width $w$ replaces the coefficient by

$$C_w = \Gamma(2/3) \left(\frac{(w - 1)^2 + \epsilon_w}{2 w^2}\right)^{1/3}.$$

This approaches $2^{-1/3}\Gamma(2/3)$ as $w$ grows, but differs at fixed $w$. There is also a finite-upper-limit correction: extending the integral beyond $\sqrt{a}$ adds roughly $((w-1)^2 + \epsilon_w)/4 \approx L^2$ terminal blocks, whose normalized size is $\sim L^2 / a^{1/3}$. Increasing the cutoff to reduce discreteness simultaneously increases the endpoint correction at fixed $a$.

Other unresolved assumptions include correlations between lattice points, arithmetic phase effects, and dependence between parent and ancestor exclusion events. The Poisson model does **not** make individual terminal blocks independent samples of a Poisson mean near $1.075$.

---

## 4. Controlled Cutoff and Instance Sweep

Using the unchanged exact geometry implementation, deterministic instance families at factor widths $n \in \{20, 22, 24\}$ with primes just above $(0.65, 0.85)$, $(0.57, 0.91)$, and $(0.73, 0.97) \times 2^n$ are swept across leaf cutoffs $L \in \{4, 8, 16, 24, 32, 48\}$ at `curvature_skip_threshold=8` (54 runs total).

Observed $D / a^{1/3}$ on the 48-bit instances:

| Leaf cutoff | 0.65 / 0.85 family | 0.57 / 0.91 family | 0.73 / 0.97 family |
|---:|---:|---:|---:|
| 4 | 0.977009 | 0.962882 | 0.987481 |
| 8 | 1.025469 | 1.021640 | 1.032916 |
| 16 | 1.047895 | 1.048645 | 1.063217 |
| 24 | 1.058904 | 1.058293 | 1.063217 |
| 32 | 1.058904 | 1.058293 | 1.070578 |
| 48 | 1.039007 | 1.045645 | 1.070578 |

Equal values for different cutoffs arise because they stop on the same dyadic bisection level—an algorithmic dependence on the subdivision, not random sampling noise.

---

## 5. The Curvature Skip Changes the Population Being Measured

The skip guard bisects without evaluating the certified bound whenever $a w^3 > 8 x_{\text{mid}}^3$ ($\lambda \approx 4$, where emptiness is unlikely but not impossible). Skipping preserves exactness, but bypasses real pruning opportunities and increases $D$.

**44-bit reference instance (`a = 9,719,716,679,531`, leaf cutoff 24):**

| Skip threshold | Terminal blocks $D$ | $D / a^{1/3}$ | Direct checks |
|---:|---:|---:|---:|
| 8 | 22,454 | 1.052146 | 534,130 |
| 0 (disabled) | 22,294 | 1.044648 | 530,323 |

Traced witness of a skipped zero-bound interval: `[251183, 251277]` (48 odd candidates, certified bound `0`). Traced terminal-width histogram: `4,766` blocks of width 23 and `17,688` of width 24 (`22,454` blocks, `534,130` checks).

**56-bit reference instance (leaf cutoff 24):**

| Skip threshold | Terminal blocks $D$ | $D / a^{1/3}$ | Direct checks |
|---:|---:|---:|---:|
| 8 (original recorded run) | 365,454 | 1.070275 | 8,693,432 |
| 0 (disabled control) | 363,208 | 1.063697 | 8,639,992 |

Disabling the skip reduces $D / a^{1/3}$ by `0.006578`—larger than the original `0.004490` gap to `1.074764`. The apparent closeness to the continuous prediction therefore depends materially on a performance setting.

---

## 6. Reproduction and Interpretation

```sh
PYTHONPATH=src python experiments/curvature_constant_audit.py
```

Outputs are stored in `results/curvature_constant_audit.json`. The data support approximate cube-root growth of terminal-block work over the measured family, with the continuous Poisson integral giving the right order-1 heuristic scale, but threshold sensitivity and skip sensitivity must accompany any constant comparison.
