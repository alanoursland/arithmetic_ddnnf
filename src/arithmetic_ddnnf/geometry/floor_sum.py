"""Exact O(log a) floor_sum and certified k=1 odd-lattice hyperbola exclusion.

For an odd integer ``a >= 3`` and odd candidate divisors ``d = 2t + 1``
(``t >= 1``), every divisor ``d | a`` has an odd quotient ``2s + 1``, yielding
the exact divisor indicator:

    1[(2t + 1) | a] = floor(-1/2 + a / (4t + 2))
                    - floor(-1/2 + (a - 2) / (4t + 2))

On any interval ``t in [t0, t1]`` (``t0 >= 1``), convexity of the hyperbola
gives exact rational affine bounds:
  - Secant upper bound:           U(t) >= f(t)
  - Midpoint-tangent lower bound: L(t) <= g(t)

Summing ``floor(U(t)) - floor(L(t))`` via the exact integer Euclidean
``floor_sum`` gives a 100% certified upper bound ``B(t0, t1)`` on the number
of odd divisors in ``[2*t0 + 1, 2*t1 + 1]``. Whenever ``B(t0, t1) == 0``, the
entire interval is provably divisor-free and pruned in O(log a) time.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Tuple


def floor_sum(n: int, m: int, a: int, b: int) -> int:
    """Compute ``sum_{i=0}^{n-1} floor((a * i + b) / m)`` for ``n, a, b >= 0, m > 0``.

    Uses the standard iterative Euclidean lattice-point reduction in O(log m)
    exact integer operations (zero floating point).
    """
    _divmod = divmod
    ans = 0
    while True:
        if a >= m:
            q, a = _divmod(a, m)
            ans += ((n - 1) * n >> 1) * q
        if b >= m:
            q, b = _divmod(b, m)
            ans += n * q
        y_max = a * n + b
        if y_max < m:
            return ans
        n, b = _divmod(y_max, m)
        m, a = a, m


def floor_sum_signed(n: int, m: int, a: int, b: int) -> int:
    """Compute ``sum_{i=0}^{n-1} floor((a * i + b) / m)`` for arbitrary ints ``a, b`` and ``m > 0``."""
    if n <= 0:
        return 0
    if m <= 0:
        raise ValueError(f"modulus m must be positive; got {m}")
    _divmod = divmod
    ans = 0
    if a < 0:
        q, a = _divmod(a, m)
        ans += ((n - 1) * n >> 1) * q
    if b < 0:
        q, b = _divmod(b, m)
        ans += n * q
    while True:
        if a >= m:
            q, a = _divmod(a, m)
            ans += ((n - 1) * n >> 1) * q
        if b >= m:
            q, b = _divmod(b, m)
            ans += n * q
        y_max = a * n + b
        if y_max < m:
            return ans
        n, b = _divmod(y_max, m)
        m, a = a, m


def certified_odd_divisor_upper_bound(a: int, t0: int, t1: int) -> int:
    """Certified upper bound on ``#{t in [t0, t1] : (2t + 1) | a}`` for odd ``a >= 3, t0 >= 1``.

    Computes ``sum_{t=t0}^{t1} floor(U(t)) - sum_{t=t0}^{t1} floor(L(t))``
    in O(log a) exact integer arithmetic. Since ``a``, ``a - 2``, ``d0``, ``d1``,
    and ``dm`` are all odd, both numerators and denominators cancel a factor of 2.
    """
    if t0 > t1:
        return 0
    if a < 3 or (a & 1) == 0:
        raise ValueError(f"a must be an odd integer >= 3; got {a}")
    if t0 < 1:
        raise ValueError(f"t0 must be >= 1 (d >= 3); got {t0}")

    n = t1 - t0 + 1
    d0 = 2 * t0 + 1
    d1 = 2 * t1 + 1
    tm = (t0 + t1) >> 1
    dm = 2 * tm + 1
    a2 = a - 2

    # Secant upper bound (factor of 2 cancelled):
    # U(t1 - i) = (a * i + d0 * ((a - d1) >> 1)) / (d0 * d1)
    upper_sum = floor_sum_signed(
        n,
        d0 * d1,
        a,
        d0 * ((a - d1) >> 1),
    )

    # Midpoint-tangent lower bound at tm (factor of 2 cancelled):
    # L(t1 - i) = (a2 * i + dm * ((a2 - dm) >> 1) - a2 * (t1 - tm)) / (dm * dm)
    lower_sum = floor_sum_signed(
        n,
        dm * dm,
        a2,
        dm * ((a2 - dm) >> 1) - a2 * (t1 - tm),
    )

    return upper_sum - lower_sum


@dataclass
class BoundedDivisorStats:
    """Work telemetry for certified odd-lattice branch-and-bound divisor search."""

    intervals_tested: int = 0
    intervals_pruned: int = 0
    intervals_skipped: int = 0
    direct_checks: int = 0
    max_depth: int = 0


def find_divisors_in_range(
    a: int,
    lo: int,
    hi: int,
    *,
    leaf_threshold: int = 24,
    curvature_skip_threshold: int = 8,
    stop_after_first: bool = False,
) -> Tuple[List[int], BoundedDivisorStats]:
    """Find all divisors of odd ``a >= 3`` in ``[lo, hi]`` via certified k=1 exclusion.

    Returns ``(sorted_divisors, stats)``. If ``stop_after_first=True``, stops
    as soon as the first divisor in ``[lo, hi]`` is found.

    ``curvature_skip_threshold`` skips ``floor_sum`` and bisects immediately
    whenever ``a * width**3 > curvature_skip_threshold * dm**3`` (where ``width``
    is the odd-integer count and ``dm`` is the midpoint divisor), avoiding
    doomed ancestor calls without affecting soundness. Set to ``0`` to disable.
    """
    if a < 3 or (a & 1) == 0:
        raise ValueError(f"a must be an odd integer >= 3; got {a}")
    stats = BoundedDivisorStats()
    found: List[int] = []

    if lo > hi:
        return found, stats

    if lo <= 1 <= hi:
        found.append(1)
        if stop_after_first:
            return found, stats

    # Convert [max(lo, 3), hi] to odd-index interval [t0, t1] where d = 2t + 1.
    start_d = max(lo, 3)
    if (start_d & 1) == 0:
        start_d += 1
    end_d = hi
    if (end_d & 1) == 0:
        end_d -= 1
    if start_d > end_d:
        return found, stats

    t0 = (start_d - 1) >> 1
    t1 = (end_d - 1) >> 1

    _divmod = divmod
    a2 = a - 2
    use_skip = curvature_skip_threshold > 0
    max_depth = 0

    # Explicit DFS stack: (left_t, right_t, depth)
    stack: List[Tuple[int, int, int]] = [(t0, t1, 0)]
    pop = stack.pop
    append = stack.append

    while stack:
        l_t, r_t, depth = pop()
        if depth > max_depth:
            max_depth = depth

        width = r_t - l_t + 1
        if width <= leaf_threshold:
            stats.direct_checks += width
            for d in range(2 * l_t + 1, 2 * r_t + 2, 2):
                if a % d == 0:
                    found.append(d)
                    if stop_after_first:
                        stats.max_depth = max_depth
                        found.sort()
                        return found, stats
            continue

        mid = (l_t + r_t) >> 1
        dm = 2 * mid + 1
        if use_skip:
            if a * (width * width * width) > curvature_skip_threshold * (dm * dm * dm):
                stats.intervals_skipped += 1
                nd = depth + 1
                append((mid + 1, r_t, nd))
                append((l_t, mid, nd))
                continue

        stats.intervals_tested += 1

        # Inlined secant upper sum: U(r_t - i) = (a * i + d0 * ((a - d1) >> 1)) / (d0 * d1)
        d0 = 2 * l_t + 1
        d1 = 2 * r_t + 1
        n = width
        m = d0 * d1
        aa = a
        bb = d0 * ((a - d1) >> 1)
        u_sum = 0
        if bb < 0:
            q, bb = _divmod(bb, m)
            u_sum += n * q
        while True:
            if aa >= m:
                q, aa = _divmod(aa, m)
                u_sum += ((n - 1) * n >> 1) * q
            if bb >= m:
                q, bb = _divmod(bb, m)
                u_sum += n * q
            y_max = aa * n + bb
            if y_max < m:
                break
            n, bb = _divmod(y_max, m)
            m, aa = aa, m

        # Inlined midpoint-tangent lower sum:
        # L(r_t - i) = (a2 * i + dm * ((a2 - dm) >> 1) - a2 * (r_t - mid)) / (dm * dm)
        n = width
        m = dm * dm
        aa = a2
        bb = dm * ((a2 - dm) >> 1) - a2 * (r_t - mid)
        l_sum = 0
        if bb < 0:
            q, bb = _divmod(bb, m)
            l_sum += n * q
        while True:
            if aa >= m:
                q, aa = _divmod(aa, m)
                l_sum += ((n - 1) * n >> 1) * q
            if bb >= m:
                q, bb = _divmod(bb, m)
                l_sum += n * q
            y_max = aa * n + bb
            if y_max < m:
                break
            n, bb = _divmod(y_max, m)
            m, aa = aa, m

        if u_sum == l_sum:
            stats.intervals_pruned += 1
            continue

        nd = depth + 1
        append((mid + 1, r_t, nd))
        append((l_t, mid, nd))

    stats.max_depth = max_depth
    found.sort()
    return found, stats


def count_divisors_in_range(
    a: int,
    lo: int,
    hi: int,
    *,
    leaf_threshold: int = 24,
    curvature_skip_threshold: int = 8,
) -> Tuple[int, BoundedDivisorStats]:
    """Compute exact ``C_a(lo, hi) = #{d in [lo, hi] : d | a}`` for odd ``a >= 3``."""
    divisors, stats = find_divisors_in_range(
        a,
        lo,
        hi,
        leaf_threshold=leaf_threshold,
        curvature_skip_threshold=curvature_skip_threshold,
        stop_after_first=False,
    )
    return len(divisors), stats


def generate_dyadic_floorsum_clauses(
    a: int,
    n: int,
    x_vars: Tuple[int, ...],
    box_lo: int,
    box_hi: int,
    max_prefix_bits: int,
    curvature_skip_threshold: int = 8,
) -> Tuple[List[Tuple[int, ...]], dict[str, int]]:
    """Emit Lean-certified dyadic MSB prefix blocking clauses wherever ``B(t0, t1) == 0``.

    A prefix ``P`` of length ``p`` in ``1..max_prefix_bits`` fixes the top ``p`` bits
    ``(x_{n-1}, ..., x_{n-p}) = P`` and covers ``X in [P * 2^(n-p), (P + 1) * 2^(n-p) - 1]``.
    Whenever ``certified_odd_divisor_upper_bound(a, t0, t1) == 0`` on the odd
    candidates in that dyadic sub-interval intersected with ``[box_lo, box_hi]``,
    this function emits the ``p``-literal blocking clause excluding that MSB prefix.
    """
    clauses: List[Tuple[int, ...]] = []
    stats = {
        "dyadic_tested": 0,
        "dyadic_pruned": 0,
        "dyadic_skipped": 0,
        "odd_candidates_pruned": 0,
    }

    stack: List[Tuple[int, int]] = [(0, 0)]
    while stack:
        pref_val, p = stack.pop()
        shift = n - p
        sub_lo = pref_val << shift
        sub_hi = ((pref_val + 1) << shift) - 1

        lo = max(box_lo, sub_lo, 3)
        hi = min(box_hi, sub_hi)
        if lo % 2 == 0:
            lo += 1
        if hi % 2 == 0:
            hi -= 1
        if lo > hi:
            continue

        t0 = (lo - 1) >> 1
        t1 = (hi - 1) >> 1
        width = t1 - t0 + 1

        if p > 0:
            tm = (t0 + t1) >> 1
            dm = 2 * tm + 1
            skip = (
                curvature_skip_threshold > 0
                and p < max_prefix_bits
                and a * (width ** 3) > curvature_skip_threshold * (dm ** 3)
            )
            if skip:
                stats["dyadic_skipped"] += 1
            else:
                stats["dyadic_tested"] += 1
                if certified_odd_divisor_upper_bound(a, t0, t1) == 0:
                    stats["dyadic_pruned"] += 1
                    stats["odd_candidates_pruned"] += width
                    clause = tuple(
                        (
                            -x_vars[n - 1 - j]
                            if ((pref_val >> (p - 1 - j)) & 1)
                            else x_vars[n - 1 - j]
                        )
                        for j in range(p)
                    )
                    clauses.append(clause)
                    continue

        if p < max_prefix_bits:
            stack.append(((pref_val << 1) | 1, p + 1))
            stack.append(((pref_val << 1) | 0, p + 1))

    return clauses, stats
