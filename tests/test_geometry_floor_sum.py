"""Exhaustive and randomized tests for exact floor_sum and k=1 odd-lattice exclusion."""

from __future__ import annotations

import math
import random

import pytest

from arithmetic_ddnnf.geometry import (
    certified_odd_divisor_upper_bound,
    count_divisors_in_range,
    find_divisors_in_range,
    floor_sum_signed,
    generate_dyadic_floorsum_clauses,
)


def _naive_floor_sum(n: int, m: int, a: int, b: int) -> int:
    return sum((a * i + b) // m for i in range(n))


def test_floor_sum_signed_matches_naive() -> None:
    rng = random.Random(42)
    for _ in range(200):
        n = rng.randint(0, 40)
        m = rng.randint(1, 50)
        a = rng.randint(-200, 200)
        b = rng.randint(-200, 200)
        assert floor_sum_signed(n, m, a, b) == _naive_floor_sum(n, m, a, b)


@pytest.mark.parametrize(
    "a",
    [
        15,              # 3 * 5
        49,              # 7^2
        101,             # prime
        2183,            # 37 * 59
        15015,           # 3 * 5 * 7 * 11 * 13
        29999,           # 131 * 229
        506951,          # 613 * 827
        8155519,         # 2311 * 3529
    ],
)
def test_find_and_count_divisors_exact(a: int) -> None:
    sqrt_a = math.isqrt(a)
    expected = [d for d in range(2, sqrt_a + 1) if a % d == 0]
    found, stats = find_divisors_in_range(a, 2, sqrt_a)
    assert found == expected
    count, _ = count_divisors_in_range(a, 2, sqrt_a)
    assert count == len(expected)


def test_certified_upper_bound_never_underestimates() -> None:
    rng = random.Random(123)
    for a in [2183, 15015, 29999, 506951]:
        max_t = (math.isqrt(a) - 1) // 2
        for _ in range(60):
            t0 = rng.randint(1, max_t)
            t1 = rng.randint(t0, max_t)
            true_cnt = sum(1 for t in range(t0, t1 + 1) if a % (2 * t + 1) == 0)
            bound = certified_odd_divisor_upper_bound(a, t0, t1)
            assert bound >= true_cnt, (
                f"underestimated for a={a}, t=[{t0},{t1}]: bound={bound} < {true_cnt}"
            )


def test_subinterval_queries_and_stop_after_first() -> None:
    # n=12 semiprime 2311 * 3529 = 8155519
    a = 2311 * 3529
    # Window containing 2311
    found, _ = find_divisors_in_range(a, 1799, 2823)
    assert found == [2311]
    # Window excluding 2311
    found_empty, _ = find_divisors_in_range(a, 1000, 2309)
    assert found_empty == []
    # stop_after_first
    first, _ = find_divisors_in_range(a, 2, math.isqrt(a), stop_after_first=True)
    assert first == [2311]


def test_dyadic_floorsum_clauses_preserve_all_divisors() -> None:
    x_vars = tuple(range(1, 13))  # 12-bit X (x_vars[0] = LSB, x_vars[11] = MSB)
    a = 3 * 5 * 7 * 11 * 13 * 17 * 23  # 5,870,865
    box_lo, box_hi = 1434, 2422
    clauses, stats = generate_dyadic_floorsum_clauses(
        a, 12, x_vars, box_lo, box_hi, max_prefix_bits=9, curvature_skip_threshold=8
    )
    assert stats["dyadic_pruned"] == len(clauses) > 0

    def _satisfies_all(x_val: int) -> bool:
        for cl in clauses:
            if not any(
                ((x_val >> (abs(lit) - 1)) & 1) == (1 if lit > 0 else 0)
                for lit in cl
            ):
                return False
        return True

    for x_val in range(box_lo, box_hi + 1):
        if a % x_val == 0:
            assert _satisfies_all(x_val), f"valid divisor {x_val} was falsely blocked"
