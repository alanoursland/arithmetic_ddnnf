"""Benchmark: k=1 odd-lattice floor_sum certified exclusion vs. CNF factoring & O(a^(1/3)) scaling.

Part 1: Direct apples-to-apples comparison on the exact n=10 and n=12 semiprimes
        and windows from results/range_factoring.json.
Part 2: Scaling sweep across balanced semiprimes from 16-bit to 44-bit products
        (factor widths n = 8..22), tracking intervals_tested, direct_checks,
        compression vs. odd candidates, and work / a^(1/3).
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

from arithmetic_ddnnf.geometry import find_divisors_in_range


def _is_prime(m: int) -> bool:
    if m < 2:
        return False
    if m % 2 == 0:
        return m == 2
    r = math.isqrt(m)
    d = 3
    while d <= r:
        if m % d == 0:
            return False
        d += 2
    return True


def _next_prime(start: int) -> int:
    cand = start if start % 2 == 1 else start + 1
    while not _is_prime(cand):
        cand += 2
    return cand


def _odd_count(lo: int, hi: int) -> int:
    if lo > hi:
        return 0
    first = lo if lo % 2 == 1 else lo + 1
    last = hi if hi % 2 == 1 else hi - 1
    return 0 if first > last else (last - first) // 2 + 1


def main() -> None:
    rows: List[Dict[str, Any]] = []

    print("=== Part 1: Direct Comparison vs. CNF range_factoring.py (n=10, 12) ===")
    direct_cases = [
        (10, 613, 827, 2, math.isqrt(613 * 827), "sym_break_X"),
        (10, 613, 827, 485, 712, "x_window"),
        (12, 2311, 3529, 2, math.isqrt(2311 * 3529), "sym_break_X"),
        (12, 2311, 3529, 1799, 2823, "x_window"),
    ]
    for n, p, q, lo, hi, label in direct_cases:
        a = p * q
        odd_x = _odd_count(lo, hi)
        t0 = time.perf_counter()
        divs, stats = find_divisors_in_range(a, lo, hi, leaf_threshold=4)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        assert divs == [p], f"expected [{p}], got {divs}"
        work = stats.intervals_tested + stats.direct_checks
        row = {
            "part": "cnf_comparison",
            "factor_bits": n,
            "product_bits": a.bit_length(),
            "p": p,
            "q": q,
            "a": a,
            "regime": label,
            "range": [lo, hi],
            "odd_candidates": odd_x,
            "intervals_tested": stats.intervals_tested,
            "intervals_pruned": stats.intervals_pruned,
            "direct_checks": stats.direct_checks,
            "total_work": work,
            "work_per_odd_x": round(work / odd_x, 4),
            "elapsed_ms": round(elapsed_ms, 4),
        }
        rows.append(row)
        print(
            f"n={n:2d} {label:11s} | oddX={odd_x:4d} | "
            f"tested={stats.intervals_tested:3d} pruned={stats.intervals_pruned:3d} "
            f"direct={stats.direct_checks:3d} | work/oddX={row['work_per_odd_x']:.3f} "
            f"t={elapsed_ms:6.3f}ms"
        )

    print("\n=== Part 2: O(a^(1/3)) Scaling Sweep (product bits 16 .. 44) ===")
    # Balanced semiprimes with p ~ 0.65 * 2^n, q ~ 0.85 * 2^n
    scaling_instances: List[Tuple[int, int, int]] = []
    for n in [8, 10, 12, 14, 16, 18, 20, 22]:
        p = _next_prime(int(0.65 * (1 << n)))
        q = _next_prime(int(0.85 * (1 << n)))
        scaling_instances.append((n, p, q))

    for n, p, q in scaling_instances:
        a = p * q
        sqrt_a = math.isqrt(a)
        odd_x = _odd_count(3, sqrt_a)
        a_cbrt = a ** (1.0 / 3.0)

        t0 = time.perf_counter()
        divs, stats = find_divisors_in_range(a, 2, sqrt_a, leaf_threshold=4)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        assert divs == [p], f"expected [{p}], got {divs}"

        work = stats.intervals_tested + stats.direct_checks
        row = {
            "part": "scaling",
            "factor_bits": n,
            "product_bits": a.bit_length(),
            "p": p,
            "q": q,
            "a": a,
            "odd_candidates": odd_x,
            "a_cbrt": round(a_cbrt, 2),
            "intervals_tested": stats.intervals_tested,
            "intervals_pruned": stats.intervals_pruned,
            "direct_checks": stats.direct_checks,
            "total_work": work,
            "work_per_odd_x": round(work / odd_x, 5),
            "tested_per_a_cbrt": round(stats.intervals_tested / a_cbrt, 3),
            "elapsed_ms": round(elapsed_ms, 3),
        }
        rows.append(row)
        print(
            f"n={n:2d} ({a.bit_length():2d}b) | oddX={odd_x:7d} a^(1/3)={a_cbrt:8.1f} | "
            f"tested={stats.intervals_tested:6d} pruned={stats.intervals_pruned:6d} "
            f"direct={stats.direct_checks:5d} | "
            f"work/oddX={row['work_per_odd_x']:.5f} "
            f"tested/a^(1/3)={row['tested_per_a_cbrt']:5.2f} "
            f"t={elapsed_ms:8.2f}ms"
        )

    out_path = Path("results") / "geometry_vs_cnf_factoring.json"
    out_path.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {len(rows)} records to {out_path}")


if __name__ == "__main__":
    main()
