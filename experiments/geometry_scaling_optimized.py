"""Optimized k=1 odd-lattice floor_sum scaling benchmark up to 56-bit semiprimes.

Compares baseline (leaf_threshold=4, curvature_skip=0) against optimized
(leaf_threshold=24, curvature_skip=8) at 36-44 bits, then pushes to 48, 52, 56 bits.
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Any, Dict, List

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
    first = lo if lo % 2 == 1 else lo + 1
    last = hi if hi % 2 == 1 else hi - 1
    return 0 if first > last else (last - first) // 2 + 1


def main() -> None:
    rows: List[Dict[str, Any]] = []

    print("=== Before vs. After (36b, 40b, 44b) + Push to 48b, 52b, 56b ===")
    for n in [18, 20, 22, 24, 26, 28]:
        p = _next_prime(int(0.65 * (1 << n)))
        q = _next_prime(int(0.85 * (1 << n)))
        a = p * q
        sqrt_a = math.isqrt(a)
        odd_x = _odd_count(3, sqrt_a)
        a_cbrt = a ** (1.0 / 3.0)

        configs = [("opt_L24_C8", 24, 8)]
        if n <= 22:
            configs.insert(0, ("base_L4_C0", 4, 0))

        for label, leaf_th, curv_th in configs:
            t0 = time.perf_counter()
            divs, stats = find_divisors_in_range(
                a,
                2,
                sqrt_a,
                leaf_threshold=leaf_th,
                curvature_skip_threshold=curv_th,
            )
            elapsed_ms = (time.perf_counter() - t0) * 1000.0
            assert divs == [p], f"expected [{p}], got {divs}"

            row = {
                "label": label,
                "factor_bits": n,
                "product_bits": a.bit_length(),
                "p": p,
                "q": q,
                "a": a,
                "odd_candidates": odd_x,
                "a_cbrt": round(a_cbrt, 2),
                "intervals_tested": stats.intervals_tested,
                "intervals_pruned": stats.intervals_pruned,
                "intervals_skipped": stats.intervals_skipped,
                "direct_checks": stats.direct_checks,
                "prune_rate": (
                    round(stats.intervals_pruned / stats.intervals_tested, 3)
                    if stats.intervals_tested
                    else 0.0
                ),
                "tested_per_a_cbrt": round(stats.intervals_tested / a_cbrt, 3),
                "elapsed_ms": round(elapsed_ms, 2),
            }
            rows.append(row)
            print(
                f"n={n:2d} ({a.bit_length():2d}b) {label:10s} | oddX={odd_x:9d} | "
                f"tested={stats.intervals_tested:7d} pruned={stats.intervals_pruned:7d} "
                f"({row['prune_rate']*100:4.1f}%) skip={stats.intervals_skipped:7d} "
                f"direct={stats.direct_checks:8d} | "
                f"t={elapsed_ms:8.2f}ms"
            )

    out_path = Path("results") / "geometry_scaling_optimized.json"
    out_path.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {len(rows)} records to {out_path}")


if __name__ == "__main__":
    main()
