"""Audit terminal-block normalization across sizes, instances and leaf cutoffs.

Standard library only; run with PYTHONPATH=src python experiments/curvature_constant_audit.py.
This is a controlled sensitivity experiment, not a proof of a limiting constant.
"""

from __future__ import annotations

import inspect
import json
import math
import sys
from collections import Counter
from pathlib import Path
from time import perf_counter

from arithmetic_ddnnf.geometry import find_divisors_in_range


def is_prime(value: int) -> bool:
    if value < 2:
        return False
    if value % 2 == 0:
        return value == 2
    return all(value % d for d in range(3, math.isqrt(value) + 1, 2))


def next_prime(value: int) -> int:
    value |= 1
    while not is_prime(value):
        value += 2
    return value


def measure(p: int, q: int, cutoff: int, skip: int, label: str) -> dict:
    a = p * q
    started = perf_counter()
    divisors, stats = find_divisors_in_range(
        a,
        2,
        math.isqrt(a),
        leaf_threshold=cutoff,
        curvature_skip_threshold=skip,
    )
    assert divisors == [min(p, q)]
    # Full binary tree: I=(tested-pruned)+skipped, leaves=I+1.
    # Leaves are either pruned intervals or terminal direct-check blocks.
    blocks = (
        stats.intervals_tested
        + stats.intervals_skipped
        - 2 * stats.intervals_pruned
        + 1
    )
    assert blocks > 0 and blocks <= stats.direct_checks <= cutoff * blocks
    scale = a ** (1 / 3)
    return {
        "label": label,
        "p": p,
        "q": q,
        "a": a,
        "product_bits": a.bit_length(),
        "leaf_threshold": cutoff,
        "curvature_skip_threshold": skip,
        "terminal_blocks": blocks,
        "direct_checks": stats.direct_checks,
        "mean_terminal_width": stats.direct_checks / blocks,
        "blocks_per_cube_root": blocks / scale,
        "checks_per_cube_root": stats.direct_checks / scale,
        "intervals_tested": stats.intervals_tested,
        "intervals_pruned": stats.intervals_pruned,
        "intervals_skipped": stats.intervals_skipped,
        "elapsed_seconds": perf_counter() - started,
    }


def trace_control(p: int, q: int) -> dict:
    """Count terminal blocks independently and capture a missed pruning opportunity."""
    lines, start = inspect.getsourcelines(find_divisors_in_range)
    terminal_line = start + next(
        i for i, line in enumerate(lines) if "stats.direct_checks += width" in line
    )
    skipped_line = start + next(
        i for i, line in enumerate(lines) if "stats.intervals_skipped += 1" in line
    )
    widths: Counter[int] = Counter()
    witness = None
    from arithmetic_ddnnf.geometry.floor_sum import certified_odd_divisor_upper_bound

    def trace(frame, event, arg):
        nonlocal witness
        if frame.f_code is not find_divisors_in_range.__code__:
            return None
        if event == "line":
            local = frame.f_locals
            if frame.f_lineno == terminal_line:
                widths[local["width"]] += 1
            elif frame.f_lineno == skipped_line and witness is None:
                left, right = local["l_t"], local["r_t"]
                if certified_odd_divisor_upper_bound(p * q, left, right) == 0:
                    witness = {
                        "lo": 2 * left + 1,
                        "hi": 2 * right + 1,
                        "odd_width": local["width"],
                        "certified_bound": 0,
                    }
        return trace

    previous = sys.gettrace()
    try:
        sys.settrace(trace)
        result = measure(p, q, 24, 8, "traced_control")
    finally:
        sys.settrace(previous)
    assert sum(widths.values()) == result["terminal_blocks"]
    assert sum(width * count for width, count in widths.items()) == result["direct_checks"]
    return {
        "terminal_width_histogram": dict(sorted(widths.items())),
        "skipped_zero_bound_witness": witness,
    }


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    baseline = json.loads((root / "results/geometry_scaling_optimized.json").read_text())
    historical = []
    for row in baseline:
        blocks = (
            row["intervals_tested"]
            + row["intervals_skipped"]
            - 2 * row["intervals_pruned"]
            + 1
        )
        historical.append(
            {
                "label": row["label"],
                "product_bits": row["product_bits"],
                "terminal_blocks": blocks,
                "blocks_per_cube_root": blocks / row["a"] ** (1 / 3),
                "mean_terminal_width": row["direct_checks"] / blocks,
            }
        )
    rows = []
    for bits in (20, 22, 24):
        for numerator_p, numerator_q in ((65, 85), (57, 91), (73, 97)):
            p = next_prime(numerator_p * (1 << bits) // 100)
            q = next_prime(numerator_q * (1 << bits) // 100)
            for cutoff in (4, 8, 16, 24, 32, 48):
                row = measure(p, q, cutoff, 8, f"{numerator_p}_{numerator_q}")
                rows.append(row)
                print(
                    f"bits={row['product_bits']:2d} instance={row['label']} "
                    f"L={cutoff:2d} blocks/a^(1/3)={row['blocks_per_cube_root']:.6f}",
                    flush=True,
                )
    # Measure whether skipping high-curvature bounds changes the leaf population.
    reference = next(
        row
        for row in rows
        if row["product_bits"] == 44
        and row["label"] == "65_85"
        and row["leaf_threshold"] == 24
    )
    control = measure(reference["p"], reference["q"], 24, 0, "skip_control")
    original56 = next(row for row in baseline if row["product_bits"] == 56)
    control56 = measure(original56["p"], original56["q"], 24, 0, "skip_control_56")
    traced = trace_control(reference["p"], reference["q"])
    output = {
        "continuous_poisson_constant": 2 ** (-1 / 3) * math.gamma(2 / 3),
        "historical": historical,
        "sweep": rows,
        "skip_control": control,
        "skip_control_block_difference": reference["terminal_blocks"]
        - control["terminal_blocks"],
        "skip_control_56": control56,
        "trace_control": traced,
        "interpretation": "Deterministic instance sensitivity; terminal blocks are not independent Poisson samples.",
    }
    (root / "results/curvature_constant_audit.json").write_text(
        json.dumps(output, indent=2) + "\n"
    )


if __name__ == "__main__":
    main()
