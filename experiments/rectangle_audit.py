"""Exhaustive small-width rectangle audit; Python standard library only.

Run: python experiments/rectangle_audit.py
Enumerates every balanced variable partition, and every distinct nonempty
intersection of row neighborhoods. Every maximal biclique is represented by
one such intersection, so the maximum rectangle size is exact, not sampled.
"""

from __future__ import annotations

import json
from pathlib import Path


def maximum_rectangle(models: list[int], side_a: int, full: int) -> tuple[int, int]:
    side_b = full ^ side_a
    columns = {value: i for i, value in enumerate(sorted({m & side_b for m in models}))}
    rows: dict[int, int] = {}
    for model in models:
        row = model & side_a
        rows[row] = rows.get(row, 0) | (1 << columns[model & side_b])
    intersections: set[int] = set()
    for neighbors in rows.values():
        intersections.update({neighbors} | {old & neighbors for old in intersections})
    intersections.discard(0)
    best = 0
    best_rows = 0
    for common in intersections:
        count = sum(neighbors & common == common for neighbors in rows.values())
        size = count * common.bit_count()
        if size > best:
            best, best_rows = size, count
    return best, best_rows


def audit(operation: str, n: int) -> dict:
    operand_bits = (2 if operation == "multiplication" else 1) * n
    total_bits = operand_bits + 2 * n
    full = (1 << total_bits) - 1
    operand_mask = (1 << operand_bits) - 1
    if operation == "multiplication":
        models = [
            x | (y << n) | ((x * y) << (2 * n))
            for x in range(1 << n)
            for y in range(1 << n)
        ]
        essential_models = [
            m
            for m in models
            if (m & ((1 << n) - 1)) and ((m >> n) & ((1 << n) - 1))
        ]
    else:
        models = [x | ((x * x) << n) for x in range(1 << n)]
        essential_models = models
    model_set = set(models)
    # This is the pointwise certificate premise, checked on the complete graph.
    for model in essential_models:
        for bit in range(operand_bits):
            assert model ^ (1 << bit) not in model_set
    maximum = 0
    witness = None
    partitions = 0
    for side_a in range(1, full):
        if not side_a & 1:  # One representative of each unordered partition.
            continue
        weight = (side_a & operand_mask).bit_count()
        if not operand_bits <= 3 * weight <= 2 * operand_bits:
            continue
        partitions += 1
        size, _ = maximum_rectangle(models, side_a, full)
        # Integer form of size <= 2^(2*operand_bits/3).
        assert size**3 <= 1 << (2 * operand_bits)
        if size > maximum:
            maximum, witness = size, side_a
    return {
        "operation": operation,
        "width": n,
        "models": len(models),
        "full_operand_certificate_models": len(essential_models),
        "balanced_partitions": partitions,
        "maximum_rectangle": maximum,
        "witness_side_a_mask": witness,
        "variable_order": "X LSB first, then Y LSB first (multiplication only), then Z LSB first",
    }


def main() -> None:
    # Independent brute-force check on all 512 labeled 3-by-3 bipartite graphs.
    for graph in range(1 << 9):
        models = [
            row | (col << 2)
            for row in range(3)
            for col in range(3)
            if graph & (1 << (3 * row + col))
        ]
        expected = 0
        for chosen_rows in range(1, 1 << 3):
            common = sum(
                all(
                    graph & (1 << (3 * row + col))
                    for row in range(3)
                    if chosen_rows & (1 << row)
                )
                for col in range(3)
            )
            expected = max(expected, chosen_rows.bit_count() * common)
        assert maximum_rectangle(models, 3, 15)[0] == expected
    results = [audit("multiplication", n) for n in range(1, 4)]
    results += [audit("squaring", n) for n in range(2, 6)]
    output = Path(__file__).resolve().parents[1] / "results" / "rectangle_audit.json"
    output.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    for row in results:
        print(
            f"{row['operation']:14s} n={row['width']} "
            f"partitions={row['balanced_partitions']:5d} "
            f"max_rectangle={row['maximum_rectangle']:3d}"
        )


if __name__ == "__main__":
    main()
