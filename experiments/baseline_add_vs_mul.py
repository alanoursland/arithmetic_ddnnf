"""Baseline scaling benchmark: universal addition vs. schoolbook multiplication.

Measures offline ModeNexus compilation cost (time, nodes, edges, decisions,
cache hits) and online exact model counting time across operand widths and
variable-ordering strategies under explicit resource budgets.
"""

from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Any, Dict, List

from arithmetic_ddnnf.compilers import compile_boolean_cnf
from arithmetic_ddnnf.counting import exact_conditioned_count
from arithmetic_ddnnf.encodings import (
    encode_ripple_carry_addition,
    encode_schoolbook_multiplication,
)


def run_baseline(
    add_widths: List[int],
    mul_widths: List[int],
    *,
    timeout_seconds: float = 10.0,
    max_nodes: int = 200_000,
) -> List[Dict[str, Any]]:
    rows: List[Dict[str, Any]] = []

    configs = [
        ("add", encode_ripple_carry_addition, add_widths),
        ("mul", encode_schoolbook_multiplication, mul_widths),
    ]

    for op_name, encoder_fn, widths in configs:
        for n in widths:
            enc = encoder_fn(n)
            strategies = [
                ("dynamic", "dynamic", None),
                ("minfill", "minfill", None),
                ("interleaved", "dynamic", enc.interleaved_var_order()),
            ]
            for strat_name, heuristic, var_order in strategies:
                res = compile_boolean_cnf(
                    enc.cnf,
                    heuristic=heuristic,
                    var_order=var_order,
                    smooth=True,
                    timeout_seconds=timeout_seconds,
                    max_nodes=max_nodes,
                )

                count_val = None
                count_ms = None
                if res.status == "ok" and res.circuit is not None:
                    t0 = time.perf_counter()
                    count_val = exact_conditioned_count(res.circuit)
                    count_ms = (time.perf_counter() - t0) * 1000.0
                    assert count_val == (1 << (2 * n)), (
                        f"count mismatch for {op_name} n={n}: "
                        f"got {count_val}, expected {1 << (2 * n)}"
                    )

                row: Dict[str, Any] = {
                    "operation": op_name,
                    "encoding": enc.name,
                    "width": n,
                    "strategy": strat_name,
                    "primary_vars": enc.num_primary_vars,
                    "aux_vars": enc.num_aux_vars,
                    "clauses": enc.num_clauses,
                    "status": res.status,
                    "compile_s": round(res.elapsed_seconds, 5),
                    "nodes": res.node_count,
                    "edges": res.edge_count,
                    "decisions": res.stats.decisions if res.stats else None,
                    "cache_hits": res.stats.cache_hits if res.stats else None,
                    "cache_entries": (
                        res.stats.cache_entries if res.stats else None
                    ),
                    "model_count": count_val,
                    "count_ms": round(count_ms, 4) if count_ms is not None else None,
                }
                rows.append(row)
                print(
                    f"{op_name:3s} n={n:2d} {strat_name:11s} | "
                    f"vars={enc.cnf.num_vars:3d} cl={enc.num_clauses:3d} | "
                    f"status={res.status:15s} "
                    f"t={row['compile_s']:8.4f}s "
                    f"nodes={str(row['nodes']):>7s} "
                    f"edges={str(row['edges']):>7s} "
                    f"dec={str(row['decisions']):>6s} "
                    f"hits={str(row['cache_hits']):>6s}"
                )
    return rows


def main() -> None:
    rows = run_baseline(
        add_widths=[2, 3, 4, 5, 6, 7, 8],
        mul_widths=[2, 3, 4, 5, 6],
        timeout_seconds=10.0,
        max_nodes=200_000,
    )
    out_dir = Path("results")
    out_dir.mkdir(exist_ok=True)
    out_path = out_dir / "baseline_add_vs_mul.json"
    out_path.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {len(rows)} records to {out_path}")


if __name__ == "__main__":
    main()
