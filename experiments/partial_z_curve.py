"""Partial-Z conditioning curve experiment: sweeping k = 0 .. 2n fixed output bits.

Compares three bit-fixing schedules for a balanced odd semiprime target a = p * q:
  - lsb_first:  z_0, z_1, ..., z_{k-1}        (modular constraint Z == a mod 2^k)
  - msb_first:  z_{2n-1}, ..., z_{2n-k}       (dyadic interval bound on X * Y)
  - two_sided:  alternating LSB and MSB bits  (simultaneous modular + interval squeeze)

Records circuit size (nodes, edges), exact model count, decisions, cache hits,
and compilation wall-clock time under explicit resource budgets.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Dict, List, Tuple

from modenexus import model_count

from arithmetic_ddnnf.compilers import compile_boolean_cnf
from arithmetic_ddnnf.encodings import encode_schoolbook_multiplication


def bit_indices_for_schedule(num_z_bits: int, schedule: str, k: int) -> List[int]:
    """Return the first ``k`` bit indices of Z to fix under ``schedule``."""
    if schedule == "lsb_first":
        return list(range(k))
    if schedule == "msb_first":
        return [num_z_bits - 1 - i for i in range(k)]
    if schedule == "two_sided":
        order: List[int] = []
        lo, hi = 0, num_z_bits - 1
        while lo <= hi:
            order.append(lo)
            lo += 1
            if lo <= hi:
                order.append(hi)
                hi -= 1
        return order[:k]
    raise ValueError(f"unknown schedule {schedule!r}")


def run_partial_z_experiment(
    instances: List[Tuple[int, int, int]],
    *,
    timeout_seconds: float = 15.0,
    max_nodes: int = 250_000,
) -> List[Dict[str, Any]]:
    rows: List[Dict[str, Any]] = []
    schedules = ["lsb_first", "msb_first", "two_sided"]

    for n, p, q in instances:
        target = p * q
        assert target < (1 << (2 * n))
        base_enc = encode_schoolbook_multiplication(n)
        var_order = base_enc.interleaved_var_order()
        num_z = 2 * n

        print(f"\n=== n={n} semiprime {p} * {q} = {target} (0b{target:0{num_z}b}) ===")

        for schedule in schedules:
            print(f"\n--- schedule={schedule} ---")
            for k in range(num_z + 1):
                indices = bit_indices_for_schedule(num_z, schedule, k)
                z_bits = {idx: bool((target >> idx) & 1) for idx in indices}
                ev = base_enc.evidence_for(z_bits=z_bits)
                enc = base_enc.with_unit_evidence(ev)

                res = compile_boolean_cnf(
                    enc.cnf,
                    var_order=var_order,
                    smooth=True,
                    timeout_seconds=timeout_seconds,
                    max_nodes=max_nodes,
                )

                mc = None
                if res.status == "ok" and res.circuit is not None:
                    mc = model_count(res.circuit)

                row: Dict[str, Any] = {
                    "width": n,
                    "p": p,
                    "q": q,
                    "target": target,
                    "schedule": schedule,
                    "k_fixed": k,
                    "fixed_indices": indices,
                    "status": res.status,
                    "compile_s": round(res.elapsed_seconds, 5),
                    "nodes": res.node_count,
                    "edges": res.edge_count,
                    "decisions": res.stats.decisions if res.stats else None,
                    "cache_hits": res.stats.cache_hits if res.stats else None,
                    "model_count": mc,
                }
                rows.append(row)
                print(
                    f"n={n} {schedule:9s} k={k:2d}/{num_z:2d} | "
                    f"status={res.status:15s} "
                    f"t={row['compile_s']:8.4f}s "
                    f"nodes={str(row['nodes']):>7s} "
                    f"edges={str(row['edges']):>7s} "
                    f"dec={str(row['decisions']):>7s} "
                    f"models={str(mc):>7s}"
                )
    return rows


def main() -> None:
    # Balanced odd semiprimes for n = 6, 7, 8
    instances = [
        (6, 37, 59),    # 2183
        (7, 71, 113),   # 8023
        (8, 131, 229),  # 29999
    ]
    rows = run_partial_z_experiment(
        instances,
        timeout_seconds=10.0,
        max_nodes=250_000,
    )
    out_dir = Path("results")
    out_dir.mkdir(exist_ok=True)
    out_path = out_dir / "partial_z_curve.json"
    out_path.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {len(rows)} records to {out_path}")


if __name__ == "__main__":
    main()
