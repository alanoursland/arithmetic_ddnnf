"""Benchmark: FD partial-Z (midpoint k=n) and full-Z factoring across radices.

Tests whether multi-bit FD digit tables break MSB carry-chain blindness compared
to binary CNF on apples-to-apples bit widths:
  - n=6  (37 * 59   =   2183): fd_bin vs. fd_radix4 (L=3) vs. fd_radix8 (L=2)
  - n=8  (131 * 229 =  29999): fd_bin vs. fd_radix4 (L=4)
  - n=9  (293 * 419 = 122767): fd_bin vs. fd_radix8 (L=3, past degenerate L=2)
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Dict, List, Tuple

from modenexus import fd as mn_fd

from arithmetic_ddnnf.compilers import compile_fd_cnf
from arithmetic_ddnnf.encodings import (
    boolean_encoding_to_fd,
    encode_fd_radix_multiplication,
    encode_schoolbook_multiplication,
)


def main() -> None:
    timeout_s = 12.0
    max_nodes = 250_000
    rows: List[Dict[str, Any]] = []

    cases: List[Tuple[int, int, int, List[int]]] = [
        (6, 37, 59, [1, 2, 3]),
        (8, 131, 229, [1, 2]),
        (9, 293, 419, [1, 3]),
    ]

    for n, p, q, bit_sizes in cases:
        target = p * q
        print(f"\n=== n={n} semiprime {p} * {q} = {target} ===")

        for b in bit_sizes:
            if b == 1:
                base_enc = boolean_encoding_to_fd(encode_schoolbook_multiplication(n))
                family = "fd_bin"
            else:
                base_enc = encode_fd_radix_multiplication(n, b)
                family = f"fd_radix{1 << b}"

            z_digits = base_enc.z_limb_values(target)
            num_z = len(base_enc.z_vars)
            half_z = num_z // 2

            workloads = [
                ("lsb_mid", {base_enc.z_vars[i]: z_digits[i] for i in range(half_z)}),
                (
                    "msb_mid",
                    {
                        base_enc.z_vars[num_z - 1 - i]: z_digits[num_z - 1 - i]
                        for i in range(half_z)
                    },
                ),
                ("full_z", {base_enc.z_vars[i]: z_digits[i] for i in range(num_z)}),
            ]

            for w_name, ev in workloads:
                enc = base_enc.with_unit_evidence(ev)
                orders = [
                    ("interleaved", base_enc.interleaved_var_order()),
                    ("msb_operands", base_enc.msb_operand_order()),
                ]
                for ord_name, var_order in orders:
                    res = compile_fd_cnf(
                        enc.cnf,
                        var_order=var_order,
                        smooth=True,
                        timeout_seconds=timeout_s,
                        max_nodes=max_nodes,
                    )
                    mc = (
                        mn_fd.model_count(res.circuit)
                        if res.status == "ok" and res.circuit is not None
                        else None
                    )
                    row = {
                        "width": n,
                        "target": target,
                        "family": family,
                        "radix": 1 << b,
                        "workload": w_name,
                        "order": ord_name,
                        "num_vars": enc.num_vars,
                        "num_clauses": enc.num_clauses,
                        "status": res.status,
                        "compile_s": round(res.elapsed_seconds, 5),
                        "nodes": res.node_count,
                        "edges": res.edge_count,
                        "decisions": res.stats.decisions if res.stats else None,
                        "model_count": mc,
                    }
                    rows.append(row)
                    print(
                        f"n={n} {family:9s} {w_name:7s} {ord_name:12s} | "
                        f"status={res.status:15s} "
                        f"t={row['compile_s']:8.4f}s "
                        f"nodes={str(row['nodes']):>6s} "
                        f"edges={str(row['edges']):>7s} "
                        f"dec={str(row['decisions']):>6s} "
                        f"models={str(mc):>5s}"
                    )

    out_path = Path("results") / "fd_partial_z_factoring.json"
    out_path.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {len(rows)} records to {out_path}")


if __name__ == "__main__":
    main()
