"""Control check: does MSB-first branching fix the msb_first conditioning slowdown?

Compares interleaved (LSB-to-MSB), msb_operand_order (MSB-to-LSB), and minfill
on the msb_first fixed-Z schedule at n=6 and n=7.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Dict, List

from modenexus import model_count

from arithmetic_ddnnf.compilers import compile_boolean_cnf
from arithmetic_ddnnf.encodings import encode_schoolbook_multiplication


def main() -> None:
    instances = [
        (6, 37, 59, [2, 4, 6, 8, 10, 12]),
        (7, 71, 113, [4, 7, 10, 12, 14]),
    ]
    rows: List[Dict[str, Any]] = []

    for n, p, q, ks in instances:
        target = p * q
        num_z = 2 * n
        base_enc = encode_schoolbook_multiplication(n)
        orders = [
            ("interleaved_lsb", "dynamic", base_enc.interleaved_var_order()),
            ("msb_operands", "dynamic", base_enc.msb_operand_order()),
            ("minfill", "minfill", None),
        ]
        print(f"\n=== n={n} msb_first control ({p} * {q} = {target}) ===")
        for k in ks:
            indices = [num_z - 1 - i for i in range(k)]
            z_bits = {idx: bool((target >> idx) & 1) for idx in indices}
            enc = base_enc.with_unit_evidence(base_enc.evidence_for(z_bits=z_bits))
            for name, heur, var_order in orders:
                res = compile_boolean_cnf(
                    enc.cnf,
                    heuristic=heur,
                    var_order=var_order,
                    smooth=True,
                    timeout_seconds=10.0,
                    max_nodes=250_000,
                )
                mc = (
                    model_count(res.circuit)
                    if res.status == "ok" and res.circuit is not None
                    else None
                )
                row = {
                    "width": n,
                    "target": target,
                    "k_fixed": k,
                    "order": name,
                    "status": res.status,
                    "compile_s": round(res.elapsed_seconds, 5),
                    "nodes": res.node_count,
                    "edges": res.edge_count,
                    "decisions": res.stats.decisions if res.stats else None,
                    "model_count": mc,
                }
                rows.append(row)
                print(
                    f"n={n} k={k:2d}/{num_z:2d} {name:15s} | "
                    f"status={res.status:15s} "
                    f"t={row['compile_s']:8.4f}s "
                    f"nodes={str(row['nodes']):>6s} "
                    f"edges={str(row['edges']):>7s} "
                    f"dec={str(row['decisions']):>6s} "
                    f"models={str(mc):>5s}"
                )

    out_path = Path("results") / "msb_order_control.json"
    out_path.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {len(rows)} records to {out_path}")


if __name__ == "__main__":
    main()
