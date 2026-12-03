"""Benchmark: compile_cnf vs. compile_fd (binary, radix-4, radix-8) on universal multiplication.

Reports nodes, edges, nodes / 4^n, edges / 4^n, decisions, cache hits, and
compile time so that radix fan-out compression is not confused with genuine
algebraic sharing.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Dict, List

from modenexus import fd as mn_fd, model_count

from arithmetic_ddnnf.compilers import compile_boolean_cnf, compile_fd_cnf
from arithmetic_ddnnf.encodings import (
    boolean_encoding_to_fd,
    encode_fd_radix_multiplication,
    encode_schoolbook_multiplication,
)


def main() -> None:
    timeout_s = 15.0
    max_nodes = 250_000
    rows: List[Dict[str, Any]] = []

    for n in [2, 3, 4, 5, 6]:
        four_n = 1 << (2 * n)
        print(f"\n=== n={n} (4^n = {four_n}) ===")

        # 1. Boolean compile_cnf baseline
        b_enc = encode_schoolbook_multiplication(n)
        for strat, heur, order in [
            ("minfill", "minfill", None),
            ("interleaved", "dynamic", b_enc.interleaved_var_order()),
        ]:
            res = compile_boolean_cnf(
                b_enc.cnf,
                heuristic=heur,
                var_order=order,
                smooth=True,
                timeout_seconds=timeout_s,
                max_nodes=max_nodes,
            )
            if res.status == "ok" and res.circuit is not None:
                assert model_count(res.circuit) == four_n
            row = _record("bool_cnf", 2, n, strat, b_enc.cnf.num_vars, b_enc.num_clauses, four_n, res)
            rows.append(row)
            _print_row(row)

        # 2. Domain-2 compile_fd on the exact same schoolbook CNF
        fd2_enc = boolean_encoding_to_fd(b_enc)
        for strat, heur, order in [
            ("dynamic", "dynamic", None),
            ("minfill", "minfill", None),
            ("dtree", "dtree", None),
            ("interleaved", "dynamic", fd2_enc.interleaved_var_order()),
        ]:
            res = compile_fd_cnf(
                fd2_enc.cnf,
                heuristic=heur,
                var_order=order,
                smooth=True,
                timeout_seconds=timeout_s,
                max_nodes=max_nodes,
            )
            if res.status == "ok" and res.circuit is not None:
                assert mn_fd.model_count(res.circuit) == four_n
            row = _record("fd_bin", 2, n, strat, fd2_enc.num_vars, fd2_enc.num_clauses, four_n, res)
            rows.append(row)
            _print_row(row)

        # 3. Native radix-4 (b=2) and radix-8 (b=3) block encodings where n % b == 0
        for b in (2, 3):
            if n % b != 0:
                continue
            radix = 1 << b
            r_enc = encode_fd_radix_multiplication(n, b)
            for strat, heur, order in [
                ("dynamic", "dynamic", None),
                ("minfill", "minfill", None),
                ("dtree", "dtree", None),
                ("interleaved", "dynamic", r_enc.interleaved_var_order()),
            ]:
                res = compile_fd_cnf(
                    r_enc.cnf,
                    heuristic=heur,
                    var_order=order,
                    smooth=True,
                    timeout_seconds=timeout_s,
                    max_nodes=max_nodes,
                )
                if res.status == "ok" and res.circuit is not None:
                    assert mn_fd.model_count(res.circuit) == four_n
                row = _record(
                    f"fd_radix{radix}",
                    radix,
                    n,
                    strat,
                    r_enc.num_vars,
                    r_enc.num_clauses,
                    four_n,
                    res,
                )
                rows.append(row)
                _print_row(row)

    out_path = Path("results") / "fd_vs_boolean_mul.json"
    out_path.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {len(rows)} records to {out_path}")


def _record(
    family: str,
    radix: int,
    n: int,
    strategy: str,
    num_vars: int,
    num_clauses: int,
    four_n: int,
    res,
) -> Dict[str, Any]:
    return {
        "family": family,
        "radix": radix,
        "width": n,
        "strategy": strategy,
        "num_vars": num_vars,
        "num_clauses": num_clauses,
        "status": res.status,
        "compile_s": round(res.elapsed_seconds, 5),
        "nodes": res.node_count,
        "edges": res.edge_count,
        "nodes_per_4n": (
            round(res.node_count / four_n, 3)
            if res.status == "ok" and res.node_count is not None
            else None
        ),
        "edges_per_4n": (
            round(res.edge_count / four_n, 3)
            if res.status == "ok" and res.edge_count is not None
            else None
        ),
        "decisions": res.stats.decisions if res.stats else None,
        "cache_hits": res.stats.cache_hits if res.stats else None,
    }


def _print_row(row: Dict[str, Any]) -> None:
    print(
        f"{row['family']:10s} n={row['width']} {row['strategy']:11s} | "
        f"v={row['num_vars']:3d} cl={row['num_clauses']:4d} | "
        f"status={row['status']:15s} "
        f"t={row['compile_s']:8.4f}s "
        f"nodes={str(row['nodes']):>6s} ({str(row['nodes_per_4n']):>5s}) "
        f"edges={str(row['edges']):>7s} ({str(row['edges_per_4n']):>6s}) "
        f"dec={str(row['decisions']):>5s}"
    )


if __name__ == "__main__":
    main()
