"""Step 3: Range-constrained factoring (l <= X <= r and coupled hyperbola box) at n=10, 12.

Tests:
  1. Unconstrained full-Z factoring (interleaved_lsb)
  2. Symmetry breaking (2 <= X <= floor(sqrt(a))):
       - interleaved_lsb (exposes the LSB-branching trap)
       - msb_prefix_then_lsb(p) for p in [1, 2, 3, 4]
  3. Narrower geometric window X in [l, r] (containing the smaller prime factor p)
     vs. coupled saddleback hyperbola box:
       X in [l, r] AND Y in [ceil(a/r), floor(a/l)]
     comparing raw odd-X count in [l, r] against actual DPLL decisions.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Any, Dict, List

from modenexus import model_count

from arithmetic_ddnnf.compilers import compile_boolean_cnf
from arithmetic_ddnnf.encodings import (
    add_range_constraint,
    encode_schoolbook_multiplication,
)


def odd_count_in_range(lo: int, hi: int) -> int:
    if lo > hi:
        return 0
    first = lo if lo % 2 == 1 else lo + 1
    last = hi if hi % 2 == 1 else hi - 1
    return 0 if first > last else (last - first) // 2 + 1


def main() -> None:
    # Balanced odd semiprimes:
    #   n=10: 613 * 827   = 506,951   (sqrt ~ 712)
    #   n=12: 2311 * 3529 = 8,155,519 (sqrt ~ 2855)
    instances = [
        (10, 613, 827),
        (12, 2311, 3529),
    ]
    timeout_s = 25.0
    max_nodes = 250_000
    rows: List[Dict[str, Any]] = []

    for n, p_fac, q_fac in instances:
        a = p_fac * q_fac
        sqrt_a = math.isqrt(a)
        base_enc = encode_schoolbook_multiplication(n)
        ev_z = base_enc.evidence_for(z_value=a)

        # Define a ~1/4-width geometric window around p_fac below sqrt(a)
        half_win = max(16, (1 << (n - 3)))
        box_lo = max(3, p_fac - half_win)
        box_hi = min(sqrt_a, p_fac + half_win)
        y_lo = (a + box_hi - 1) // box_hi  # ceil(a / box_hi)
        y_hi = min((1 << n) - 1, a // box_lo)  # floor(a / box_lo)

        print(
            f"\n=== n={n} semiprime {p_fac} * {q_fac} = {a} (sqrt={sqrt_a}) | "
            f"X-box=[{box_lo}, {box_hi}] ({odd_count_in_range(box_lo, box_hi)} odds), "
            f"Y-box=[{y_lo}, {y_hi}] ==="
        )

        configs = [
            ("unconstrained", None, None, "interleaved_lsb", base_enc.interleaved_var_order()),
            ("sym_break_X", (2, sqrt_a), None, "interleaved_lsb", base_enc.interleaved_var_order()),
            ("sym_break_X", (2, sqrt_a), None, "msb_pref_1", base_enc.msb_prefix_then_lsb_order(1)),
            ("sym_break_X", (2, sqrt_a), None, "msb_pref_2", base_enc.msb_prefix_then_lsb_order(2)),
            ("sym_break_X", (2, sqrt_a), None, "msb_pref_3", base_enc.msb_prefix_then_lsb_order(3)),
            ("sym_break_X", (2, sqrt_a), None, "msb_pref_4", base_enc.msb_prefix_then_lsb_order(4)),
            ("x_window", (box_lo, box_hi), None, "interleaved_lsb", base_enc.interleaved_var_order()),
            ("x_window", (box_lo, box_hi), None, "msb_pref_3", base_enc.msb_prefix_then_lsb_order(3)),
            ("x_window", (box_lo, box_hi), None, "msb_pref_4", base_enc.msb_prefix_then_lsb_order(4)),
            ("hyperbola_box", (box_lo, box_hi), (y_lo, y_hi), "msb_pref_3", base_enc.msb_prefix_then_lsb_order(3)),
            ("hyperbola_box", (box_lo, box_hi), (y_lo, y_hi), "msb_pref_4", base_enc.msb_prefix_then_lsb_order(4)),
            ("hyperbola_box", (box_lo, box_hi), (y_lo, y_hi), "msb_pref_3_xy", base_enc.msb_prefix_then_lsb_order(3, include_y_prefix=True)),
        ]

        for regime, x_rng, y_rng, ord_name, var_order in configs:
            enc = base_enc.with_unit_evidence(ev_z)
            if x_rng is not None:
                add_range_constraint(enc.cnf, enc.x_vars, x_rng[0], x_rng[1])
            if y_rng is not None:
                add_range_constraint(enc.cnf, enc.y_vars, y_rng[0], y_rng[1])

            res = compile_boolean_cnf(
                enc.cnf,
                var_order=var_order,
                smooth=True,
                timeout_seconds=timeout_s,
                max_nodes=max_nodes,
            )
            mc = (
                model_count(res.circuit)
                if res.status == "ok" and res.circuit is not None
                else None
            )
            expected_mc = 2 if x_rng is None else 1
            if mc is not None:
                assert mc == expected_mc, f"expected {expected_mc} models, got {mc}"

            odd_x = (
                odd_count_in_range(x_rng[0], x_rng[1])
                if x_rng is not None
                else (1 << (n - 1))
            )
            row = {
                "width": n,
                "p": p_fac,
                "q": q_fac,
                "target": a,
                "regime": regime,
                "x_range": list(x_rng) if x_rng else None,
                "y_range": list(y_rng) if y_rng else None,
                "odd_x_in_range": odd_x,
                "order": ord_name,
                "status": res.status,
                "compile_s": round(res.elapsed_seconds, 5),
                "nodes": res.node_count,
                "edges": res.edge_count,
                "decisions": res.stats.decisions if res.stats else None,
                "dec_per_odd_x": (
                    round(res.stats.decisions / odd_x, 3)
                    if res.stats and odd_x > 0
                    else None
                ),
                "model_count": mc,
            }
            rows.append(row)
            print(
                f"n={n:2d} {regime:13s} {ord_name:15s} | "
                f"oddX={odd_x:4d} | "
                f"status={res.status:15s} "
                f"t={row['compile_s']:8.4f}s "
                f"dec={str(row['decisions']):>5s} "
                f"(dec/oddX={str(row['dec_per_odd_x']):>5s}) "
                f"models={mc}"
            )

    out_path = Path("results") / "range_factoring.json"
    out_path.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {len(rows)} records to {out_path}")


if __name__ == "__main__":
    main()
