"""Hybrid theory-augmented d-DNNF compilation via certified dyadic floor_sum clauses,
plus same-language Python trial-division full-window sweep baselines.

Evaluates:
  1. Coupling certified k=1 odd-lattice ``floor_sum`` exclusion directly to the
     top-down DPLL d-DNNF compiler on n=10 and n=12 ``hyperbola_box`` semiprimes
     and an n=12 multi-divisor composite (a = 3*5*7*11*13*17*23 = 5,870,865,
     6 bounded divisors in [1434, 2422]), by emitting Lean-certified dyadic MSB
     prefix blocking clauses wherever B(t0, t1) == 0.
  2. Same-language pure-Python ``a % d`` full-window sweep baselines (no early
     stopping, matching exact bounded divisor counting / full window certification)
     alongside ``find_divisors_in_range`` at n=10, n=12, and 36--56 product bits.
"""

from __future__ import annotations

import dataclasses as _dc

# Python 3.9 compatibility shim if running outside a 3.10+ interpreter
_orig_dataclass = _dc.dataclass
if "slots" not in _orig_dataclass.__kwdefaults__ if getattr(_orig_dataclass, "__kwdefaults__", None) else True:
    import sys
    if sys.version_info < (3, 10):
        def _compat_dataclass(*args, **kwargs):
            kwargs.pop("slots", None)
            return _orig_dataclass(*args, **kwargs)
        _dc.dataclass = _compat_dataclass  # type: ignore[assignment]

import json
import math
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

from modenexus import CNF, model_count

from arithmetic_ddnnf.compilers import compile_boolean_cnf
from arithmetic_ddnnf.encodings import (
    add_range_constraint,
    encode_schoolbook_multiplication,
)
from arithmetic_ddnnf.geometry import (
    find_divisors_in_range,
    generate_dyadic_floorsum_clauses,
)


def odd_count_in_range(lo: int, hi: int) -> int:
    if lo > hi:
        return 0
    first = lo if lo % 2 == 1 else lo + 1
    last = hi if hi % 2 == 1 else hi - 1
    return 0 if first > last else (last - first) // 2 + 1


def canonical_circuit_dag(circuit: Any) -> Any:
    """Return a canonical structural representation of a ModeNexus Circuit DAG."""
    memo: Dict[int, Any] = {}

    def _visit(nid: int) -> Any:
        if nid in memo:
            return memo[nid]
        kind = circuit.kinds[nid]
        ch = circuit.children[nid]
        if ch:
            res: Any = (kind, circuit.lits[nid], tuple(sorted(_visit(c) for c in ch)))
        else:
            res = (kind, circuit.lits[nid])
        memo[nid] = res
        return res

    return _visit(circuit.root)


def python_trial_division_full_sweep(a: int, lo: int, hi: int) -> List[int]:
    """Plain Python full-window modulo sweep (no early stopping, matching #SAT)."""
    found: List[int] = []
    if lo <= 1 <= hi:
        found.append(1)
    start = max(lo, 3)
    if (start & 1) == 0:
        start += 1
    found.extend(d for d in range(start, hi + 1, 2) if a % d == 0)
    return found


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


def main() -> None:
    hybrid_rows: List[Dict[str, Any]] = []

    # 1. Hybrid theory-augmented d-DNNF compilation benchmarks
    #    - n=10 semiprime (613 * 827 = 506,951), X in [485, 712]
    #    - n=12 semiprime (2311 * 3529 = 8,155,519), X in [1799, 2823]
    #    - n=12 multi-divisor composite (3*5*7*11*13*17*23 = 5,870,865), X in [1434, 2422]
    #    - n=14 semiprime (10651 * 13931 = 148,379,081), X in [8603, 12181]
    #    - n=16 semiprime (42611 * 55711 = 2,373,901,421), X in [34419, 48722]
    cases = [
        ("semiprime_n10", 10, 613 * 827, 485, 712),
        ("semiprime_n12", 12, 2311 * 3529, 1799, 2823),
        ("composite6_n12", 12, 3 * 5 * 7 * 11 * 13 * 17 * 23, 1434, 2422),
        ("semiprime_n14", 14, 10651 * 13931, 8603, 12181),
        ("semiprime_n16", 16, 42611 * 55711, 34419, 48722),
    ]

    print("=== Part 1: Plain CNF vs. floor_sum-Augmented Hybrid d-DNNF Compilation ===")
    for label, n, a, box_lo, box_hi in cases:
        y_lo = (a + box_hi - 1) // box_hi
        y_hi = min((1 << n) - 1, a // box_lo)
        odd_x = odd_count_in_range(box_lo, box_hi)
        true_divs = python_trial_division_full_sweep(a, box_lo, box_hi)
        expected_mc = len(true_divs)

        base_enc = encode_schoolbook_multiplication(n)
        ev_z = base_enc.evidence_for(z_value=a)

        # Max prefix bits = n - 3 -> leaf dyadic buckets have at most 2^2 = 4 odd candidates
        p_max = n - 3
        plain_msbp_canon: Any = None

        for mode, ord_p in [("plain_msb3", 3), ("plain_msbp", p_max), ("hybrid_floorsum", p_max)]:
            enc = base_enc.with_unit_evidence(ev_z)
            add_range_constraint(enc.cnf, enc.x_vars, box_lo, box_hi)
            add_range_constraint(enc.cnf, enc.y_vars, y_lo, y_hi)

            t_pre0 = time.perf_counter()
            if mode == "hybrid_floorsum":
                dyadic_clauses, fs_stats = generate_dyadic_floorsum_clauses(
                    a, n, enc.x_vars, box_lo, box_hi, max_prefix_bits=p_max, curvature_skip_threshold=8
                )
                for cl in dyadic_clauses:
                    enc.cnf.add_clause(cl)
            else:
                dyadic_clauses = []
                fs_stats = {
                    "dyadic_tested": 0,
                    "dyadic_pruned": 0,
                    "dyadic_skipped": 0,
                    "odd_candidates_pruned": 0,
                }
            pre_ms = (time.perf_counter() - t_pre0) * 1000.0

            var_order = base_enc.msb_prefix_then_lsb_order(ord_p)
            res = compile_boolean_cnf(
                enc.cnf,
                var_order=var_order,
                smooth=True,
                timeout_seconds=20.0,
                max_nodes=250_000,
            )
            mc = model_count(res.circuit) if res.status == "ok" and res.circuit is not None else None
            if res.status == "ok":
                assert mc == expected_mc, f"{label} {mode}: expected {expected_mc} models, got {mc}"

            dag_iso: Any = None
            if mode == "plain_msbp" and res.status == "ok" and res.circuit is not None:
                plain_msbp_canon = canonical_circuit_dag(res.circuit)
            elif mode == "hybrid_floorsum" and res.status == "ok" and res.circuit is not None and plain_msbp_canon is not None:
                dag_iso = canonical_circuit_dag(res.circuit) == plain_msbp_canon
                assert dag_iso, f"{label}: hybrid circuit DAG differed from plain_msbp"

            decisions = res.stats.decisions if res.stats else None
            row = {
                "case": label,
                "width": n,
                "target": a,
                "x_range": [box_lo, box_hi],
                "y_range": [y_lo, y_hi],
                "odd_x_in_range": odd_x,
                "expected_models": expected_mc,
                "mode": mode,
                "order": f"msb_pref_{ord_p}",
                "dyadic_clauses_added": len(dyadic_clauses),
                **fs_stats,
                "prepass_ms": round(pre_ms, 3),
                "compile_s": round(res.elapsed_seconds, 4),
                "nodes": res.node_count,
                "edges": res.edge_count,
                "decisions": decisions,
                "dec_per_odd_x": round(decisions / odd_x, 3) if decisions is not None else None,
                "model_count": mc,
                "dag_isomorphic_to_plain_msbp": dag_iso,
            }
            hybrid_rows.append(row)
            print(
                f"{label:15s} {mode:16s} (msb_pref_{ord_p}) | oddX={odd_x:4d} models={mc} | "
                f"fs_tested={fs_stats['dyadic_tested']:3d} pruned_cl={len(dyadic_clauses):3d} "
                f"(pruned_odds={fs_stats['odd_candidates_pruned']:3d}) | "
                f"dec={decisions:4d} ({row['dec_per_odd_x']:.3f}) "
                f"nodes={res.node_count:4d} t={res.elapsed_seconds:.3f}s (pre={pre_ms:.2f}ms)"
            )

    # 2. Same-language pure-Python trial-division sweep vs. floor_sum full-window exclusion
    print("\n=== Part 2: Pure-Python Full-Window Trial Division (a % d) vs. floor_sum ===")
    sweep_rows: List[Dict[str, Any]] = []

    # Include n=10 window, n=12 window, and 36..56-bit full [3, isqrt(a)] semiprimes
    sweep_cases: List[Tuple[str, int, int, int, int, int, int]] = [
        ("n10_window", 10, 613 * 827, 485, 712, 4, 0),
        ("n12_window", 12, 2311 * 3529, 1799, 2823, 4, 0),
    ]
    for n in [18, 20, 22, 24, 26, 28]:
        p = _next_prime(int(0.65 * (1 << n)))
        q = _next_prime(int(0.85 * (1 << n)))
        a = p * q
        sweep_cases.append((f"semiprime_{a.bit_length()}b", n, a, 3, math.isqrt(a), 24, 8))

    for label, n, a, lo, hi, leaf_th, curv_th in sweep_cases:
        odd_x = odd_count_in_range(lo, hi)

        # Best of 3 timings for small instances, single timing for >= 48b
        reps = 5 if odd_x < 500_000 else 1

        td_best_ms = float("inf")
        td_divs: List[int] = []
        for _ in range(reps):
            t0 = time.perf_counter()
            td_divs = python_trial_division_full_sweep(a, lo, hi)
            dt = (time.perf_counter() - t0) * 1000.0
            if dt < td_best_ms:
                td_best_ms = dt

        fs_best_ms = float("inf")
        fs_stats_obj = None
        fs_divs: List[int] = []
        for _ in range(reps):
            t0 = time.perf_counter()
            fs_divs, fs_stats_obj = find_divisors_in_range(
                a, lo, hi, leaf_threshold=leaf_th, curvature_skip_threshold=curv_th
            )
            dt = (time.perf_counter() - t0) * 1000.0
            if dt < fs_best_ms:
                fs_best_ms = dt

        assert td_divs == fs_divs, f"mismatch on {label}: {td_divs} vs {fs_divs}"
        assert fs_stats_obj is not None
        srow = {
            "label": label,
            "factor_bits": n,
            "product_bits": a.bit_length(),
            "a": a,
            "range": [lo, hi],
            "odd_candidates": odd_x,
            "leaf_threshold": leaf_th,
            "curvature_skip": curv_th,
            "trial_div_checks": odd_x,
            "trial_div_ms": round(td_best_ms, 3),
            "floorsum_intervals_tested": fs_stats_obj.intervals_tested,
            "floorsum_intervals_pruned": fs_stats_obj.intervals_pruned,
            "floorsum_intervals_skipped": fs_stats_obj.intervals_skipped,
            "floorsum_direct_checks": fs_stats_obj.direct_checks,
            "floorsum_ms": round(fs_best_ms, 3),
            "check_reduction_x": round(odd_x / max(1, fs_stats_obj.direct_checks), 2),
        }
        sweep_rows.append(srow)
        print(
            f"{label:15s} ({a.bit_length():2d}b) | oddX={odd_x:9d} | "
            f"trial_div={td_best_ms:8.3f}ms ({odd_x} mod) | "
            f"floor_sum={fs_best_ms:8.3f}ms (box={fs_stats_obj.intervals_tested}, "
            f"direct={fs_stats_obj.direct_checks}, {srow['check_reduction_x']:.2f}x fewer mod)"
        )

    out = {
        "hybrid_ddnnf": hybrid_rows,
        "trial_div_vs_floorsum": sweep_rows,
    }
    out_path = Path("results") / "hybrid_floorsum_ddnnf.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved results to {out_path}")


if __name__ == "__main__":
    main()
