"""Exact arbitrary-precision model counting and brute-force reference oracles."""

from __future__ import annotations

from typing import Dict, List, Mapping, Optional

from modenexus.circuit import AND, FALSE, LIT, OR, TRUE, Circuit
from modenexus.eval import _require_smooth_ddnnf
from modenexus.fd import FDCircuit, _require_smooth_ddnnf as _require_smooth_fd


def exact_conditioned_count(
    circuit: Circuit,
    evidence: Optional[Mapping[int, bool]] = None,
) -> int:
    """Compute an exact arbitrary-precision conditioned model count in O(|C|).

    Unlike ``modenexus.wmc`` (which accumulates in IEEE-754 ``float`` and loses
    integer exactness above 2^53) and ``circuit.condition(ev).smooth()`` (which
    rebuilds the circuit on every query), this performs a single bottom-up
    arbitrary-precision ``int`` sweep over an already-compiled smooth d-DNNF.
    """
    _require_smooth_ddnnf(circuit)
    ev: Dict[int, bool] = {}
    if evidence:
        for var, val in evidence.items():
            if not isinstance(var, int) or not (1 <= var <= circuit.num_vars):
                raise ValueError(
                    f"evidence variable {var!r} outside 1..{circuit.num_vars}"
                )
            if not isinstance(val, bool):
                raise ValueError(
                    f"evidence value for variable {var} must be bool"
                )
            ev[var] = val

    vals: List[int] = [0] * len(circuit)
    for i, kind in enumerate(circuit.kinds):
        if kind == FALSE:
            vals[i] = 0
        elif kind == TRUE:
            vals[i] = 1
        elif kind == LIT:
            lit = circuit.lits[i]
            var = abs(lit)
            if var in ev:
                vals[i] = 1 if (ev[var] == (lit > 0)) else 0
            else:
                vals[i] = 1
        elif kind == AND:
            acc = 1
            for c in circuit.children[i]:
                acc *= vals[c]
            vals[i] = acc
        else:  # OR
            acc = 0
            for c in circuit.children[i]:
                acc += vals[c]
            vals[i] = acc
    return vals[circuit.root]


def exact_fd_conditioned_count(
    circuit: FDCircuit,
    evidence: Optional[Mapping[int, int]] = None,
) -> int:
    """Exact arbitrary-precision conditioned model count on a smooth ``FDCircuit``."""
    _require_smooth_fd(circuit)
    ev: Dict[int, int] = {}
    if evidence:
        for var, val in evidence.items():
            if not (0 <= var < circuit.spec.num_vars):
                raise ValueError(
                    f"FD variable {var!r} outside 0..{circuit.spec.num_vars - 1}"
                )
            if not (0 <= val < circuit.spec.sizes[var]):
                raise ValueError(
                    f"FD value {val!r} outside domain 0..{circuit.spec.sizes[var] - 1}"
                )
            ev[var] = val

    vals: List[int] = [0] * len(circuit)
    for i, kind in enumerate(circuit.kinds):
        if kind == FALSE:
            vals[i] = 0
        elif kind == TRUE:
            vals[i] = 1
        elif kind == LIT:
            var, val = circuit.spec.decode(circuit.lits[i])
            if var in ev:
                vals[i] = 1 if ev[var] == val else 0
            else:
                vals[i] = 1
        elif kind == AND:
            acc = 1
            for c in circuit.children[i]:
                acc *= vals[c]
            vals[i] = acc
        else:  # OR
            acc = 0
            for c in circuit.children[i]:
                acc += vals[c]
            vals[i] = acc
    return vals[circuit.root]


def brute_force_arithmetic_count(
    operation: str,
    width: int,
    *,
    x_value: Optional[int] = None,
    y_value: Optional[int] = None,
    z_value: Optional[int] = None,
    x_bits: Optional[Mapping[int, bool]] = None,
    y_bits: Optional[Mapping[int, bool]] = None,
    z_bits: Optional[Mapping[int, bool]] = None,
) -> int:
    """Direct arithmetic reference oracle counting valid ``(X, Y)`` pairs."""
    if operation not in ("add", "mul"):
        raise ValueError(f"unsupported operation {operation!r}")
    limit = 1 << width

    def _matches_bits(val: int, bits: Optional[Mapping[int, bool]]) -> bool:
        if not bits:
            return True
        return all(bool((val >> idx) & 1) == bool(b) for idx, b in bits.items())

    xs = [x_value] if x_value is not None else range(limit)
    ys = [y_value] if y_value is not None else range(limit)

    count = 0
    for x in xs:
        if not (0 <= x < limit) or not _matches_bits(x, x_bits):
            continue
        for y in ys:
            if not (0 <= y < limit) or not _matches_bits(y, y_bits):
                continue
            z = x + y if operation == "add" else x * y
            if z_value is not None and z != z_value:
                continue
            if not _matches_bits(z, z_bits):
                continue
            count += 1
    return count
