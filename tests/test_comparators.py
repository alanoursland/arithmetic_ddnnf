"""Exactness and parsimony tests for zero-aux Boolean range comparators."""

from __future__ import annotations

import pytest
from modenexus import CNF, compile_cnf, model_count

from arithmetic_ddnnf.encodings import (
    add_ge_constant,
    add_le_constant,
    add_range_constraint,
    encode_schoolbook_multiplication,
)


@pytest.mark.parametrize("width", [3, 4, 5])
def test_le_and_ge_exact_counts(width: int) -> None:
    limit = 1 << width
    for bound in range(limit):
        # X <= bound -> exactly bound + 1 models
        cnf_le = CNF(num_vars=width)
        var_bits = tuple(range(1, width + 1))
        add_le_constant(cnf_le, var_bits, bound)
        assert cnf_le.num_vars == width  # zero auxiliaries
        assert model_count(compile_cnf(cnf_le, smooth=True)) == bound + 1

        # X >= bound -> exactly limit - bound models
        cnf_ge = CNF(num_vars=width)
        add_ge_constant(cnf_ge, var_bits, bound)
        assert cnf_ge.num_vars == width  # zero auxiliaries
        assert model_count(compile_cnf(cnf_ge, smooth=True)) == limit - bound


def test_range_constraint_with_semiprime_symmetry_breaking() -> None:
    # n=4, Z = 35 = 5 * 7; with 2 <= X <= 5 (floor(sqrt(35)) = 5), unique model (5, 7)
    enc = encode_schoolbook_multiplication(4)
    ev = enc.evidence_for(z_value=35)
    inst = enc.with_unit_evidence(ev)
    add_range_constraint(inst.cnf, inst.x_vars, 2, 5)
    circuit = compile_cnf(
        inst.cnf, var_order=inst.msb_prefix_then_lsb_order(2), smooth=True
    )
    assert model_count(circuit) == 1
