"""Brute-force correctness and parsimony tests for native FD arithmetic encodings."""

from __future__ import annotations

import pytest
from modenexus import fd as mn_fd

from arithmetic_ddnnf.compilers import compile_fd_cnf
from arithmetic_ddnnf.counting import exact_fd_conditioned_count
from arithmetic_ddnnf.encodings import (
    boolean_encoding_to_fd,
    encode_fd_radix_multiplication,
    encode_schoolbook_multiplication,
)


@pytest.mark.parametrize("width", [2, 3, 4])
def test_boolean_to_fd_multiplication_exact(width: int) -> None:
    bool_enc = encode_schoolbook_multiplication(width)
    fd_enc = boolean_encoding_to_fd(bool_enc)
    res = compile_fd_cnf(
        fd_enc.cnf, var_order=fd_enc.interleaved_var_order(), smooth=True
    )
    assert res.status == "ok" and res.circuit is not None
    circuit = res.circuit
    assert circuit.is_decomposable()
    assert circuit.is_smooth()
    assert circuit.is_deterministic()

    expected_total = 1 << (2 * width)
    assert mn_fd.model_count(circuit) == expected_total
    assert exact_fd_conditioned_count(circuit) == expected_total

    costs = [0.0] * circuit.spec.total
    decoded = [
        fd_enc.decode_assignment(model)
        for _, model in mn_fd.enumerate_models(circuit, costs)
    ]
    assert len(decoded) == expected_total
    expected_set = {
        (x, y, x * y)
        for x in range(1 << width)
        for y in range(1 << width)
    }
    assert set(decoded) == expected_set


@pytest.mark.parametrize(
    "width,bits_per_limb",
    [
        (2, 1),
        (2, 2),
        (3, 3),
        (4, 2),
    ],
)
def test_fd_radix_multiplication_parsimonious_and_exact(
    width: int, bits_per_limb: int
) -> None:
    enc = encode_fd_radix_multiplication(width, bits_per_limb)
    res = compile_fd_cnf(
        enc.cnf, var_order=enc.interleaved_var_order(), smooth=True
    )
    assert res.status == "ok" and res.circuit is not None
    circuit = res.circuit
    assert circuit.is_decomposable()
    assert circuit.is_smooth()
    assert circuit.is_deterministic()

    expected_total = 1 << (2 * width)
    assert mn_fd.model_count(circuit) == expected_total
    assert exact_fd_conditioned_count(circuit) == expected_total

    costs = [0.0] * circuit.spec.total
    decoded = [
        enc.decode_assignment(model)
        for _, model in mn_fd.enumerate_models(circuit, costs)
    ]
    assert len(decoded) == expected_total
    expected_set = {
        (x, y, x * y)
        for x in range(1 << width)
        for y in range(1 << width)
    }
    assert set(decoded) == expected_set


def test_fd_conditioned_count_semiprime() -> None:
    # n = 4, radix 4 (2 limbs each): Z = 15 = 3*4 + 3 -> z_0 = 3, z_1 = 3, z_2 = 0, z_3 = 0
    enc = encode_fd_radix_multiplication(4, 2)
    res = compile_fd_cnf(
        enc.cnf, var_order=enc.interleaved_var_order(), smooth=True
    )
    assert res.status == "ok" and res.circuit is not None
    ev = {
        enc.z_vars[0]: 3,
        enc.z_vars[1]: 3,
        enc.z_vars[2]: 0,
        enc.z_vars[3]: 0,
    }
    # 4-bit ordered factor pairs of 15: (1,15), (3,5), (5,3), (15,1) -> 4
    assert exact_fd_conditioned_count(res.circuit, ev) == 4
