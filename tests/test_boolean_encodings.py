"""Brute-force correctness and parsimony tests for Boolean arithmetic encodings."""

from __future__ import annotations

import pytest
from modenexus import enumerate_models, model_count, uniform_weights

from arithmetic_ddnnf.compilers import compile_boolean_cnf
from arithmetic_ddnnf.counting import (
    brute_force_arithmetic_count,
    exact_conditioned_count,
)
from arithmetic_ddnnf.encodings import (
    encode_ripple_carry_addition,
    encode_schoolbook_multiplication,
)


@pytest.mark.parametrize("width", [1, 2, 3, 4])
def test_ripple_carry_addition_parsimonious_and_exact(width: int) -> None:
    enc = encode_ripple_carry_addition(width)
    res = compile_boolean_cnf(
        enc.cnf, var_order=enc.interleaved_var_order(), smooth=True
    )
    assert res.status == "ok" and res.circuit is not None
    circuit = res.circuit

    assert circuit.is_decomposable()
    assert circuit.is_smooth()
    assert circuit.is_deterministic()

    expected_total = 1 << (2 * width)
    assert model_count(circuit) == expected_total
    assert exact_conditioned_count(circuit) == expected_total

    # Enumerate all models and verify bijection with (X, Y, X + Y)
    costs = uniform_weights(enc.cnf.num_vars, 0.0)
    decoded = [
        enc.decode_assignment(model)
        for _, model in enumerate_models(circuit, costs)
    ]
    assert len(decoded) == expected_total
    expected_set = {
        (x, y, x + y)
        for x in range(1 << width)
        for y in range(1 << width)
    }
    assert set(decoded) == expected_set


@pytest.mark.parametrize("width", [1, 2, 3, 4])
def test_schoolbook_multiplication_parsimonious_and_exact(width: int) -> None:
    enc = encode_schoolbook_multiplication(width)
    res = compile_boolean_cnf(enc.cnf, heuristic="minfill", smooth=True)
    assert res.status == "ok" and res.circuit is not None
    circuit = res.circuit

    assert circuit.is_decomposable()
    assert circuit.is_smooth()
    assert circuit.is_deterministic()

    expected_total = 1 << (2 * width)
    assert model_count(circuit) == expected_total
    assert exact_conditioned_count(circuit) == expected_total

    # Enumerate all models and verify bijection with (X, Y, X * Y)
    costs = uniform_weights(enc.cnf.num_vars, 0.0)
    decoded = [
        enc.decode_assignment(model)
        for _, model in enumerate_models(circuit, costs)
    ]
    assert len(decoded) == expected_total
    expected_set = {
        (x, y, x * y)
        for x in range(1 << width)
        for y in range(1 << width)
    }
    assert set(decoded) == expected_set


def test_conditioned_queries_match_brute_force_and_structural_conditioning() -> None:
    width = 4
    enc = encode_schoolbook_multiplication(width)
    res = compile_boolean_cnf(enc.cnf, heuristic="minfill", smooth=True)
    assert res.status == "ok" and res.circuit is not None
    circuit = res.circuit

    queries = [
        # Fixed semiprime Z = 15 (3*5, 5*3, 1*15, 15*1 -> 4 ordered pairs)
        {"z_value": 15},
        # Fixed prime Z = 13 (1*13, 13*1 -> 2 ordered pairs)
        {"z_value": 13},
        # Fixed prime Z = 17 (no 4-bit factor pair since 17 >= 16 -> 0 pairs)
        {"z_value": 17},
        # Fixed Z = 12 (1*12, 2*6, 3*4, 4*3, 6*2, 12*1 -> 6 ordered pairs)
        {"z_value": 12},
        # Fixed Z = 0 (X=0 or Y=0 -> 31 pairs)
        {"z_value": 0},
        # Prefix divisor counting: Z = 15 and X has MSB = 0 (X in 0..7 -> 1, 3, 5)
        {"z_value": 15, "x_bits": {3: False}},
        # Partial Z bits: odd product (z_0 = 1)
        {"z_bits": {0: True}},
        # Partial Z bits: z_0 = 0 and z_1 = 1 (Z == 2 mod 4)
        {"z_bits": {0: False, 1: True}},
        # Forward multiplication: X = 11, Y = 13
        {"x_value": 11, "y_value": 13},
        # Division: X = 3, Z = 21 -> unique Y = 7
        {"x_value": 3, "z_value": 21},
        # Inexact division: X = 3, Z = 20 -> 0 solutions
        {"x_value": 3, "z_value": 20},
    ]

    for q in queries:
        ev = enc.evidence_for(**q)
        oracle = brute_force_arithmetic_count("mul", width, **q)
        fast_count = exact_conditioned_count(circuit, ev)
        struct_count = model_count(circuit.condition(ev).smooth())
        assert fast_count == oracle, f"fast mismatch on {q}"
        assert struct_count == oracle, f"structural mismatch on {q}"


def test_instance_specific_and_partial_unit_compilation() -> None:
    width = 4
    enc = encode_schoolbook_multiplication(width)

    # Instance-specific: Z = 35 (5*7 and 7*5)
    ev_fixed = enc.evidence_for(z_value=35)
    inst_enc = enc.with_unit_evidence(ev_fixed)
    res_fixed = compile_boolean_cnf(inst_enc.cnf, heuristic="minfill", smooth=True)
    assert res_fixed.status == "ok" and res_fixed.circuit is not None
    assert model_count(res_fixed.circuit) == 2

    # Partial Z bits: lowest 2 bits fixed to 3 (Z == 3 mod 4)
    ev_partial = enc.evidence_for(z_bits={0: True, 1: True})
    part_enc = enc.with_unit_evidence(ev_partial)
    res_partial = compile_boolean_cnf(part_enc.cnf, heuristic="minfill", smooth=True)
    assert res_partial.status == "ok" and res_partial.circuit is not None
    expected = brute_force_arithmetic_count("mul", width, z_bits={0: True, 1: True})
    assert model_count(res_partial.circuit) == expected


def test_compile_budget_exceeded_is_captured() -> None:
    enc = encode_schoolbook_multiplication(4)
    res = compile_boolean_cnf(enc.cnf, max_nodes=1)
    assert res.status == "budget_exceeded"
    assert res.circuit is None
    assert res.stats is not None
    assert res.error_message is not None
