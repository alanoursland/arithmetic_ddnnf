"""Zero-auxiliary, MSB-arc-consistent Boolean CNF range comparators.

Encodes unsigned integer inequalities ``X <= c`` and ``X >= c`` over LSB-first
bit variables ``var_bits[0..n-1]`` using at most ``n`` clauses and **zero**
auxiliary variables (automatically parsimonious and domain-consistent under
plain BCP from MSB to LSB).
"""

from __future__ import annotations

from typing import Sequence

from modenexus import CNF


def add_le_constant(cnf: CNF, var_bits: Sequence[int], bound: int) -> None:
    """Add clauses enforcing unsigned ``X <= bound`` (zero auxiliary variables)."""
    n = len(var_bits)
    if bound < 0:
        cnf.add_clause(())
        return
    if bound >= (1 << n) - 1:
        return
    for i in range(n):
        if ((bound >> i) & 1) == 0:
            higher_ones = [
                -var_bits[j]
                for j in range(i + 1, n)
                if ((bound >> j) & 1) == 1
            ]
            cnf.add_clause((*higher_ones, -var_bits[i]))


def add_ge_constant(cnf: CNF, var_bits: Sequence[int], bound: int) -> None:
    """Add clauses enforcing unsigned ``X >= bound`` (zero auxiliary variables)."""
    n = len(var_bits)
    if bound <= 0:
        return
    if bound >= (1 << n):
        cnf.add_clause(())
        return
    for i in range(n):
        if ((bound >> i) & 1) == 1:
            higher_zeros = [
                var_bits[j]
                for j in range(i + 1, n)
                if ((bound >> j) & 1) == 0
            ]
            cnf.add_clause((*higher_zeros, var_bits[i]))


def add_range_constraint(
    cnf: CNF, var_bits: Sequence[int], lo: int, hi: int
) -> None:
    """Add clauses enforcing unsigned ``lo <= X <= hi`` (zero auxiliary variables)."""
    if lo > hi:
        cnf.add_clause(())
        return
    add_ge_constant(cnf, var_bits, lo)
    add_le_constant(cnf, var_bits, hi)
