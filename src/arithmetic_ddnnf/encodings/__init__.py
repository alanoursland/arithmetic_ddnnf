"""Interchangeable Boolean and finite-domain arithmetic encoders."""

from .boolean import (
    BooleanArithmeticEncoding,
    encode_ripple_carry_addition,
    encode_schoolbook_multiplication,
)

__all__ = [
    "BooleanArithmeticEncoding",
    "encode_ripple_carry_addition",
    "encode_schoolbook_multiplication",
]
