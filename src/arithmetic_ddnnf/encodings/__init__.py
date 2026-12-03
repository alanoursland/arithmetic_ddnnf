"""Interchangeable Boolean and finite-domain arithmetic encoders."""

from .boolean import (
    BooleanArithmeticEncoding,
    encode_ripple_carry_addition,
    encode_schoolbook_multiplication,
)
from .comparators import (
    add_ge_constant,
    add_le_constant,
    add_range_constraint,
)
from .fd_encodings import (
    FDArithmeticEncoding,
    boolean_encoding_to_fd,
    encode_fd_radix_multiplication,
)

__all__ = [
    "BooleanArithmeticEncoding",
    "FDArithmeticEncoding",
    "add_ge_constant",
    "add_le_constant",
    "add_range_constraint",
    "boolean_encoding_to_fd",
    "encode_fd_radix_multiplication",
    "encode_ripple_carry_addition",
    "encode_schoolbook_multiplication",
]
