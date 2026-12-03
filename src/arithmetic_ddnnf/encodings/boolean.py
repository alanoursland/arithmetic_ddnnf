"""Parsimonious Boolean CNF encoders for unsigned integer arithmetic.

All encoders represent unsigned integers in LSB-first bit order:
``x_vars[0]`` is the least significant bit (weight 2^0) and
``x_vars[n - 1]`` is the most significant bit (weight 2^(n - 1)).

Every auxiliary variable (partial products, carries, intermediate sums) is
functionally determined by the input operand bits ``(X, Y)``, so every
encoding in this module is strictly parsimonious: each valid arithmetic
tuple ``(X, Y, Z)`` extends to exactly one satisfying assignment over all
CNF variables.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

from modenexus import CNF


@dataclass(frozen=True)
class BooleanArithmeticEncoding:
    """A Boolean CNF encoding of an unsigned binary arithmetic relation."""

    name: str
    operation: str
    width: int
    cnf: CNF
    x_vars: Tuple[int, ...]
    y_vars: Tuple[int, ...]
    z_vars: Tuple[int, ...]
    aux_vars: Tuple[int, ...]
    parsimonious: bool = True

    @property
    def primary_vars(self) -> Tuple[int, ...]:
        return self.x_vars + self.y_vars + self.z_vars

    @property
    def num_primary_vars(self) -> int:
        return len(self.x_vars) + len(self.y_vars) + len(self.z_vars)

    @property
    def num_aux_vars(self) -> int:
        return len(self.aux_vars)

    @property
    def num_clauses(self) -> int:
        return len(self.cnf.clauses)

    @property
    def num_literal_occurrences(self) -> int:
        return sum(len(c) for c in self.cnf.clauses)

    def decode_assignment(
        self, assignment: Mapping[int, bool]
    ) -> Tuple[int, int, int]:
        """Decode ``(X, Y, Z)`` unsigned integers from a variable assignment."""
        x = sum((1 << i) for i, v in enumerate(self.x_vars) if assignment[v])
        y = sum((1 << i) for i, v in enumerate(self.y_vars) if assignment[v])
        z = sum((1 << i) for i, v in enumerate(self.z_vars) if assignment[v])
        return x, y, z

    def evidence_for(
        self,
        *,
        x_value: Optional[int] = None,
        y_value: Optional[int] = None,
        z_value: Optional[int] = None,
        x_bits: Optional[Mapping[int, bool]] = None,
        y_bits: Optional[Mapping[int, bool]] = None,
        z_bits: Optional[Mapping[int, bool]] = None,
    ) -> Dict[int, bool]:
        """Build a ``{var: bool}`` evidence dictionary for full or partial bits."""
        ev: Dict[int, bool] = {}

        def _set_int(vars_: Tuple[int, ...], val: int, label: str) -> None:
            limit = 1 << len(vars_)
            if not (0 <= val < limit):
                raise ValueError(
                    f"{label}={val} out of range for {len(vars_)}-bit unsigned int"
                )
            for i, var in enumerate(vars_):
                ev[var] = bool((val >> i) & 1)

        def _set_bits(
            vars_: Tuple[int, ...], bits: Mapping[int, bool], label: str
        ) -> None:
            for bit_idx, bit_val in bits.items():
                if not (0 <= bit_idx < len(vars_)):
                    raise ValueError(
                        f"{label} bit index {bit_idx} out of range 0..{len(vars_) - 1}"
                    )
                var = vars_[bit_idx]
                bit_bool = bool(bit_val)
                if var in ev and ev[var] != bit_bool:
                    raise ValueError(
                        f"conflicting assignment for {label}[{bit_idx}]"
                    )
                ev[var] = bit_bool

        if x_value is not None:
            _set_int(self.x_vars, x_value, "X")
        if y_value is not None:
            _set_int(self.y_vars, y_value, "Y")
        if z_value is not None:
            _set_int(self.z_vars, z_value, "Z")
        if x_bits is not None:
            _set_bits(self.x_vars, x_bits, "X")
        if y_bits is not None:
            _set_bits(self.y_vars, y_bits, "Y")
        if z_bits is not None:
            _set_bits(self.z_vars, z_bits, "Z")
        return ev

    def with_unit_evidence(
        self, evidence: Mapping[int, bool]
    ) -> "BooleanArithmeticEncoding":
        """Return a copy of this encoding with unit clauses enforcing ``evidence``."""
        new_cnf = CNF(num_vars=self.cnf.num_vars, clauses=self.cnf.clauses)
        for var, val in sorted(evidence.items()):
            new_cnf.add_clause((var if val else -var,))
        return BooleanArithmeticEncoding(
            name=self.name,
            operation=self.operation,
            width=self.width,
            cnf=new_cnf,
            x_vars=self.x_vars,
            y_vars=self.y_vars,
            z_vars=self.z_vars,
            aux_vars=self.aux_vars,
            parsimonious=self.parsimonious,
        )

    def interleaved_var_order(self) -> List[int]:
        """Interleaved LSB-to-MSB order over ``(x_i, y_i, z_i)`` then remaining ``z``."""
        order: List[int] = []
        for i in range(self.width):
            order.append(self.x_vars[i])
            order.append(self.y_vars[i])
            if i < len(self.z_vars):
                order.append(self.z_vars[i])
        for i in range(self.width, len(self.z_vars)):
            order.append(self.z_vars[i])
        return order

    def lsb_operand_order(self) -> List[int]:
        """Interleaved operand order from LSB to MSB: ``x_0, y_0, x_1, y_1, ...``."""
        order: List[int] = []
        for i in range(self.width):
            order.append(self.x_vars[i])
            order.append(self.y_vars[i])
        return order

    def msb_operand_order(self) -> List[int]:
        """Interleaved operand order from MSB to LSB."""
        order: List[int] = []
        for i in range(self.width - 1, -1, -1):
            order.append(self.x_vars[i])
            order.append(self.y_vars[i])
        return order

    def msb_prefix_then_lsb_order(
        self, prefix_bits: int, *, include_y_prefix: bool = False
    ) -> List[int]:
        """Branch on top ``prefix_bits`` of X (and optionally Y), then LSB-interleaved."""
        if not (0 <= prefix_bits <= self.width):
            raise ValueError(
                f"prefix_bits ({prefix_bits}) must be in 0..{self.width}"
            )
        order: List[int] = []
        seen: set[int] = set()
        for i in range(self.width - 1, self.width - 1 - prefix_bits, -1):
            order.append(self.x_vars[i])
            seen.add(self.x_vars[i])
            if include_y_prefix:
                order.append(self.y_vars[i])
                seen.add(self.y_vars[i])
        for v in self.interleaved_var_order():
            if v not in seen:
                order.append(v)
                seen.add(v)
        return order


# ----------------------------------------------------------------------
# Parsimonious gate primitives (zero extra auxiliary variables)
# ----------------------------------------------------------------------
def _emit_and(cnf: CNF, out: int, a: int, b: int) -> None:
    """Encode ``out <-> (a AND b)`` in 3 clauses."""
    cnf.add_clause((-out, a))
    cnf.add_clause((-out, b))
    cnf.add_clause((out, -a, -b))


def _emit_xor(cnf: CNF, out: int, a: int, b: int) -> None:
    """Encode ``out <-> (a XOR b)`` in 4 clauses."""
    cnf.add_clause((-out, a, b))
    cnf.add_clause((-out, -a, -b))
    cnf.add_clause((out, -a, b))
    cnf.add_clause((out, a, -b))


def _emit_half_adder(cnf: CNF, a: int, b: int, s: int, cout: int) -> None:
    """Encode ``s <-> (a XOR b)`` and ``cout <-> (a AND b)``."""
    _emit_xor(cnf, s, a, b)
    _emit_and(cnf, cout, a, b)


def _emit_full_adder(
    cnf: CNF, a: int, b: int, cin: int, s: int, cout: int
) -> None:
    """Encode ``s <-> (a XOR b XOR cin)`` and ``cout <-> maj(a, b, cin)``."""
    # Parity clauses for s
    cnf.add_clause((-s, a, b, cin))
    cnf.add_clause((-s, a, -b, -cin))
    cnf.add_clause((-s, -a, b, -cin))
    cnf.add_clause((-s, -a, -b, cin))
    cnf.add_clause((s, -a, b, cin))
    cnf.add_clause((s, a, -b, cin))
    cnf.add_clause((s, a, b, -cin))
    cnf.add_clause((s, -a, -b, -cin))
    # Majority clauses for cout
    cnf.add_clause((-cout, a, b))
    cnf.add_clause((-cout, a, cin))
    cnf.add_clause((-cout, b, cin))
    cnf.add_clause((cout, -a, -b))
    cnf.add_clause((cout, -a, -cin))
    cnf.add_clause((cout, -b, -cin))


# ----------------------------------------------------------------------
# Arithmetic relation encoders
# ----------------------------------------------------------------------
def encode_ripple_carry_addition(width: int) -> BooleanArithmeticEncoding:
    """Encode unsigned ``n``-bit addition ``X + Y = Z`` (``Z`` has ``n + 1`` bits).

    Uses a ripple-carry adder with ``n - 1`` auxiliary carry variables.
    """
    if width < 1:
        raise ValueError(f"width must be at least 1; got {width}")
    cnf = CNF()
    x_vars = tuple(cnf.add_var() for _ in range(width))
    y_vars = tuple(cnf.add_var() for _ in range(width))
    z_vars = tuple(cnf.add_var() for _ in range(width + 1))
    aux_vars: List[int] = []

    if width == 1:
        _emit_half_adder(cnf, x_vars[0], y_vars[0], z_vars[0], z_vars[1])
    else:
        carry = cnf.add_var()
        aux_vars.append(carry)
        _emit_half_adder(cnf, x_vars[0], y_vars[0], z_vars[0], carry)
        for i in range(1, width):
            if i == width - 1:
                next_carry = z_vars[width]
            else:
                next_carry = cnf.add_var()
                aux_vars.append(next_carry)
            _emit_full_adder(
                cnf, x_vars[i], y_vars[i], carry, z_vars[i], next_carry
            )
            carry = next_carry

    return BooleanArithmeticEncoding(
        name="ripple_carry_add",
        operation="add",
        width=width,
        cnf=cnf,
        x_vars=x_vars,
        y_vars=y_vars,
        z_vars=z_vars,
        aux_vars=tuple(aux_vars),
        parsimonious=True,
    )


def encode_schoolbook_multiplication(width: int) -> BooleanArithmeticEncoding:
    """Encode unsigned ``n``-bit multiplication ``X * Y = Z`` (``Z`` has ``2n`` bits).

    Uses a shift-and-add schoolbook array multiplier with ripple-carry row
    addition. Every partial product, intermediate sum, and carry variable is
    functionally determined by ``(X, Y)``.
    """
    if width < 1:
        raise ValueError(f"width must be at least 1; got {width}")
    cnf = CNF()
    x_vars = tuple(cnf.add_var() for _ in range(width))
    y_vars = tuple(cnf.add_var() for _ in range(width))
    z_vars = tuple(cnf.add_var() for _ in range(2 * width))
    aux_vars: List[int] = []

    if width == 1:
        _emit_and(cnf, z_vars[0], x_vars[0], y_vars[0])
        cnf.add_clause((-z_vars[1],))
        return BooleanArithmeticEncoding(
            name="schoolbook_mul",
            operation="mul",
            width=width,
            cnf=cnf,
            x_vars=x_vars,
            y_vars=y_vars,
            z_vars=z_vars,
            aux_vars=(),
            parsimonious=True,
        )

    # Partial products p[j][i] <-> x_i AND y_j
    # p[0][0] is directly z_vars[0].
    partial: List[List[int]] = []
    for j in range(width):
        row: List[int] = []
        for i in range(width):
            if j == 0 and i == 0:
                pv = z_vars[0]
            else:
                pv = cnf.add_var()
                aux_vars.append(pv)
            _emit_and(cnf, pv, x_vars[i], y_vars[j])
            row.append(pv)
        partial.append(row)

    # Accumulator holds bits [j .. j + width - 1] before adding row j.
    # After row 0, bits [1 .. width - 1] are partial[0][1..width-1] and
    # bit `width` is implicitly 0 (represented by None).
    acc: List[Optional[int]] = list(partial[0][1:]) + [None]

    for j in range(1, width):
        is_last_row = j == width - 1
        row = partial[j]
        new_acc: List[Optional[int]] = []

        # Bit k = 0: half adder -> (z_vars[j], carry)
        carry = cnf.add_var()
        aux_vars.append(carry)
        assert acc[0] is not None
        _emit_half_adder(cnf, acc[0], row[0], z_vars[j], carry)

        # Bits k = 1 .. width - 1
        for k in range(1, width):
            if is_last_row:
                sum_var = z_vars[j + k]
            else:
                sum_var = cnf.add_var()
                aux_vars.append(sum_var)

            if is_last_row and k == width - 1:
                next_carry = z_vars[2 * width - 1]
            else:
                next_carry = cnf.add_var()
                aux_vars.append(next_carry)

            acc_k = acc[k]
            if acc_k is None:
                _emit_half_adder(cnf, row[k], carry, sum_var, next_carry)
            else:
                _emit_full_adder(cnf, acc_k, row[k], carry, sum_var, next_carry)

            new_acc.append(sum_var)
            carry = next_carry

        new_acc.append(carry)
        acc = new_acc

    return BooleanArithmeticEncoding(
        name="schoolbook_mul",
        operation="mul",
        width=width,
        cnf=cnf,
        x_vars=x_vars,
        y_vars=y_vars,
        z_vars=z_vars,
        aux_vars=tuple(aux_vars),
        parsimonious=True,
    )
