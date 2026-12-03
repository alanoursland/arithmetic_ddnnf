"""Native finite-domain (FD-CNF) encoders for unsigned integer arithmetic.

Supports both:
- Direct domain-2 translation of Boolean CNFs into ModeNexus's ``FDCnf``
  (enabling apples-to-apples comparison of ``compile_cnf`` vs. ``compile_fd``
  and ``dtree`` ordering on identical formulas).
- Native radix-B (B = 2^b) block/limb schoolbook multiplication where each
  operand and output limb is a single B-valued FD variable and carries are
  binary FD variables.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from typing import Callable, List, Mapping, Sequence, Tuple

from modenexus.fd import FDCnf, FDSpec

from .boolean import BooleanArithmeticEncoding


@dataclass(frozen=True)
class FDArithmeticEncoding:
    """A native finite-domain CNF encoding of an unsigned arithmetic relation."""

    name: str
    operation: str
    width: int
    radix: int
    num_limbs: int
    cnf: FDCnf
    x_vars: Tuple[int, ...]
    y_vars: Tuple[int, ...]
    z_vars: Tuple[int, ...]
    aux_vars: Tuple[int, ...]
    parsimonious: bool = True

    @property
    def num_vars(self) -> int:
        return self.cnf.spec.num_vars

    @property
    def num_clauses(self) -> int:
        return len(self.cnf.clauses)

    def decode_assignment(
        self, assignment: Mapping[int, int]
    ) -> Tuple[int, int, int]:
        """Decode ``(X, Y, Z)`` unsigned integers from an FD assignment."""
        x = sum(assignment[v] * (self.radix**i) for i, v in enumerate(self.x_vars))
        y = sum(assignment[v] * (self.radix**i) for i, v in enumerate(self.y_vars))
        z = sum(assignment[v] * (self.radix**i) for i, v in enumerate(self.z_vars))
        return x, y, z

    def interleaved_var_order(self) -> List[int]:
        """Interleaved LSB-to-MSB limb order ``(X_i, Y_i, Z_i)`` then remaining ``Z``."""
        order: List[int] = []
        for i in range(self.num_limbs):
            order.append(self.x_vars[i])
            order.append(self.y_vars[i])
            if i < len(self.z_vars):
                order.append(self.z_vars[i])
        for i in range(self.num_limbs, len(self.z_vars)):
            order.append(self.z_vars[i])
        return order

    def msb_operand_order(self) -> List[int]:
        """Interleaved operand limb order from MSB to LSB."""
        order: List[int] = []
        for i in range(self.num_limbs - 1, -1, -1):
            order.append(self.x_vars[i])
            order.append(self.y_vars[i])
        return order

    def z_limb_values(self, target: int) -> Tuple[int, ...]:
        """Decompose unsigned ``target`` into LSB-first radix-B limb values."""
        limit = self.radix ** len(self.z_vars)
        if not (0 <= target < limit):
            raise ValueError(f"target={target} out of range 0..{limit - 1}")
        digits: List[int] = []
        rem = target
        for _ in range(len(self.z_vars)):
            digits.append(rem % self.radix)
            rem //= self.radix
        return tuple(digits)

    def with_unit_evidence(
        self, evidence: Mapping[int, int]
    ) -> "FDArithmeticEncoding":
        """Return a copy of this FD encoding with unit clauses fixing ``evidence``."""
        new_cnf = FDCnf(self.cnf.spec)
        new_cnf.clauses = list(self.cnf.clauses)
        for var, val in sorted(evidence.items()):
            new_cnf.add_clause(((var, frozenset((val,))),))
        return FDArithmeticEncoding(
            name=self.name,
            operation=self.operation,
            width=self.width,
            radix=self.radix,
            num_limbs=self.num_limbs,
            cnf=new_cnf,
            x_vars=self.x_vars,
            y_vars=self.y_vars,
            z_vars=self.z_vars,
            aux_vars=self.aux_vars,
            parsimonious=self.parsimonious,
        )


def boolean_encoding_to_fd(
    enc: BooleanArithmeticEncoding,
) -> FDArithmeticEncoding:
    """Translate a Boolean ``CNF`` encoding directly into a domain-2 ``FDCnf``."""
    spec = FDSpec()
    for _ in range(enc.cnf.num_vars):
        spec.add_var(2)
    fd_cnf = FDCnf(spec)
    for clause in enc.cnf.clauses:
        fd_lits = [
            (abs(lit) - 1, (1,) if lit > 0 else (0,))
            for lit in clause
        ]
        fd_cnf.add_clause(fd_lits)

    return FDArithmeticEncoding(
        name=f"{enc.name}_fd2",
        operation=enc.operation,
        width=enc.width,
        radix=2,
        num_limbs=enc.width,
        cnf=fd_cnf,
        x_vars=tuple(v - 1 for v in enc.x_vars),
        y_vars=tuple(v - 1 for v in enc.y_vars),
        z_vars=tuple(v - 1 for v in enc.z_vars),
        aux_vars=tuple(v - 1 for v in enc.aux_vars),
        parsimonious=enc.parsimonious,
    )


def _emit_func_table(
    cnf: FDCnf,
    inputs: Sequence[int],
    output: int,
    fn: Callable[..., int],
) -> None:
    """Encode ``output = fn(*inputs)`` parsimoniously via one FD clause per input tuple."""
    spec = cnf.spec
    domains = [range(spec.sizes[v]) for v in inputs]
    full_sets = [spec.full(v) for v in inputs]
    for vals in product(*domains):
        out_val = fn(*vals)
        clause = [
            (u, full_u - {val})
            for u, full_u, val in zip(inputs, full_sets, vals)
        ]
        clause.append((output, frozenset((out_val,))))
        cnf.add_clause(clause)


def encode_fd_radix_multiplication(
    width: int, bits_per_limb: int
) -> FDArithmeticEncoding:
    """Encode unsigned ``width``-bit multiplication in radix ``B = 2^bits_per_limb``.

    Each operand has ``L = width // bits_per_limb`` limbs of domain size ``B``,
    and the output ``Z`` has ``2L`` limbs of domain size ``B``. Every partial
    product limb, intermediate sum, and binary carry is functionally determined
    by ``(X, Y)``, so the encoding is strictly parsimonious (``B^(2L) = 4^width``
    models).
    """
    if bits_per_limb < 1:
        raise ValueError(f"bits_per_limb must be >= 1; got {bits_per_limb}")
    if width < bits_per_limb or width % bits_per_limb != 0:
        raise ValueError(
            f"width ({width}) must be a positive multiple of "
            f"bits_per_limb ({bits_per_limb})"
        )

    radix = 1 << bits_per_limb
    num_limbs = width // bits_per_limb
    num_z_limbs = 2 * num_limbs

    spec = FDSpec()
    cnf = FDCnf(spec)
    x_vars = tuple(spec.add_var(radix) for _ in range(num_limbs))
    y_vars = tuple(spec.add_var(radix) for _ in range(num_limbs))
    z_vars = tuple(spec.add_var(radix) for _ in range(num_z_limbs))
    aux_vars: List[int] = []

    terms: List[List[int]] = [[] for _ in range(num_z_limbs)]
    carries: List[List[int]] = [[] for _ in range(num_z_limbs)]

    # 1. Partial products X_i * Y_j = p_lo + radix * p_hi
    max_hi = ((radix - 1) * (radix - 1)) // radix
    for i in range(num_limbs):
        for j in range(num_limbs):
            if i == 0 and j == 0:
                p_lo = z_vars[0]
            else:
                p_lo = spec.add_var(radix)
                aux_vars.append(p_lo)
            _emit_func_table(
                cnf,
                (x_vars[i], y_vars[j]),
                p_lo,
                lambda a, b, r=radix: (a * b) % r,
            )
            terms[i + j].append(p_lo)

            if max_hi > 0:
                p_hi = spec.add_var(max_hi + 1)
                aux_vars.append(p_hi)
                _emit_func_table(
                    cnf,
                    (x_vars[i], y_vars[j]),
                    p_hi,
                    lambda a, b, r=radix: (a * b) // r,
                )
                terms[i + j + 1].append(p_hi)

    # 2. Column-wise radix-B reduction
    for m in range(num_z_limbs):
        while True:
            if len(terms[m]) >= 2:
                a = terms[m].pop(0)
                b = terms[m].pop(0)
                cin = carries[m].pop(0) if carries[m] else None
                is_final = (len(terms[m]) == 0) and (len(carries[m]) == 0)
                s = z_vars[m] if is_final else spec.add_var(radix)
                if not is_final:
                    aux_vars.append(s)

                max_sum = (spec.sizes[a] - 1) + (spec.sizes[b] - 1) + (
                    1 if cin is not None else 0
                )
                if cin is None:
                    _emit_func_table(
                        cnf, (a, b), s, lambda u, v, r=radix: (u + v) % r
                    )
                    if max_sum >= radix and m + 1 < num_z_limbs:
                        cout = spec.add_var(2)
                        aux_vars.append(cout)
                        _emit_func_table(
                            cnf, (a, b), cout, lambda u, v, r=radix: (u + v) // r
                        )
                        carries[m + 1].append(cout)
                else:
                    _emit_func_table(
                        cnf,
                        (a, b, cin),
                        s,
                        lambda u, v, c, r=radix: (u + v + c) % r,
                    )
                    if max_sum >= radix and m + 1 < num_z_limbs:
                        cout = spec.add_var(2)
                        aux_vars.append(cout)
                        _emit_func_table(
                            cnf,
                            (a, b, cin),
                            cout,
                            lambda u, v, c, r=radix: (u + v + c) // r,
                        )
                        carries[m + 1].append(cout)
                terms[m].append(s)

            elif len(terms[m]) == 1 and len(carries[m]) >= 1:
                a = terms[m].pop(0)
                cin = carries[m].pop(0)
                is_final = len(carries[m]) == 0
                s = z_vars[m] if is_final else spec.add_var(radix)
                if not is_final:
                    aux_vars.append(s)

                max_sum = (spec.sizes[a] - 1) + 1
                _emit_func_table(
                    cnf, (a, cin), s, lambda u, c, r=radix: (u + c) % r
                )
                if max_sum >= radix and m + 1 < num_z_limbs:
                    cout = spec.add_var(2)
                    aux_vars.append(cout)
                    _emit_func_table(
                        cnf, (a, cin), cout, lambda u, c, r=radix: (u + c) // r
                    )
                    carries[m + 1].append(cout)
                terms[m].append(s)

            elif len(terms[m]) == 0:
                if carries[m]:
                    terms[m].extend(carries[m])
                    carries[m].clear()
                else:
                    cnf.add_clause(((z_vars[m], frozenset((0,))),))
                    terms[m].append(z_vars[m])
                    break
            else:
                # Exactly 1 term and 0 carries remaining.
                last = terms[m][0]
                if last != z_vars[m]:
                    _emit_func_table(cnf, (last,), z_vars[m], lambda u: u)
                break

    return FDArithmeticEncoding(
        name=f"fd_radix{radix}_mul",
        operation="mul",
        width=width,
        radix=radix,
        num_limbs=num_limbs,
        cnf=cnf,
        x_vars=x_vars,
        y_vars=y_vars,
        z_vars=z_vars,
        aux_vars=tuple(aux_vars),
        parsimonious=True,
    )
