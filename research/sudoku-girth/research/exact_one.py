from dataclasses import dataclass


@dataclass(frozen=True)
class ExactOne:
    variable_count: int
    clauses: tuple[tuple[int, int, int], ...]
    witness: tuple[bool, ...] | None = None


class Circuit:
    """Encode Boolean gates with positive exact-one triples and unique auxiliaries."""

    def __init__(self, inputs):
        self.values = list(inputs)
        self.clauses = []
        self.true = self.variable(True)
        self.false = self.variable(False)
        self.second_false = self.variable(False)
        third_false = self.variable(False)
        self.clauses.extend((
            (self.true, self.false, self.second_false),
            (self.true, self.false, third_false),
            (self.true, self.second_false, third_false),
        ))
        self.complements = {self.true: self.false, self.false: self.true}
        for variable in range(len(inputs)):
            self.negate(variable)

    def variable(self, value):
        variable = len(self.values)
        self.values.append(value)
        return variable

    def negate(self, variable):
        if variable not in self.complements:
            value = self.values[variable]
            opposite = self.variable(None if value is None else not value)
            self.clauses.append((variable, opposite, self.false))
            self.complements[variable] = opposite
            self.complements[opposite] = variable
        return self.complements[variable]

    def disjunction(self, left, right):
        if self.true in (left, right):
            return self.true
        if left == self.false:
            return right
        if right == self.false:
            return left

        a, b = self.values[left], self.values[right]
        known = a is not None and b is not None
        both_false = self.variable(not a and not b if known else None)
        only_right = self.variable(not a and b if known else None)
        only_left = self.variable(a and not b if known else None)
        both_true = self.variable(a and b if known else None)
        choose_left_true = self.variable(a if known else None)
        output = self.variable(a or b if known else None)
        self.clauses.extend((
            (both_false, only_right, choose_left_true),
            (only_left, both_true, self.negate(choose_left_true)),
            (only_left, both_true, self.negate(left)),
            (only_right, both_true, self.negate(right)),
            (both_false, output, self.false),
        ))
        return output

    def require_true(self, variable):
        self.clauses.append((variable, self.false, self.second_false))

    def finish(self, *, with_witness):
        witness = tuple(self.values) if with_witness else None
        if witness is not None and (
            any(type(value) is not bool for value in witness)
            or any(sum(witness[index] for index in clause) != 1 for clause in self.clauses)
        ):
            raise ValueError("the supplied inputs do not satisfy the circuit")
        return ExactOne(len(self.values), tuple(self.clauses), witness)


def from_cnf(clauses, variables, *, with_reference=False):
    """Use signed one-based literals. Optionally add one explicit reference model."""
    clauses = tuple(tuple(clause) for clause in clauses)
    if variables < 0 or any(not 1 <= abs(literal) <= variables for clause in clauses for literal in clause):
        raise ValueError("literal outside the declared variable range")
    if with_reference:
        circuit = Circuit([False] * (variables + 1))
        switch = variables
        disabled = circuit.negate(switch)
        for variable in range(variables):
            circuit.require_true(circuit.disjunction(switch, circuit.negate(variable)))
    else:
        circuit = Circuit([None] * variables)
        disabled = circuit.false

    for clause in clauses:
        result = disabled
        for literal in clause:
            variable = abs(literal) - 1
            operand = variable if literal > 0 else circuit.negate(variable)
            result = circuit.disjunction(result, operand)
        circuit.require_true(result)
    return circuit.finish(with_witness=with_reference)


def with_solution_count(count):
    """Encode all binary integers x with 0 <= x < count, with zero as a witness."""
    if count < 1:
        raise ValueError("expected a positive solution count")
    circuit = Circuit([False] * count.bit_length())
    lesser = circuit.false
    for bit in range(count.bit_length()):
        if count & (1 << bit):
            lesser = circuit.disjunction(circuit.negate(bit), lesser)
        else:
            lesser = circuit.negate(circuit.disjunction(bit, circuit.negate(lesser)))
    circuit.require_true(lesser)
    return circuit.finish(with_witness=True)
