"""Exact six- and seven-rod static index controls with non-coordinate horizon neighbors."""

from math import prod

import sympy as sp
from sympy.polys.agca.extensions import MonogenicFiniteExtension

from general_rod_system import Axis, GeneralRodSystem


def spatial_skew(model, y):
    """Clear the independent spatial entry of CQ-(CQ)^T before any moduli equations."""
    factors = []
    total = sp.zeros(2)
    for i, axis in enumerate((*model.left_axes, *model.right_axes)):
        basis = sp.Matrix([axis.complement, axis.direction])
        update = basis.inv() * sp.Matrix([-axis.f1, axis.length]) * sp.Matrix([axis.direction])
        upper = model.z[i + 1 + int(i >= len(model.left_axes))]
        factors.append((y - upper) * sp.eye(2) + update)
        total += update
    forward = sp.Matrix([[-y, total[0, 1]], [0, 1]])
    for factor in factors:
        forward = forward * factor
    forward *= sp.Matrix([[y - model.z[-1], 0], [-total[1, 0], -1]])
    return sp.Poly(forward[0, 1] + forward[1, 0], y).all_coeffs()


def field_coordinates(equations, parameters):
    """Triangular elimination expresses every spatial jump in one real algebraic field."""
    basis = sp.groebner(equations, *parameters, order="lex", domain=sp.QQ)
    root = parameters[-1]
    modulus = sp.Poly(basis[-1], root, domain=sp.QQ)
    assert len(basis) == len(parameters) and modulus.is_irreducible
    field = MonogenicFiniteExtension(modulus.monic())
    values = []
    for parameter, equation in zip(parameters[:-1], basis[:-1]):
        linear = sp.Poly(equation, parameter)
        assert linear.degree() == 1
        assert (linear.LC().free_symbols | linear.TC().free_symbols) <= {root}
        values.append(-field(linear.TC()) / field(linear.LC()))
    values.append(field.generator)

    def evaluate(expression):
        polynomial = sp.Poly(expression, *parameters, domain=sp.QQ)
        value = field.zero
        for powers, coefficient in polynomial.terms():
            value += field(coefficient) * prod(
                (coord**degree for coord, degree in zip(values, powers)), start=field.one
            )
        return value

    return modulus, field, evaluate


def enclosure(polynomial, lower, upper):
    """Evaluate a rational polynomial on a closed rational interval by Horner's rule."""
    low = high = sp.S.Zero
    for coefficient in polynomial.all_coeffs():
        products = (lower * low, lower * high, upper * low, upper * high)
        low, high = min(products) + coefficient, max(products) + coefficient
    return low, high


def reframe(axes, start):
    changed = []
    for i, axis in enumerate(axes, start):
        complement_sign, rod_sign, shift = (-1)**i, (-1)**(i + 1), i + 2
        complement = tuple(complement_sign * a + shift * b
                           for a, b in zip(axis.complement, axis.direction))
        direction = tuple(rod_sign * b for b in axis.direction)
        spatial_jump = rod_sign * (complement_sign * axis.f1 - shift * axis.length)
        changed.append(Axis(direction, complement, axis.length, sp.S.Zero, spatial_jump))
    return changed


def verify(axes, left_count, parameters, root_interval, degree, product_floor, ratio_floor):
    zero = (sp.S.Zero, sp.S.Zero)
    model = GeneralRodSystem(axes[:left_count], axes[left_count:], zero, zero)
    assert all(abs(sp.det(sp.Matrix([model.rods[i].inverse[2, 1:],
                                    model.rods[i+1].inverse[2, 1:]]))) == 1
               for i in model.axis_corners())
    equations = spatial_skew(model, sp.Symbol("y"))
    modulus, field, evaluate = field_coordinates(equations, parameters)
    assert modulus.degree() == degree and modulus.count_roots(*root_interval) == 1
    lower, upper = modulus.refine_root(*root_interval, eps=sp.Rational(1, 10**20))

    def bounds(value):
        representative = sp.Poly(field.to_sympy(value), parameters[-1], domain=sp.QQ)
        return enclosure(representative, lower, upper)

    assert all(evaluate(entry) == field.zero for entry in model.symmetry())
    assert all(evaluate(entry) == field.zero for entry in model.lower_gauges())
    residues = [evaluate(entry) for entry in model.endpoint_residues()]
    horizon = model.horizon
    for i in range(len(model.z)):
        assert bounds((1 if i == horizon else -1) * residues[2*i])[0] > 0
        assert bounds((-1 if i + 1 == horizon else 1) * residues[2*i + 1])[0] > 0

    changed = reframe(axes, 0)
    other = GeneralRodSystem(changed[:left_count], changed[left_count:], zero, zero)
    assert all(evaluate(entry) == field.zero for entry in other.symmetry())
    assert all(evaluate(entry) == field.zero for entry in other.lower_gauges())
    assert [evaluate(entry) for entry in other.endpoint_residues()] == residues

    def corner_ratio(i):
        return -residues[2*i] / residues[2*i + 1]

    left = prod((corner_ratio(i) for i in model.axis_corners() if i < horizon),
                start=field.one)
    right = prod((corner_ratio(i) for i in model.axis_corners() if i > horizon),
                 start=field.one)
    axis_upper, horizon_lower = -2*residues[2*horizon-2], -2*residues[2*horizon-1]
    horizon_upper, axis_lower = 2*residues[2*horizon], 2*residues[2*horizon+1]
    interior = axis_upper * horizon_lower * horizon_upper * axis_lower
    ratio = right / left
    index = abs(sp.det(sp.Matrix([axes[left_count-1].direction, axes[left_count].direction])))
    assert axis_upper * horizon_upper * left == axis_lower * horizon_lower / right
    assert bounds(field.one - axis_upper * horizon_upper * left)[0] > 0
    assert bounds(interior - field(index**2))[0] > 0
    assert bounds(ratio - interior)[0] > 0
    for quantity, integer in ((interior, product_floor), (ratio, ratio_floor)):
        lo, hi = bounds(quantity)
        assert integer < lo <= hi < integer + 1
    print(f"{len(model.rods)} rods, index {index}, horizon product in "
          f"({product_floor}, {product_floor + 1}), right/left corner ratio in "
          f"({ratio_floor}, {ratio_floor + 1})")


if __name__ == "__main__":
    x, t, u = sp.symbols("x t u")
    unit = sp.S.One
    zero = sp.S.Zero
    a = Axis((1, 1), (0, 1), unit, zero, x)
    verify([a, Axis((-1, 1), (1, 0), unit, zero, t),
            Axis((0, 1), (1, 0), unit, zero, u)], 1, (x, t, u),
           tuple(map(sp.Rational, ("-216/1000", "-215/1000"))), 10, 10, 50)
    verify([a, Axis((1, 2), (0, 1), unit, zero, t),
            Axis((2, 1), (1, 0), unit, zero, t), Axis((1, 1), (1, 0), unit, zero, x)],
           2, (x, t), tuple(map(sp.Rational, ("-481/1000", "-480/1000"))), 9, 25, 138)
