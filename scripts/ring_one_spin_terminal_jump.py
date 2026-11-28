"""Original-matrix checks of the time-row recurrence and the two-terminal contradiction."""
import sympy as sp

from five_rod_system import C
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control

q = sp.Rational
R, L = (1, 0), (0, 1)


def vanish(value):
    for entry in list(value) if isinstance(value, sp.MatrixBase) else [value]:
        assert not sp.sympify(entry).has(sp.Float)
        assert sp.cancel(entry) == 0


def time_rows(model, signed=True):
    if signed:
        verify_signed(model)
    y = sp.Symbol('y')
    j1, j2 = model.spins
    omega = sp.Matrix([model.velocities])
    h = model.h
    beta, g = model.rods[0].upper
    alpha = -model.rods[-1].lower[0]
    gamma = beta*j2
    D = y*(y+1-h)+gamma
    initial = (y+gamma)*omega - beta*(y-h)*sp.Matrix([[0, 1]])
    W = initial
    product = sp.eye(3)
    for i, axis in enumerate(model.right_axes):
        x = model.z[i+2]
        raw = sp.Matrix(model.transfers[i+1])
        c = sp.Matrix(axis.rod().basis[1:, 1:])*sp.Matrix([-axis.f1, axis.length])
        v = sp.Matrix([axis.direction])
        vanish(raw[1:, 1:]-c*v)
        vanish((W.subs(y, x)*c)[0]-D.subs(y, x)*axis.f0)
        W = (W+((W*c)[0]-D*axis.f0)*v/(y-x)).applyfunc(sp.cancel)
        product *= sp.eye(3)+raw/(y-x)
    Z = model.z[-1]
    S = Z-h
    product *= sp.Matrix(model.rods[-1].x(model.rods[-1].lower, y-Z))
    pi, K = product[0, 1:], product[1:, 1:]
    target = sp.Matrix([[-j1*y+g*j2, -j2]])
    quotient = D*pi+initial*K-target
    native = sp.Matrix(C)
    for i in range(len(model.z)):
        native *= sp.Matrix(model.transition(i, y))
    vanish(y*(y-h)*(native[0, 1:]-native[1:, 0].T)-quotient)
    vanish(quotient)
    vanish(W-sp.Matrix([[alpha*(y+1+S)-j1, j2]]))
    if model.right_axes[-1].direction == L and model.right_axes[-1].complement == R:
        E = model.right_axes[-1]
        Y = Z-E.length
        vanish(D.subs(y, Y)*E.f0-E.length*j2+E.f1*W[0].subs(y, Y))
        if j2 == 0:
            vanish(alpha*(1+S)-j1)
            vanish((1+Y-h)*E.f0+alpha*E.f1)


def generated_time_data(axes, j):
    """Enforce the native time symmetry by backward evaluation at y=h−1."""
    S = sum(a.length for a in axes)
    row = sp.Matrix([[j/(1+S), 0]])
    output = []
    s = S
    for ax in reversed(axes):
        c = sp.Matrix(ax.rod().basis[1:, 1:])*sp.Matrix([-ax.f1, ax.length])
        f0 = (row*c)[0]/(1+s-ax.length)
        row += f0*sp.Matrix([ax.direction])
        output.append(Axis(ax.direction, ax.complement, ax.length, f0, ax.f1))
        s -= ax.length
    return GeneralRodSystem([], list(reversed(output)), (j, 0), tuple(row))


def scalar_checks():
    x, y, b = sp.symbols('x y b')
    L = y**2*(y/(1-y)-x)
    U = (y**2-x**2)**2/(1-y**2)
    gap = (1+y)*(1-b+y*b)-y*(1-b**2)**2
    vanish(((L-U)*(1-y**2)).subs(x, y*b)-y**3*gap)
    # Positive certificate for 0<b,y<1.
    vanish(gap-(1-b)*((1-y)+y*(1-b+b**2+b**3))-y*b*(1+y))
    for r, q0 in [(sp.Integer(100), sp.Integer(50)), (q(9, 5), q(4, 3))]:
        assert (L-U).subs({x: 1/r, y: 1/q0}) > 0


def controls():
    scalar_checks()
    time_rows(balanced_ring(q(1, 2), q(3, 4)+q(4, 3)))
    for sign1 in (-1, 1):
        for sign2 in (-1, 1):
            time_rows(two_spin_control(sign1, sign2))
    for count in (3, 5):
        axes = [Axis(L, R, q(1)) if i%2 == 0 else Axis(R, L, q(1))
                for i in range(count)]
        model = generated_time_data(axes, q(1))
        time_rows(model)
        assert any(model.balance()) and model.spins[0] != 0
    axes = [Axis(L, R, q(2, 9), 0, q(-1, 7)),
            Axis((1, 2), L, q(1, 5), 0, q(2, 11)),
            Axis((1, 1), (3, 2), q(3, 8), 0, q(-1, 9)),
            Axis(L, R, q(2, 5), 0, q(1, 4))]
    partial = generated_time_data(axes, q(-3, 7))
    assert partial.h > 0 and partial.right_axes[-1].f0 != 0 and any(partial.symmetry())
    time_rows(partial, signed=False)
    print('Native time rows, signed one- and two-spin controls, arbitrary angular prefixes and strict scalar separation passed.')


def rotating_return():
    """Isolate a nonzero last time jump on the actual six-rod returning winding."""
    from flint import arb
    from general_rod_search import Diagram
    from ring_gauge_interval import certify
    # Decimal inputs specify exact geometry here; the eight other entries seed
    # the Newton step. The fixed spin ratio is zero throughout contraction.
    row = {
        'h': '0.000001',
        'parameters': ['1e-12', '0.00010001000000010001', '0.00030015006302551023',
                       '1.0001495488473608', '0', '0.9998494736636793',
                       '0.00007256803808778', '-9.99776892885e-13', '9.99999987259e-13',
                       '9.99846358575037e-5', '-0.000100009689390636',
                       '-0.000027416596769948', '0.000027426209270166'],
    }
    data, box = certify(Diagram('rotating one-spin return', (), (L, (1, 1), L)), row)
    h, d, b, e = data['lengths'][0]
    j = box[0]
    f0, f1 = data['up'][0, -2]
    alpha = -data['lo'][0, -1, 0]
    assert arb('-0.000028') < f0 < arb('-0.000027')
    assert abs((1+d+b)*f0+alpha*f1) < arb('1e-50')
    assert abs((1+d+b+e)*alpha-j) < arb('1e-50')
    print('The certified returning winding has a strictly negative last time jump:', f0.str(15))


if __name__ == '__main__':
    controls()
    rotating_return()
