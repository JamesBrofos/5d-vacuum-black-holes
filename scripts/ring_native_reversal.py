"""Exact chart reversal at every adapted axial reading and every global node."""
import sympy as sp

from five_rod_system import C, product
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control


def reverse(model):
    def axes(items):
        return [Axis(axis.direction[::-1], axis.complement[::-1], axis.length, axis.f0, axis.f1)
                for axis in reversed(items)]
    return GeneralRodSystem(axes(model.right_axes), axes(model.left_axes),
                            model.spins[::-1], model.velocities[::-1])


def equal(A, B):
    assert all(not sp.sympify(x).has(sp.Float) and sp.cancel(x) == 0 for x in sp.Matrix(A)-sp.Matrix(B))


def check(model, signed):
    mirror = reverse(model)
    N = len(model.z)
    Z = model.z[-1]
    assert list(mirror.z) == [Z-x for x in reversed(model.z)]
    assert mirror.h == model.h
    S = sp.Matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
    involutions = []
    for i, a in enumerate(model.rods):
        f, g = a.upper if i not in (0, N) else (0, 0)
        K = sp.Matrix([[1, 0, -f], [0, 1, -g], [0, 0, -1]])
        H = sp.Matrix(a.basis)*K*sp.Matrix(a.inverse)
        involutions.append(H)
        equal(H*H, sp.eye(3))
        equal(sp.Matrix(a.inverse)[2, :]*H, -sp.Matrix(a.inverse)[2, :])
    equal(sp.Matrix([mirror.endpoint_residues()]), -sp.Matrix([model.endpoint_residues()[::-1]]))
    C0 = sp.Matrix(C)
    for y in (sp.Rational(-7, 3), sp.Rational(37, 6)):
        m = Z-y
        for i in range(N):
            old = sp.Matrix(model.transition(i, y, True))
            new = sp.Matrix(mirror.transition(N-1-i, m))
            equal(new, S*involutions[i+1]*old*involutions[i]*S)
        F = sp.Matrix(product([model.transition(i, y) for i in range(N)]))
        Fnew = sp.Matrix(product([mirror.transition(i, m) for i in range(N)]))
        A = C0*S*involutions[-1]
        equal(C0*Fnew, A*F.inv()*C0*A.T)
        for i in range(N+1):
            equal([mirror.adapted(N-i, m)[2, 2]], [model.adapted(i, y)[2, 2]])
    if signed:
        before = verify_signed(model)
        after = verify_signed(mirror)
        assert after == tuple(-x for x in reversed(before))


if __name__ == '__main__':
    q = sp.Rational
    check(balanced_ring(q(1, 2), q(3, 4)+q(4, 3)), True)
    for s1 in (-1, 1):
        for s2 in (-1, 1):
            check(two_spin_control(s1, s2), True)
    check(GeneralRodSystem([], [], (q(2, 9), q(-1, 5)), (q(-1, 3), q(2, 7))), False)
    check(GeneralRodSystem(
        [Axis((1, 2), (0, 1), q(4, 3), q(1, 7), q(2, 9)),
         Axis((2, 3), (1, 1), q(5, 6), q(-1, 5), q(1, 8))],
        [Axis((1, 2), (0, 1), q(3, 2), q(2, 11), q(-2, 7)),
         Axis((-1, 1), (1, 0), q(2, 3), q(-1, 4), q(3, 10))],
        (q(1, 3), q(-2, 5)), (q(2, 9), q(1, 4))), False)
    print('Raw reversal, all incident residues, the mixed-frame split chart, and the balanced controls passed.')
