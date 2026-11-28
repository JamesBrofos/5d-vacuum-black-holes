"""Native Schur bounds for the first two axial junctions, including opposite poles."""
import numpy as np
import sympy as sp
from flint import arb

from general_balanced_corner_controls import alternating
from general_index_form import mixed_rows
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_exterior_duality import check_arb, check_sympy
from ring_family import balanced_ring, two_spin_control
from ring_native_reversal import reverse
from ring_partial_interval import certified_returning_controls


def verify(model, check, sign):
    timed = (0, model.rods[0].inverse[0])
    angular = [(i, model.rods[i].inverse[2]) for i in (0, 1)]
    rows = [timed, *angular]
    def gram(i):
        def entry(u, w):
            result = mixed_rows(model, u, w, model.z[i], i)
            return 0 if result is sp.S.Zero else result
        return np.array([[entry(u, w) for w in rows] for u in rows], dtype=object)
    axis = model.left_axes[0]
    assert axis.direction[0] == 1 and axis.complement == (0, 1)
    a = axis.direction[1]
    z = axis.f1 / axis.length
    beta = model.rods[0].upper[0]
    tau = axis.f0 - beta*z
    g0, gs = gram(0), gram(1)
    p0, p1, r0 = -g0[1, 1], g0[2, 2], -gs[2, 2]
    outer = lambda v: np.outer(v, v)
    def equal(A, B):
        for x in (A-B).flat:
            check(x)
    equal(g0, p1*outer([0, 0, 1])-p0*outer([beta, 1, 0]))
    equal(gs, -r0*outer([tau, -z, 1]))
    inertia = outer([1, 0, 0])+outer([0, 0, 1])-outer([0, 1, a])
    after = np.zeros((3, 3), dtype=object)
    remote = np.zeros((3, 3), dtype=object)
    for i in range(2, len(model.z)):
        if i <= model.horizon:
            after -= gram(i)
        else:
            pole = gram(i)
            for x in pole[0]:
                check(x)
            remote -= pole
    equal(after, g0+gs-inertia-remote)
    C = 1+p0*beta**2+r0*tau**2
    check(after[0, 0]+C)
    S = after[1:, 1:] + outer(after[0, 1:])/C
    B = np.array([[1, -z], [0, 1]], dtype=object)
    core = np.diag(np.array([p0, r0], dtype=object))-outer([p0*beta, r0*tau])/C
    D = np.array([[1, a], [a, p1-1+a*a]], dtype=object)
    equal(S, D-remote[1:, 1:]-B@core@B.T)
    for entry in (S[0, 0], S[1, 1], S[0, 0]*S[1, 1]-S[0, 1]**2):
        assert sign(entry) >= 0
    assert sign(p1-1) > 0


def algebraic_slope():
    y = sp.Symbol('u')
    modulus = sp.Poly(2*y**3-3*y**2-7*y+2, y, domain=sp.QQ)
    lo, hi = sp.Rational(261, 1000), sp.Rational(262, 1000)
    assert modulus.is_irreducible and modulus.count_roots(lo, hi) == 1
    def reduce(expr):
        n, d = sp.fraction(sp.cancel(expr))
        npol, dpol = (sp.Poly(p, y, domain=sp.QQ) for p in (n,d))
        return (npol*sp.invert(dpol, modulus)).rem(modulus)
    def sign(expr):
        p = reduce(expr)
        if p.is_zero:
            return 0
        assert p.count_roots(lo, hi) == 0
        return sp.sign(p.eval((lo+hi)/2))
    def check(expr):
        assert reduce(expr).is_zero
    x = (1-4*y-4*y*y)/3
    o, zero = sp.S.One, sp.S.Zero
    model = GeneralRodSystem([Axis((1,1),(0,1),o,zero,x),Axis((0,1),(1,0),o,zero,y)],
                             [], (zero,zero), (zero,zero))
    for eq in (*model.symmetry(), *model.lower_gauges()):
        check(eq)
    assert list(map(sign, model.endpoint_residues())) == [-1,1,-1,1,-1,-1,1,1]
    verify(model, check, sign)


def bounds():
    p,r,z=sp.symbols("p r z", positive=True)
    Q=sp.Matrix([[1-1/p,-z],[-z,z*z+1/(p-1)-1/r]])
    check_sympy(Q.det()-(1-(p-1)/r-z*z)/p)
    a,t,b=sp.symbols("a t b")
    D=sp.Matrix([[1,a],[a,p-1+a*a]])
    B=sp.Matrix([[1,-z],[0,1]])
    v=sp.Matrix([t,-b])
    check_sympy((v.T*B.T*D.inv()*B*v)[0]-(t+b*z)**2-(a*(t+b*z)+b)**2/(p-1))


if __name__ == '__main__':
    bounds()
    q=sp.Rational
    for ring in (balanced_ring(q(1,2),q(25,12)),two_spin_control()):
        verify_signed(ring)
        assert not any(ring.balance()) and len(ring.axis_corners()) == 1
    for model in (alternating((q(2,5), q(5,7)),(q(1,8),)),
                  alternating((q(1,6),q(2,7),q(3,8)),(q(1,2), q(5,11)))):
        verify_signed(model)
        verify(model,check_sympy,sp.sign)
    algebraic_slope()
    def interval_sign(value):
        if value.contains(0):
            check_arb(value)
            return 0
        return 1 if value>0 else -1
    for control in certified_returning_controls():
        verify(reverse(control),lambda x: check_arb(x) if isinstance(x,arb) else check_sympy(x),interval_sign)
    print("Both balanced rings, signed 6/8-rod chains, a nonzero algebraic first slope"
          " and three certified rotating reverse charts pass the local matrix checks.")
