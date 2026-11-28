"""Check the angular transfer at the last two poles of the six-rod one-spin ring."""
import sympy as sp
from general_balanced_corner_controls import alternating
from general_index_form import mixed
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control


def zero(expr):
    assert not sp.sympify(expr).has(sp.Float) and sp.cancel(expr)==0


def polynomial_rows():
    y,h,d,b,e,a,f,z,x,w=sp.symbols('y h d b e a f z x w')
    s,S=d+b,d+b+e
    Y,Z=h+s,h+S
    first=sp.Matrix([[1,-x/(y-h-d)],[0,(y-h)/(y-h-d)]])
    middle=sp.eye(2)+sp.Matrix([a*f+b,-f])*sp.Matrix([[1,a]])/(y-Y)
    last=sp.Matrix([[1,-e*z/(y-Z)],[0,(y-Y)/(y-Z)]])
    R=sp.Matrix([[y-Z,0],[w,-1]])
    entry=(first*middle*last*R)[1,1]/y
    formula=-(y-h)*((y-Y)**2-a*f*(y-Y)+f*e*z)/(y*(y-h-d)*(y-Y)*(y-Z))
    zero(entry-formula)
    zero(sp.cancel((y-Y)*formula).subs(y,Y)-s*f*z/(Y*b))
    zero(sp.cancel((y-Z)*formula).subs(y,Z)+S*(e-(a-z)*f)/(Z*(b+e)))
    r,q=sp.symbols('r q')
    zero(1-(q-1)/r-1/q-(q-1)*(r-q)/(q*r))


def native_control(model,signed):
    if signed:
        verify_signed(model)
    y=sp.Symbol('y')
    first,D,E=model.right_axes
    assert first.direction==E.direction==(0,1)
    a=D.direction[1]
    d,b,e=first.length,D.length,E.length
    h=model.h
    Y,Z=model.z[-2:]
    f,z=D.f1,E.f1/e
    formula=-(y-h)*((y-Y)**2-a*f*(y-Y)+f*e*z)/(y*(y-h-d)*(y-Y)*(y-Z))
    zero(mixed(model,0,0,y)-formula)
    zero(mixed(model,0,0,Y,len(model.z)-2)-(d+b)*f*z/(Y*b))
    zero(mixed(model,0,0,Z,len(model.z)-1)+(d+b+e)*(e-(a-z)*f)/(Z*(b+e)))


def returning_control():
    """A static signed point on the actual surviving primitive diagram."""
    x, f, z = sp.symbols("x f z")
    one = sp.S.One
    model = GeneralRodSystem([], [Axis((0, 1), (1, 0), one, 0, x),
                                  Axis((1, 1), (0, 1), one, 0, f),
                                  Axis((0, 1), (1, 0), one, 0, z)],
                             (sp.S.Zero, sp.S.Zero), (sp.S.Zero, sp.S.Zero))
    basis = sp.groebner(model.lower_gauges().tolist(), x, f, z)
    X, F = x-basis[0], f-basis[1]
    polynomial = sp.Poly(basis[2], z)
    lo, hi = sp.Rational(218833, 10**6), sp.Rational(218835, 10**6)
    assert polynomial.degree() == 6 and polynomial.count_roots(lo, hi) == 1
    assert X.free_symbols == F.free_symbols == {z}

    def reduce(expr):
        return sp.Poly(sp.sympify(expr).subs({x: X, f: F}), z, domain=sp.QQ).rem(polynomial)

    def sign(expr):
        expr = reduce(expr)
        if expr.is_zero:
            return 0
        assert expr.count_roots(lo, hi) == 0
        return sp.sign(expr.eval((lo+hi)/2))

    assert all(reduce(v).is_zero for v in [*model.symmetry(), *model.lower_gauges()])
    assert [sign(v) for v in model.endpoint_residues()] == [-1, -1, 1, 1, -1, 1, -1, 1, -1, 1]
    assert all(sign(gap) for gap in model.balance())
    u = sp.Symbol("u")
    nodes = list(model.z)
    for i, residues in enumerate(model.diagonal_spectral_residues()):
        if i == 0:
            top, bot = nodes[0]-u, 1
        elif i == len(nodes):
            top, bot = nodes[-1]+u, 1
        else:
            top, bot = nodes[i-1]+nodes[i]*u, 1+u
        # On u>0, multiply the rational spectral reading by the product of its
        # linear denominators. Their signs are fixed by the endpoint order.
        factors = [top-z0*bot for z0 in nodes]
        target_sign = (-1 if i == model.horizon else 1)*(-1)**(len(nodes)-i)
        numerator = sum(reduce(v).as_expr()*sp.prod(factors[:j]+factors[j+1:])
                        for j, v in enumerate(residues))
        coefficients = [sign(c) for c in sp.Poly(numerator, u).all_coeffs()]
        assert target_sign in coefficients and all(c in (0, target_sign) for c in coefficients)
    print("Unit-length surviving six-rod diagram has a signed real algebraic root and three nonzero gaps.")


if __name__=="__main__":
    q=sp.Rational
    polynomial_rows()
    returning_control()
    native_control(alternating([],[q(3,7),q(1,5),q(1,6)]),True)
    for a in (-1,1):
        axes=[Axis((0,1),(1,0),q(3,8),q(1,6),q(1,5)),
              Axis((1,a),(0,1),q(1,3),q(1,7),q(-1,9)),
              Axis((0,1),(1,0),q(2,9),q(-1,10),q(-1,3))]
        spin=GeneralRodSystem([],axes,(q(2,3),0),(q(2,5),q(1,6)+a*q(1,7)-q(1,10)))
        native_control(spin,False)
    for ring in (balanced_ring(q(1,2),q(3,4)+q(4,3)),two_spin_control()):
        verify_signed(ring)
        assert len(ring.axis_corners())==1 and not any(ring.balance())
    print("Symbolic angular transfer, both pole signs, rotating off-shell frames and signed controls passed.")
