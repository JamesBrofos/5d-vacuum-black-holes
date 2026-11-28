"""Check the terminal time inequalities, rational horizon bound, and native ring controls."""
import ast
from contextlib import redirect_stdout
from io import StringIO
import json
from math import comb
import re

from flint import arb, ctx
import sympy as sp

from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control
from ring_partial_interval import certify, OUTPUT


def scalar_identities():
    h, g, s, S, x, y, t = sp.symbols("h gamma s S x y t", positive=True)
    Y, Z = h+s, h+S
    star = lambda l: l*(h+l)/(h+l+g)
    H = (h+g)*Y*Z/((Y+g)*(Z+g))
    assert sp.cancel((H+star(s))*Z-(H+star(S))*Y) == 0
    assert sp.cancel((H-h)*(Y+g)*(Z+g)-g*(s*S-h*(h+g))) == 0
    assert sp.cancel(Y**2/star(s)-(s+2*h+g+h*(h+g)/s)) == 0
    assert sp.cancel(Y**2/star(s)-Z**2/star(S)+(S-s)*(1-h*(h+g)/(s*S))) == 0
    J = (h+s)/sp.sqrt(s*(1+s))
    assert sp.simplify(2*(s*(1+s))**sp.Rational(3,2)*sp.diff(J,s)-(s*(1-2*h)-h)) == 0
    ss, SS = x**2/(1-x**2), y**2/(1-y**2)
    A = lambda v: (1-h)*v + h/v
    multiplier = (1-y)*(1+x**2/y)/(1+y)
    left = (h+ss)/(x*(h+SS))
    right = (1/y-1)*(1-(SS-ss)*(1-y**2)/y)
    assert sp.cancel((right-left)*(h+SS)*(1-x**2) - (A(y)*multiplier-A(x))) == 0
    D = multiplier.subs(x,t*y)
    assert sp.cancel(A(y)*D-A(t*y)
        - ((1-h)*y*y*t*(D-t)-h*(1-t*D))/(t*y)) == 0
    a, f, z, r, q, u = sp.symbols("a f z r q u")
    V, F, c = 1-a*a, 1-u*(1-a*a), 1/(q-1)-1/r
    w = sp.Matrix([-f,-z,1])
    B = sp.Matrix([[-V,a,0],[a,1-u,0],[0,0,q-1]])-r*w*w.T
    err = (V*z+a*f)**2-F*(f*f-V*c)
    assert sp.cancel(B.det()*V/(r*(q-1))-err) == 0
    assert sp.cancel((q-1)*err.subs(u,q)/V -
        (((q-1)*f+a*z)**2-F.subs(u,q)*(z*z-1+(q-1)/r))) == 0


def split_bernstein_line(values):
    rows = [values]
    while len(rows[-1]) > 1:
        row = rows[-1]
        rows.append([(a+b)/2 for a,b in zip(row,row[1:])])
    return [row[0] for row in rows], [row[-1] for row in reversed(rows)]


def split_bernstein_grid(grid):
    right_left = zip(*(split_bernstein_line(row) for row in zip(*grid)))
    for columns in right_left:
        for subrows in zip(*(split_bernstein_line(row) for row in zip(*columns))):
            yield subrows


def horizon_polynomial():
    t,y = sp.symbols("t y")
    N = (1-y)*(1+t*t*y)
    poly = sp.Poly(1+y-t*N-116*y*y*t*(N-t*(1+y)),t,y)
    m,n = poly.degree_list()
    grid = [[sum(poly.nth(i,j)*sp.Rational(comb(k,i)*comb(l,j),comb(m,i)*comb(n,j))
                 for i in range(k+1) for j in range(l+1))
             for l in range(n+1)] for k in range(m+1)]
    frontier = [(grid,0,0,0)]
    leaves = []
    while frontier:
        coefficients,level,i,j = frontier.pop()
        if min(min(row) for row in coefficients) < 0:
            assert level < 5
            for pos,child in enumerate(split_bernstein_grid(coefficients)):
                frontier.append((child,level+1,2*i+pos//2,2*j+pos%2))
            continue
        # Positivity on all four faces follows from the corner values:
        # a restriction is a nonnegative Bernstein polynomial with a positive endpoint.
        for di in range(2):
            for dj in range(2):
                value = coefficients[-di][-dj]
                if value == 0:
                    assert i+di == 2**level and j+dj == 0
        leaves.append(level)
    assert len(leaves) == 34 and max(leaves) == 5
    print("The terminal horizon polynomial is strictly positive on the open square (34 boxes).")


def check_model(model):
    residues = verify_signed(model)
    S = sum(model.lengths[1:])
    u,q = 2*residues[-1], -2*residues[-2]
    a = -model.rods[-1].lower[0]
    V = 1-a*a
    assert V>0 and 1-u*V>=0
    if len(model.right_axes)==1:
        assert q==u
        print("Balanced four-rod control with angular momenta", model.spins)
        return
    r,p = 2*residues[-3], -2*residues[-4]
    f,f1 = model.rods[-2].upper
    e = model.lengths[-1]
    s = S-e
    Y,Z = model.z[-2:]
    z = f1/e
    assert V*(1-Y*r/(Z*(q-1))) >= e*(1-1/(q*u))
    F = 1-u*V
    assert (V*z+a*f)**2 <= F*(f*f-V*(1/(q-1)-1/r))
    if f == 0:
        assert q>=1+r and p*q>r*u
    print(len(model.rods), "rods, terminal product", p*q/(r*u))


def controls():
    Q = sp.Rational
    zero = Q(0),Q(0)
    check_model(balanced_ring(Q(1,2),Q(3,4)+Q(4,3)))
    for first in (-1,1):
        for second in (-1,1):
            check_model(two_spin_control(first,second))
    directions = [(0,1),(1,0)]
    for lengths in (("1/4","1/3","1/5"),("1/4","1/3","1/5","1/7","1/8")):
        axes = [Axis(directions[i%2],directions[1-i%2],Q(l)) for i,l in enumerate(lengths)]
        check_model(GeneralRodSystem([],axes,zero,zero))
    d,e,j1,j2,w1,w2,f,g,t,z = map(Q,("1258623/2896577","1252125/2896577",
        "2285360/2896577",0,"125/224","891/8480","8037/59360","-7600509/23172616",
        "-45/1484","298125/2896577"))
    axes = [Axis((1,1),(1,0),d,f,g), Axis((0,1),(1,0),e,t,z)]
    check_model(GeneralRodSystem([],axes,(j1,j2),(w1,w2)))
    ctx.prec,ctx.cap = 640,2
    with redirect_stdout(StringIO()) as output:
        certify(json.loads(OUTPUT.read_text())['models']['3-0-one3-fixed horizon'])
    printed = re.search(r'gaps (\[.*\]) all open-rod signs certified',output.getvalue())
    g1,g2,g3 = [arb(v) for v in ast.literal_eval(printed.group(1))]
    assert g1<0 and g2+g3>arb(".46")
    print("Certified rotating six-rod control, sum of terminal relative gaps", (g2+g3).str(12))


if __name__ == "__main__":
    scalar_identities()
    horizon_polynomial()
    controls()
