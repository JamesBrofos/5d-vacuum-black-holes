"""Check the winding-one three-axis kernel, determinant and signed contraction."""

import sympy as sp

from five_rod_system import five


def square(*v):
    col = sp.Matrix(v)
    return col*col.T


def check_identities():
    r, u, z, k, h, d, e, y = sp.symbols("r u z k h d e y")
    S, Y, Z = d+e, h+d, h+d+e
    T, B = z*(2-z), 1-z**2
    rows = sp.Matrix([[-1/(y-Y), 1], [0, 1], [-1/(y-Z), e*z/(y-Z)]])
    v = sp.Matrix([y-Y, Y+e*z-y, Z-y])
    assert (rows.T*v).applyfunc(sp.cancel) == sp.zeros(2, 1)
    A = (square(1, 0, 1)-square(1, 1, 0)
         +r*(square(1, 0, 0)-square(0, 1, -z))
         +u*(square(1-z, 1, 0)-square(0, 0, 1)))
    v0, vh = v.subs(y, 0), v.subs(y, h)
    cross = (v0.T*A*vh)[0]
    diag = (vh.T*A*vh)[0]
    assert sp.expand(cross-d*Y*r*T-(e**2-S*Z*u)*B) == 0
    assert sp.expand(diag-d**2*r*T-(e**2-S**2*u)*B) == 0
    assert sp.expand(Y*diag-d*cross-h*e*(e-S*u)*B) == 0
    minor = A.extract((1,2), (1,2)).det()
    assert sp.expand((minor+r*(u-1)*(k+z**2-1)).subs(u, 1+k*r)) == 0
    assert sp.expand(A.det().subs(u, 1+k*r)-k*r**3*(B-k*T)
                     +r*(k*r+1)*B*(k+z**2-1)) == 0
    # Determinant of the time/E rows after removing the signed lower E pole.
    a, g, q = sp.symbols("a g q")
    sub = sp.Matrix([[a**2-1-r*g**2, r*g], [r*g, q-1-r]])
    assert sp.expand(sub.det()-(1-a**2)*(r-q+1)+r*(q-1)*g**2) == 0


def check_matrices(n, values):
    data = five(n, *map(sp.Rational, values))
    assert not any(data.symmetry()) and not any(data.lower_gauges())
    d, e = data.lengths[1:]
    h, Y, Z = data.z[1:]
    t = data.rods[3].upper[1]
    z = t/e
    j2 = data.rods[1].upper[1]
    gamma = data.rods[0].upper[0]*j2
    y = sp.Symbol("y")
    fE = sp.Matrix(data.adapted(3, y)).applyfunc(sp.cancel)
    # At a DE junction, D=(1,1) in the E angular frame for every winding.
    rows = sp.Matrix([[0,-1/(y-Y),1],[0,0,1],[0,-1/(y-Z),t/(y-Z)]])
    K = (rows*fE*rows.T).applyfunc(sp.cancel)
    residues = [K.applyfunc(lambda s: sp.cancel((y-pole)*s).subs(y,pole))
                for pole in data.z]
    _, _, _, _, dp, em, ep, rm = data.endpoint_residues()
    assert residues[2] == 2*dp*square(1,0,0)+2*em*square(0,1,-z)
    assert residues[3] == 2*ep*square(1-z,1,0)+2*rm*square(0,0,1)
    assert sum(residues, sp.zeros(3)) == square(n,n-1,1)-square(1,1,0)
    assert (-residues[0]).is_positive_semidefinite and residues[1].is_positive_semidefinite
    assert all(m.rank() <= 1 for m in residues[:2])
    det = K.extract((0,1),(0,1)).det()
    assert sp.cancel(det+(y**2+(1-h)*y+gamma)/((y-Y)**2*y*(y-h))) == 0
    print(f"n={n}: all three transported axial rows, the two adjacent mixed residues, and the spatial determinant agree.")


if __name__ == "__main__":
    check_identities()
    check_matrices(1, ("1258623/2896577", "1252125/2896577", "2285360/2896577",
                       0, "125/224", "891/8480", "8037/59360", "-7600509/23172616",
                       "-45/1484", "298125/2896577"))
    check_matrices(0, ("1/6","1/2",0,0,0,0,0,"-1/12",0,"1/6"))
