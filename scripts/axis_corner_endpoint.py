"""Exact endpoint-only corner determinant, including its off-shell skew defect."""

import numpy as np
import sympy as sp

from five_rod_system import RodSystem


def core(f, tau):
    return sp.Matrix([[-1, 0, f[0]], [0, -1, f[1]], [0, 0, tau]])


def adj(f, tau):
    return sp.Matrix([[-tau, 0, f[0]], [0, -tau, f[1]], [0, 0, 1]])


def form(rod, f, tau, block):
    return sp.Matrix(rod.basis) * block(f, tau) * sp.Matrix(rod.inverse)


def product(matrices):
    result = sp.eye(3)
    for matrix in matrices:
        result *= matrix
    return result


def transfer(s, i, y, backward):
    a, b = s.rods[i:i+2]
    t = y-s.z[i]
    if backward:
        return form(b, b.lower, t, adj) * form(a, a.upper, t, core)
    return form(a, a.upper, t, adj) * form(b, b.lower, t, core)


def symbolic():
    a,b,c,d,j1,j2,w1,w2,y = sp.symbols("a b c d j1 j2 w1 w2 y")
    g,h,x,k = sp.symbols("gamma gamma_inv upper lower")
    f0, f1 = sp.symbols("f0L f1L")
    W = sp.Matrix([[a,b],[c,d]])
    NA = -g*(c-k*d)
    NB = -h*(b-x*d)
    skew = -h*(a-x*c)-k*NB
    assert sp.expand(-NA*NB-g*h*W.det()-g*d*skew) == 0
    horizon = sp.Matrix([[-w1,-w2,1],[1,0,0],[0,1,0]])
    height = 1-j1*w1-j2*w2
    H = horizon*core((j1,j2),y-height)*adj((0,0),y)*horizon.inv()
    assert sp.simplify(H-y*sp.eye(3)-sp.Matrix([-1,j1,j2])*sp.Matrix([[1,w1,w2]])) == sp.zeros(3)
    spatial = (H*core((f0,f1),y))[1:,1:]
    assert sp.expand(spatial.det()+y*(y*y+(1-height)*y+j2*f0))==0


def check(s, require_defect=False):
    defects = []
    C = sp.diag(-1, 1, -1)
    for i in range(2,len(s.z)):
        y = s.z[i]
        A, B = s.rods[i:i+2]
        left = product(transfer(s,l,y,True) for l in reversed(range(i)))
        right = product(transfer(s,l,y,False) for l in range(i+1,len(s.z)))
        T = sp.Matrix(A.inverse)*transfer(s,i,y,False)*sp.Matrix(B.basis)
        S = sp.Matrix(B.inverse)*transfer(s,i,y,True)*sp.Matrix(A.basis)
        W = -sp.Matrix(A.inverse)*left*C*right.T*sp.Matrix(B.inverse).T
        NA, NB = W*T.T, S*W
        D = sp.prod(y-z for l,z in enumerate(s.z) if l!=i)
        eps, gamma = (sp.Matrix(A.inverse)*sp.Matrix(B.basis))[1:,1:].det(), (sp.Matrix(A.inverse)*sp.Matrix(B.basis))[2,1]
        gp = (sp.Matrix(B.inverse)*sp.Matrix(A.basis))[2,1]
        P = 1+1/(y-s.h)+s.rods[0].upper[0]*s.rods[1].upper[1]/(y*(y-s.h))
        assert W[1:,1:].det() == -eps*D**2*P and eps*gp == -gamma
        assert NA[2,2] == D*sp.Matrix(s.adapted(i,y,i))[2,2]
        assert NB[2,2] == D*sp.Matrix(s.adapted(i+1,y,i))[2,2]
        defect = gamma*W[2,2]*(NB[2,1]-NB[1,2])
        assert -NA[2,2]*NB[2,2] == gamma**2*D**2*P+defect
        defects.append(bool(defect))
    assert any(defects) == require_defect


def controls():
    z,Q = sp.S.Zero, sp.Rational
    six = RodSystem((0,-1,-2),(Q(5,67),Q(8,67),Q(8,67)),
                    ((z,-Q(2,67)),(z,Q(8,335)),(z,Q(2,67))),(z,z),(z,z))
    ring = RodSystem((0,), (Q(9,7),), ((z,z),), (Q(8,7),z), (Q(1,2),z))
    index = RodSystem((0,), (Q(5,3),), ((z,-Q(2,3)),), (z,z), (z,z))
    raw = sp.Matrix([[1,0,0],[0,0,1],[0,1,2]])
    index.rods[2].basis = np.array(raw.inv())
    index.rods[2].inverse = np.array(raw)
    index.rods[0].upper = z,Q(2,3)
    index.rods[-1].lower = z,-Q(2,3)
    rotating = RodSystem((4,3,2),(Q(3,5),Q(4,7),Q(2,3)),
                         ((Q(1,3),-Q(2,5)),(-Q(1,7),Q(1,2)),(Q(1,9),-Q(1,4))),
                         (Q(1,3),-Q(2,7)),(Q(1,4),Q(1,5)))
    for s in (six,ring,index):
        check(s)
    check(rotating,require_defect=True)
    print("Three symbolic identities, six-rod and indexed examples, balanced ring, and off-shell rotating defect pass.")


if __name__ == "__main__":
    symbolic()
    controls()
