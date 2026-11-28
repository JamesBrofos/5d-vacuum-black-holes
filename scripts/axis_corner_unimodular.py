"""Check corner transfer rows for general integer axial frames, including an index-two corner."""

import numpy as np
import sympy as sp

from five_rod_system import RodSystem


def reduced(matrix):
    return sp.Matrix(matrix).applyfunc(sp.cancel)


def frame_algebra():
    alpha,beta,gamma,delta = sp.symbols("alpha beta gamma delta")
    f,x,g,t,tau = sp.symbols("f x g t tau",nonzero=True)
    A = sp.Matrix([[-1,0,f],[0,-1,x],[0,0,tau]])
    B = sp.Matrix([[-1,0,g],[0,-1,t],[0,0,tau]])
    frame = sp.Matrix([[1,0,0],[0,alpha,beta],[0,gamma,delta]])
    P = reduced(A.inv()*frame*B)
    assert P.row(2) == reduced(sp.Matrix([[0,-gamma/tau,delta+gamma*t/tau]]))
    assert sp.cancel(P[1:,1:].det()-alpha*delta+beta*gamma) == 0
    Y,Z,Zref = sp.symbols("y Z Zref")
    axis_x = lambda f,x: sp.Matrix([[-1,0,f],[0,-1,x],[0,0,Y-Z]])
    for a in (-1,1):
        for sign in (-1,1):
            D = sp.Matrix([[1,0,0],[0,a,beta],[0,0,sign]])
            N = sp.eye(3)
            N[1,2] = a*beta*(1+Y-Zref)
            changed = axis_x(sign*f,a*sign*x-sign*beta*(Z-Zref))
            assert reduced(D.inv()*changed*D-axis_x(f,x)*N) == sp.zeros(3)
            assert (D*N.inv()).row(2) == sp.Matrix([[0,0,sign]])
    p,s,a,u,q = sp.symbols("p s a u q")
    v = sp.Matrix([a,1,p])
    G = v*v.T+sp.diag(-1,-u,q-s**2)
    F = 1-u*(1-a*a)
    assert sp.expand(G.det()-u*p*p+(q-s*s)*F)==0
    V = sp.Symbol("V")
    F = 1-u*V**2
    assert sp.expand(s*s*F+u*p*p-u*F*(p+s*V)**2-(s-u*V*(p+s*V))**2)==0


def index_two():
    q = sp.S.Zero
    d,x = sp.Rational(5,3),-sp.Rational(2,3)
    v,u = (1,2),(0,1)
    system = RodSystem((0,), (d,), ((q,x),), (q,q),(q,q))
    axes = sp.Matrix([[1,0,0],[0,*u],[0,*v]])
    system.rods[2].inverse = np.array(axes)
    system.rods[2].basis = np.array(axes.inv())
    # The general (212),(214) terms with det(u,v)=-1.
    system.rods[0].upper = q,2*(d+2*x)
    system.rods[-1].lower = q,x
    assert not any(system.symmetry()) and not any(system.lower_gauges())
    residues = tuple(system.endpoint_residues())
    assert residues == (-sp.Rational(1,4),-sp.Rational(1,2),sp.Rational(1,2),
                         sp.Rational(5,2),-sp.Integer(4),sp.Rational(2,5))
    P,U = -2*residues[-2],2*residues[-1]
    assert P*U == 4*(1+1/d) and P/U == 10 > 9
    y = sp.symbols("y")
    for i,rod in enumerate(system.rods):
        mat = reduced(system.adapted(i,y))
        assert mat==mat.T
        num = sp.Poly(sp.cancel(mat[2,2]*sp.prod(y-z for z in system.z)),y)
        lo = system.z[i-1] if i else -sp.oo
        hi = system.z[i] if i<len(system.z) else sp.oo
        sample = hi-1 if i==0 else lo+1 if i==len(system.z) else (lo+hi)/2
        assert num.count_roots(lo,hi)==0
        assert sp.sign(mat[2,2].subs(y,sample)) == (-1 if i==1 else 1)
    print("General transition, four shear/sign changes, weights and signed index-two example pass.")


if __name__=="__main__":
    frame_algebra()
    index_two()
