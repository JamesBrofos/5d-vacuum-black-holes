"""Mixed angular rows and their three remote poles in the six-rod split."""
import numpy as np
import sympy as sp

from general_balanced_corner_controls import alternating
from general_index_form import mixed
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from five_rod_system import Rod, RodSystem


def kernel(y, s, b, z):
    return sp.Matrix([y, b*(y-s)+s*z, s-y])


def symbolic_transfer(a, b):
    s,f,z,g,t,y = sp.symbols("s f z g t y")
    def rod(frame,upper):
        mat=sp.Matrix(frame)
        return Rod(np.array(mat.inv(),dtype=object),np.array(mat,dtype=object),(0,0),upper)
    model=object.__new__(RodSystem)
    model.z=[0,s]
    model.rods=[rod(sp.eye(3),(g,t)),rod([[1,0,0],[0,0,1],[0,1,a]],(f,s*z)),
                rod([[1,0,0],[0,1,0],[0,b,1]],(g,t))]
    # Express the three native rows in the first finite axis frame.
    rows=[]
    for i in range(3):
        row=sp.Matrix([model.rods[i].inverse[2]])
        if i == 0:
            row = row*sp.Matrix(model.transition(0, y, False))
        elif i == 2:
            row = row*sp.Matrix(model.transition(1, y, True))
        rows.append(row)
    mat=rows[0].col_join(rows[1]).col_join(rows[2])
    assert all(sp.cancel(x)==0 for x in kernel(y,s,b,z).T*mat)


def native_control(model):
    residues=verify_signed(model)
    H=model.horizon
    assert H==3 and len(model.right_axes)==1
    s,l=model.left_axes[0].length,model.left_axes[1].length
    z=model.left_axes[0].f1/s
    a,b=model.left_axes[0].direction[1],model.left_axes[1].direction[0]
    p0,P,pr,r,q=(-2*residues[0],2*residues[1],-2*residues[2],2*residues[3],-2*residues[-2])
    d,Y,Z=model.z[2:]
    g=s/(Z-s)
    root=[sp.Matrix(3,3,lambda m,n: mixed(model,m,n,x,i)) for i,x in enumerate(model.z)]
    dirs=sp.Matrix([0,1,b]),sp.Matrix([1,a,1])
    inf=dirs[0]*dirs[0].T-dirs[1]*dirs[1].T
    assert sum(root,sp.zeros(3))==inf
    delta=sp.Matrix([1,b,-1])
    K=root[0]+root[1]-inf
    gamma=[-(delta.T*root[i]*delta)[0] for i in (2,3,4)]
    assert gamma[0]>=0 and gamma[1]<=0 and gamma[2]>=0
    c=-mixed(model,1,H+1,Z,4)
    tail=sp.Matrix([1,c,1+b*c+g*(1+z*c)])
    assert -q*root[-1]==tail*tail.T
    remainder=K-tail*tail.T/q
    assert remainder==-root[2]-root[3] and remainder.det()==0
    u,v=sp.symbols('u v')
    shape= s**2*((1+a*z)**2-z**2)+(P*z**2-p0)*u*v+(r-pr*(b-z)**2)*(s-u)*(s-v)
    assert sp.expand((kernel(u,s,b,z).T*K*kernel(v,s,b,z))[0]-shape)==0
    assert sp.expand(shape-sum((u-x)*(v-x)*G for x,G in zip(model.z[2:],gamma)))==0
    assert sp.cancel(shape.subs({u:d,v:Y})- (Z-d)*(Z-Y)*g**2*(1+z*c)**2/q)==0
    print("six-rod native split", "first two outgoing/incoming",p0,P,pr,r,
          "signed remaining derivative weights",gamma)


def even_winding_control():
    """Certify a static, non-diagonal split with outer zero slope and b=2."""
    x,y,t=sp.symbols("x y t")
    one=sp.S.One
    zero=sp.S.Zero
    model=GeneralRodSystem([Axis((1,0),(0,1),one,zero,x),
                            Axis((2,1),(1,0),one,zero,y)],
                           [Axis((2,1),(1,0),one,zero,t)], (zero,zero), (zero,zero))
    equations=[sp.expand(f) for f in (*model.lower_gauges(),*model.symmetry()) if f!=0]
    basis=sp.groebner(equations,x,y,t,domain=sp.QQ)
    modulus=sp.Poly(basis[-1],t,domain=sp.QQ)
    assert [sp.degree(v,x) for v in basis]==[1,0,0]
    assert sp.diff(basis[0],x)==sp.diff(basis[1],y)==1
    low,high=-sp.Rational(160727,10**6),-sp.Rational(160725,10**6)
    assert modulus.degree()==11 and modulus.count_roots(low,high)==1
    def reduce(f):
        return sp.Poly(basis.reduce(sp.expand(f))[1],t,domain=sp.QQ)
    def sign_at_root(f):
        p=reduce(f)
        if p.is_zero:
            return 0
        assert p.count_roots(low,high)==0
        return sp.sign(p.eval((low+high)/2))
    residues=model.endpoint_residues()
    assert list(map(sign_at_root,residues))==[-1,1,-1,1,-1,-1,1,1,-1,1]
    assert all(sign_at_root(residues[2*i]+residues[2*i+1])!=0 for i in model.axis_corners())
    assert sign_at_root(x)>0 and sign_at_root(1-2*x)>0
    mats=[sp.Matrix(3,3,lambda m,n:mixed(model,m,n,X,i)) for i,X in enumerate(model.z)]
    V=sp.Matrix([1,2,-1])
    gammas=[-(V.T*mats[i]*V)[0] for i in (2,3,4)]
    assert list(map(sign_at_root,gammas))==[1,0,1]
    sr,a,b=one,0,2
    for i,X in enumerate(model.z):
        assert all(reduce(f).is_zero for f in mats[i]*kernel(X,sr,b,x))
    u,v=sp.symbols("u v")
    p0,P,pr,r,q=-2*residues[0],2*residues[1],-2*residues[2],2*residues[3],-2*residues[-2]
    balance_shape=1-x*x+(P*x*x-p0)*u*v+(r-pr*(b-x)**2)*(1-u)*(1-v)
    diff=sp.Poly(balance_shape-sum((u-X)*(v-X)*g for X,g in zip(model.z[2:],gammas)),u,v)
    assert all(reduce(f).is_zero for f in diff.coeffs())
    c=-mixed(model,1,4,model.z[-1],4)
    g=one/(model.z[-1]-one)
    tail=sp.Matrix([1,c,1+b*c+g*(1+x*c)])
    assert all(reduce(f).is_zero for f in q*mats[-1]+tail*tail.T)
    print("even winding b=2, isolated algebraic signed six-rod root, three failed balances and 0<z<1/2")


if __name__=="__main__":
    a,b=sp.symbols("a b")
    symbolic_transfer(0,b)
    symbolic_transfer(a,0)
    even_winding_control()
    Q=sp.Rational
    for l in [(Q(2,5),Q(5,7),Q(1,8)), (Q(9,11),Q(1,7),Q(2,3))]:
        native_control(alternating(l[:2],l[2:]))
