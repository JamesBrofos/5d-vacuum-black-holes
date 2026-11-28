"""Original-matrix tests of the horizon angular form for both sides and variable counts."""
import sympy as sp
from general_rod_system import Axis, GeneralRodSystem


def psd(M):
    return M == M.T and M[0,0]>=0 and M[1,1]>=0 and M.det()>=0


def inspect(m):
    H=m.horizon
    assert not any(m.symmetry()) and not any(m.lower_gauges())
    r=m.endpoint_residues()
    left,hm,hp,right=-2*r[2*H-2],-2*r[2*H-1],2*r[2*H],2*r[2*H+1]
    assert min(left,hm,hp,right)>0
    A,B=m.z[H-1:H+1]
    y=sp.Symbol('y')
    t=(y-A)/(B-A)
    j=sp.Matrix(m.spins)
    F=sp.Matrix(m.adapted(H,y)).applyfunc(sp.cancel)
    P=sp.eye(2).row_join(-t*j)
    S=(P*F*P.T).applyfunc(sp.cancel)
    v,w=(sp.Matrix(rod.inverse[2,1:]) for rod in (m.rods[H-1],m.rods[H+1]))
    rot=sp.Matrix([[0,-1],[1,0]])
    assert -S.subs(y,A)==rot*v*v.T*rot.T/(left*hm)
    assert -S.subs(y,B)==rot*w*w.T*rot.T/(hp*right)
    E=sp.factor(S.det()/((y-A)*(B-y)))
    C=sp.eye(2)+j*sp.Matrix(m.velocities).T/m.h
    assert S.applyfunc(lambda f:sp.limit(f/y,y,sp.oo))==C*sp.diag(1,-1)*C.T
    assert sp.limit(E,y,sp.oo)==1/m.h**2
    principal=1/m.h**2
    for x in m.z:
        if x in (A,B):
            continue
        sres=S.applyfunc(lambda f:sp.cancel((y-x)*f).subs(y,x))
        assert psd(sres if x<A else -sres)
        eres=sp.cancel((y-x)*E).subs(y,x)
        assert (eres<=0 if x<A else eres>=0)
        principal += eres/(y-x)
    assert sp.cancel(E-principal)==0
    d=sp.det(v.row_join(w))
    bound=left*hm*hp*right
    assert d*d<=bound
    if d:
        tt=right*hp/(left*hm+right*hp)
        G=-S.subs(y,A+m.h*tt)
        assert psd(G) and G.det()>0
        for vector in (v,w):
            # Squared norm in the determinant-one form G/sqrt(det G).
            assert (vector.T*G*vector)[0]**2<=bound*G.det()
    if not any(m.balance()):
        assert left*hp==right*hm
    print(len(m.rods),'rods, horizon index',abs(d),'squared index bound',bound,'E(y)',E)
    return E,bound


def examples():
    Q=sp.Rational
    zero=(Q(0),Q(0))
    def axis(v,c,length,f=0,x=0):
        return Axis(v,c,Q(length),Q(f),Q(x))
    a=axis((1,0),(0,1),2)
    b=axis((0,1),(1,0),3)
    for l,r in [([a,b],[b]),([a,b],[a,b]),([a],[b,a,b]),([a],[a,b])]:
        inspect(GeneralRodSystem(l,r,zero,zero))
    split=GeneralRodSystem([axis((1,1),(0,1),'5/7',0,'-1/7')],
                           [axis((-1,1),(1,0),'5/7',0,'1/7')],zero,zero)
    assert inspect(split)==(1,Q(225,16))
    rot=GeneralRodSystem([axis((1,0),(0,1),'9/25','1/5')],[axis((0,1),(1,0),1)],
                         (Q(1),Q(0)),(Q(4,5),Q(0)))
    inspect(rot)
    # Non-coordinate lens control on three finite axes.
    inspect(GeneralRodSystem([], [axis((2,1),(1,0),'1/9',0,'-1/18'),
        axis((1,1),(1,0),'10/189',0,'-5/189'),axis((0,1),(1,0),'95/189',0,'10/189')],zero,zero))
    ring=GeneralRodSystem([], [axis((0,1),(1,0),'9/7')],(Q(8,7),Q(0)),(Q(1,2),Q(0)))
    inspect(ring)
    v,w=Q(1,3),Q(-1,2)
    mp=GeneralRodSystem([],[],(v*(1-w*w)/(1-v*v*w*w),w*(1-v*v)/(1-v*v*w*w)),(v,w))
    assert inspect(mp)==(1/mp.h**2,1)


if __name__=='__main__':
    examples()
