"""Check the exterior mixed time moments directly in original adapted matrices."""
import sympy as sp
from five_rod_system import RodSystem
from five_rod_split import SplitSystem
from general_rod_system import Axis, GeneralRodSystem


def check_left(model,H,j2):
    B=model.z[H]
    K=[]
    for i,y in enumerate(model.z):
        r=sp.Matrix(model.adapted(0,y,i)).extract([0,2],[0,2])
        assert r==r.T and r.det()==0
        if i!=H:
            assert r[0,0]<=0 and r[1,1]<=0
        if y>B:
            assert r[0,0]==r[0,1]==0
        K.append(r)
    assert sum(K,sp.zeros(2))==sp.diag(1,-1)
    assert sum(y*r[0,1] for y,r in zip(model.z,K))==j2
    assert sum((B-x)*(-r[0,1]) for i,(x,r) in enumerate(zip(model.z,K)) if i!=H)==j2
    ell=-K[0][1,1]
    assert ell <= 1+j2**2/(B-model.z[0])**2
    return ell


def check():
    Q=sp.Rational
    zero=Q(0)
    ring=RodSystem((0,),(Q(9,7),),((zero,zero),),(Q(8,7),zero),(Q(1,2),zero))
    assert check_left(ring,1,zero)==Q(1,4)
    for data in [(0,0,Q(9,25),1,1,0,Q(4,5),0,Q(1,5),0,0,0),
                 (0,0,1,Q(9,25),0,1,0,Q(4,5),0,0,Q(1,5),0)]:
        model=SplitSystem(*map(Q,data))
        assert not any(model.symmetry())
        check_left(model,2,Q(data[5]))
    ex=(1,0),(0,1)
    def axis(i,length):
        return Axis(ex[i],ex[1-i],Q(length),zero,zero)
    for a,b in [(1,2),(2,1),(2,2),(1,3)]:
        left=[axis(i%2,i+2) for i in range(a)]
        right=[axis((b-i)%2,i+4) for i in range(b)]
        model=GeneralRodSystem(left,right,(zero,zero),(zero,zero))
        assert not any(model.symmetry()) and not any(model.lower_gauges())
        ell=check_left(model,model.horizon,zero)
        residues=model.endpoint_residues()
        assert all(residues[2*i]<0<residues[2*i+1] for i in model.axis_corners())
        assert ell<1 and -4*residues[0]*residues[1]>1
        print(a,b,'left exterior magnitude',ell,'corner product',-4*residues[0]*residues[1])


if __name__=='__main__':
    check()
