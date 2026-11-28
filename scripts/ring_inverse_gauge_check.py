"""Exact native-to-inverse pole conjugacies and infinity coefficients."""
from fractions import Fraction

import sympy as sp

from five_rod_system import product
from general_rod_search import C, L, R, Diagram, complement
from general_rod_system import Axis, GeneralRodSystem
from ring_survivor_search import ps_control


def build(diagram, values):
    m=len(diagram.left)+len(diagram.right)
    v=tuple(map(sp.Rational,values))
    axes=[Axis(a,complement(a),v[i],*v[m+4+2*i:m+6+2*i])
          for i,a in enumerate((*diagram.left,*diagram.right))]
    n=len(diagram.left)
    return GeneralRodSystem(axes[:n],axes[n:],v[m:m+2],v[m+2:m+4])


def check(diagram, x):
    model=build(diagram,x)
    residues=[]
    for i,z in enumerate(model.z):
        inv=product([model.transition(t,z,True,t==i) for t in reversed(range(len(model.z)))])
        res=sp.Matrix(inv@C)
        v=product([model.transition(t,z) for t in range(i+1,len(model.z))])
        s=sp.Matrix(model.rods[i+1].inverse@v)
        native=sp.Matrix(model.adapted(i+1,z,i))
        assert s.det()!=0 and -s*res*s.T==native
        if i+1<len(model.z):
            assert native[:2,:]==sp.zeros(2,3)
        else:
            a,e=model.rods[-1].lower
            assert sp.Matrix([a,1,e])*res[1,:]==res
        residues.append(res)
    total=sum(residues,sp.zeros(3))
    skew=total-total.T
    assert skew[0,1]==skew[1,2]==0
    for y in (-3,2+2*model.z[-1],-7):
        y=sp.Rational(y)
        n=sp.Matrix(product([model.transition(t,y,True) for t in reversed(range(len(model.z)))])@C)
        assert n-n.T==sum(((r-r.T)/(y-z) for r,z in zip(residues,model.z)),sp.zeros(3))
    return skew[0,2]


def main():
    ps_control()
    models=(Diagram('one',(),(L,(1,1),L)),
            Diagram('split',((1,1),),((1,1),L)),
            Diagram('split4',(R,(1,1)),((1,1),L)))
    for d in models:
        m=len(d.left)+len(d.right)
        values=[Fraction(i+1,i+7) for i in range(3*m+4)]
        values[m+2:m+4]=[v/4 for v in values[m+2:m+4]]
        skew=check(d,values)
        assert skew!=0
        print(d.name,'coefficient in 02 skew at infinity:',skew)
    static=Diagram('static returning ring',(),(L,R,L))
    point=('9/7',2,'9/7',0,0,0,0,0,0,0,0,0,0)
    native=build(static,point)
    assert not any(native.lower_gauges()) and not any(native.symmetry())
    assert any(native.balance())
    assert check(static,point)==0
    d=Diagram('two-spin ring',(),(L,))
    assert check(d,('15/28','13/14','1/7','2/3','17/12','5/12','-15/56'))==0


if __name__=='__main__':
    main()
