"""Endpoint determinant and partial fractions for the left matching area."""
import csv
from pathlib import Path

import sympy as sp

from five_rod_system import five
from five_rod_extremal_exterior import check as exterior_controls


def frame():
    w,v,b,c,y=sp.symbols('w v b c y')
    B=sp.Matrix([[-w,-v,1],[1,0,0],[0,1,0]])
    def X(B,t,s):
        return B*sp.Matrix([[-1,0,t],[0,-1,s],[0,0,y]])*B.inv()
    P=X(sp.eye(3),b,c).inv()*X(B,0,0)
    horizon=(P*B).inv()[2,:].applyfunc(sp.cancel)
    assert horizon==sp.Matrix([[-1/y,-w/y,(b+c*w+v*y)/y]]).applyfunc(sp.cancel)
    a=sp.Matrix([[1,0,-b]])
    l=sp.Matrix([[0,0,1]])
    assert sp.cancel(a.col_join(l).col_join(horizon).det()-w/y)==0
    assert sp.cancel(P.det()-1)==0


def value(h,d,e,b,z,ell,p,q):
    return 1-1/(h*(1+ell*b*b))+b*b*z*z/(p*(h+d))+b*b/(q*(h+d+e))


def exact_controls():
    y=sp.symbols('y')
    for n,input_data in [(0,('1/6','1/2',0,0,0,0,0,'-1/12',0,'1/6')),
                         (1,('1258623/2896577','1252125/2896577','2285360/2896577',0,'125/224',
                             '891/8480','8037/59360','-7600509/23172616','-45/1484','298125/2896577'))]:
        d,e,j1,j2,w,v,f,x,g,t=map(sp.Rational,input_data)
        m=five(n,d,e,j1,j2,w,v,f,x,g,t)
        assert not any(m.symmetry()) and not any(m.lower_gauges())
        b=v-f-g
        a=sp.Matrix([[1,0,-b]])
        F=sp.Matrix(m.adapted(0,y))
        scalar=sp.cancel((a*F*a.T)[0])
        ell,H,_,_,p,_,q,_=[-2*k for k in m.endpoint_residues()]
        g0=value(m.h,d,e,b,t/e,ell,p,q)
        assert scalar.subs(y,0)==g0 and ell*H*g0==-w*w
        assert w*w*m.h**2*ell/H <= m.h*ell <= m.h+j2*b


def numerical_controls():
    count=0
    largest=0.0
    root=Path(__file__).resolve().parents[1]/'data/five-rod-surfaces'
    for file in root.glob('*.csv'):
        with file.open() as stream:
            for row in csv.DictReader(stream):
                h,d,e,w,v,f,g,t,L,H,D,E=[float(row[k]) for k in
                    ('h','d','e','w1','w2','f0D','f0E','f1E','rLp','rHm','rDp','rEp')]
                ell,H,p,q=[-2*i for i in (L,H,D,E)]
                g0=value(h,d,e,v-f-g,t/e,ell,p,q)
                largest=max(largest,abs(ell*H*g0+w*w)/(1+w*w))
                count+=1
    return count,largest


if __name__=='__main__':
    frame()
    exact_controls()
    exterior_controls()
    count,error=numerical_controls()
    print(f'Exact endpoint checks passed. The {count} printed rows give largest normalized residual {error:.3g}.')
