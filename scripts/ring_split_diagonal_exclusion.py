"""Exact scalar comparisons and original-matrix controls for the diagonal six-rod exclusion."""
import subprocess
import sympy as sp
from flint import arb
from general_rod_search import Diagram
from general_rod_system import verify_signed
from ring_exterior_duality import check_arb
from ring_family import balanced_ring,two_spin_control
from ring_gauge_interval import certify


def arithmetic():
    r=sp.Rational;k=r(15,14);E=r(31,100);m=(1-k/2)*E
    assert k*k>r(8,7) and 2*E+r(25,7)*E*E<r(49,50)
    def F(t,c,p):
        return p*(1-3*t/5+(c+r(1,8))*(1-t))+m-1
    def H(t,p):
        return p*(1-3*t/5+1-t)+E-1
    assert H(r(9,50),r(1,2))>0
    for t,c,expected in [(r(1,10),r(3,4),r(43,5600)),(r(7,50),r(6,7),r(97,4000)),
                         (r(9,50),r(8,9),r(1417,252000))]:
        assert F(t,c,r(1,2))==expected
    t=sp.Symbol('t')
    p=r(19,50)+r(17,25)*t
    f=sp.Poly((1-t*t)*p**2-t*p-E/2,t)
    assert f.eval(r(9,50))<0 and f.diff().eval(r(9,50))<0 and all(f.nth(i)<0 for i in (2,3,4))
    for end,expected in [(r(9,50),r(25089,1750000)),(r(1,2),r(237,14000))]:
        assert F(end,r(9,10),p.subs(t,end))==expected and H(end,p.subs(t,end))>0
    # Weaker affine square-root bounds suffice in both independent real-algebraic tests.
    query="""(set-logic QF_NRA)
(declare-const t Real)(declare-const p Real)(declare-const c Real)
(assert (and (> t 0) (< t (/ 1 2)) (> p (/ 1 2)) (>= c (/ 3 4))
 (> (* (- 1 (* t t)) p p) (+ (* p t) (/ 31 200)))
 (>= (* 2 (- c 1) (+ 1 (* 25 t))) (- 1))))
(assert (or (<= (+ (* p (+ (- 1 (* (/ 3 5) t)) (- 1 t))) (/ 31 100)) 1)
 (<= (+ (* p (+ (- 1 (* (/ 3 5) t)) (* (+ c (/ 1 8)) (- 1 t)))) (* (/ 13 28) (/ 31 100))) 1)))
(check-sat)"""
    assert subprocess.run(['z3','-in'],input=query,text=True,capture_output=True,check=True).stdout.strip()=='unsat'


def native(ratio):
    diag=Diagram('positive-jump time budget',((1,0),(1,1)),((1,1),))
    seed=[.0101879,-.00607845,.00242758,.243005,.0000547774,-.433335,-.00133557,-.147722]
    data,box=certify(diag,dict(h='0.99983734',parameters=[1,1,1,'0.01',ratio,*seed]))
    s,l,h,e=data['lengths'][0];d=s+l;Y=d+h;W=h+e;Z=Y+e
    mats=data['mats'][0];res=data['residues'][0]
    E0,V,X=[-dist*mats[i,0,0,0] for i,dist in enumerate((Y,l+h,h))]
    B,U=h*mats[3,-1,0,0],W*mats[4,-1,0,0]
    p0,P,r0,r,q=-2*res[0],2*res[1],-2*res[2],2*res[3],-2*res[-2]
    j1=box[0];j2=arb(ratio)*100*j1;J=j1+j2
    z=box[3]/s
    beta=data['up'][0,0,0];tau=box[2]-beta*z
    m0=Y*p0*beta;ms=(l+h)*r0*tau
    check_arb(E0+V+X+B+U+h-1)
    check_arb(d*(p0*P-1)-1-B/Y-U/Z)
    check_arb(d*m0-s*J+(1-z)*(s*j1+l*ms))
    check_arb(V-(l+h)*r0*tau**2)
    check_arb(j2**2-j1**2-((1+d)*E0+(1+l)*V+X-(1+e)*U-B))
    left=h*(1+E0/Y+V/(l+h))
    TL=-4*res[4]*res[6]
    check_arb(TL*X*(X+left)-J**2)
    assert (B+U)*(B+U+W)>j1**2


if __name__=='__main__':
    arithmetic()
    for model in (balanced_ring(sp.Rational(1,2),sp.Rational(25,12)),two_spin_control()):
        verify_signed(model)
        assert not any(model.balance()) and len(model.axis_corners())==1
    native('-.00999');native('-.01001')
    print('All rational comparisons, independent real-algebraic implications,'
          ' native diagonal mixed readings and time budgets pass.')
