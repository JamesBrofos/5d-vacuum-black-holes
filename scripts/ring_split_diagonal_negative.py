"""The diagonal angular contradiction and the exact pressure/spin comparisons."""
import subprocess
import sympy as sp
from flint import arb
from general_index_form import mixed
from general_rod_search import Diagram,complement
from general_rod_system import Axis,GeneralRodSystem,verify_signed
from ring_exterior_duality import check_sympy,check_arb
from ring_family import balanced_ring,two_spin_control
from ring_gauge_interval import certify


def arithmetic():
    t,u,v,a,w,c,P,r,q,d,l,W = sp.symbols('t u v a w c P r q d l W')
    s=d-l; g=s/(l+W)
    readings=(P*(1+w)-1-c,r-g+w+(1+g)*w*c,q-1-g-(1-g*w)*c)
    L=(d*w-W)*readings[0]+l*readings[1]+W*readings[2]
    check_sympy(L-(1+w)*((d*w-W)*P-s)-l*r-W*q)
    M=(d*w-W)**2*P/d+l*r+W*q
    check_sympy(2*L-M-d*P*((1+w)**2-(1+W/d)**2)+2*(1+w)*s-l*r-W*q)
    check_sympy((1+u)*(1+(1+u)**2/(4*u))-4-(u-1)*(u**2+8*u-1)/(4*u))
    check_sympy(2-4*t+t*t-2/(1+2*t)+u*t-t*(u+t-8*t/(1+2*t)))
    check_sympy(2-4*t+t*t+sp.Rational(3,4)*(7*t-1)-1/(4*t)
                -(sp.Rational(5,4)+5*t/4+t*t-1/(4*t)))
    check_sympy((1-a)*(1-w*w)-w*(2-w)-(a*w*w-2*w+1-a))
    # A direct exact-real decision independently checks every scalar subregion used in the note.
    query="""(set-logic QF_NRA)
(declare-const t Real)(declare-const u Real)(declare-const v Real)
(assert (and (> t 0) (<= t (/ 1 2)) (> u 0) (< u 1) (>= v (+ 1 t)) (>= v (* 7 t))
             (<= (* u (+ 1 u) (+ v t)) 2)))
(assert (<= (+ (* (+ 2 (* -4 t) (* t t) (* u (+ v -2 (- u)))) (- v t)) (* t (- 1 t))) 0))
(check-sat)"""
    assert subprocess.run(['z3','-in'],input=query,text=True,capture_output=True,check=True).stdout.strip()=='unsat'


def native(ratio):
    diagram=Diagram('diagonal angular combination',((1,0),(1,1)),((1,1),))
    seed=[.0101879,-.00607845,.00242758,.243005,.0000547774,-.433335,-.00133557,-.147722]
    row=dict(h='0.99983734',parameters=[1,1,1,'0.01',ratio,*seed])
    data,box=certify(diagram,row)
    j1,w2=box[:2]; j2=arb(ratio)*100*j1
    s,l,h,e=data['lengths'][0]
    w1=(1-h-w2*j2)/j1
    axes=[Axis(v,complement(v),length,box[2+2*i],box[3+2*i])
          for i,(v,length) in enumerate(zip((*diagram.left,*diagram.right),(s,l,e)))]
    model=GeneralRodSystem(axes[:2],axes[2:],(j1,j2),(w1,w2))
    _,_,d,Y,Z=model.z;W=Z-d
    res=data['residues'][0]; P,r,q=2*res[1],2*res[3],-2*res[-2]
    w=-axes[0].f1/s;g=s/(l+W)
    c=-mixed(model,1,4,Z,4)
    roots=(P*(1+w)-1-c,r-g+w+(1+g)*w*c,q-1-g-(1-g*w)*c)
    energy=arb(0)
    for i,t,val,pivot in zip((0,1,4),(d,l,W),roots,(P,r,q)):
        x=model.z[i]
        quad=(1 if i<2 else -1)*(mixed(model,2,2,x,i)-2*mixed(model,2,4,x,i)+mixed(model,4,4,x,i))
        check_arb(quad-val**2/pivot)
        energy+=t*quad
    J=j1+j2
    check_arb(energy-2*h*res[7]-2*res[6]*J**2/h)
    L=(d*w-W)*roots[0]+l*roots[1]+W*roots[2]
    M=(d*w-W)**2*P/d+l*r+W*q
    check_arb(L-(1+w)*((d*w-W)*P-s)-l*r-W*q)
    assert energy*M-L**2>0


if __name__=='__main__':
    arithmetic()
    for model in (balanced_ring(sp.Rational(1,2),sp.Rational(25,12)),two_spin_control()):
        verify_signed(model)
        assert not any(model.balance()) and len(model.axis_corners())==1
    native('-.00999');native('-.01')
    print('Both ring controls, exact signed three-pole combinations, Cauchy gap,'
          ' horizon energy and exact real-arithmetic exclusion pass.')
