"""Exact three-variable exclusion for a balanced first pivot P at most 29/10."""

from fractions import Fraction
import subprocess

import sympy as sp


def constraints(x,y,z):
    v=1-x
    d=v-y*z*z
    k=(2-x)*z-v
    first=x*d-y*v
    second=d*(v*(1+y-z*z)-x)-y*k*k
    det=d*(x-x*z*z-v*y)+y*(v*z*z+x-v*y+k*k-2*z*k)
    return d,first,second,det


def polynomial_identities():
    x,y,z=sp.symbols('x y z')
    d,first,second,det=constraints(x,y,z)
    v=1-x
    e=y*v/d
    shift=(2-x)*z/v-1
    a=1-x+e
    b=-z-e*shift
    c=z*z+x/v-y+e*shift**2
    for v1,v2 in ((first,d*(1-a)),(second,d*v*(1-c)),(det,d*(a*c-b*b))):
        assert sp.cancel(v1-v2)==0
    # A genuinely positive top-left residual Gram above the claimed cutoff.
    q=Fraction
    p,r,z,beta,tau=4,q(51,10),q(73,100),-q(99,100),q(9,10)
    x,y=q(1,p),1/r
    d,first,second,det=constraints(x,y,z)
    assert min(d,first,second)>0 and det<0
    e=y*(1-x)/d
    shift=(2-x)*z/(1-x)-1
    a=beta**2-1+x-e
    c=tau**2+y-z*z-x/(1-x)-e*shift**2
    b=beta*tau+z+e*shift
    assert a>0 and c>0 and a*c-b*b>0


def decide():
    query="""(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
(define-fun v () Real (- 1 x))
(define-fun d () Real (- v (* y z z)))
(define-fun k () Real (- (* (- 2 x) z) v))
(assert (<= (/ 10 29) x))
(assert (<= x (/ 1 2)))
(assert (<= 0 y))
(assert (<= y x))
(assert (<= (/ 1 2) z))
(assert (<= z 1))
(assert (> d 0))
(assert (> (- (* x d) (* y v)) 0))
(assert (> (- (* d (- (* v (- (+ 1 y) (* z z))) x)) (* y k k)) 0))
(assert (<= (+ (* d (- x (* x z z) (* v y)))
               (* y (+ (* v z z) x (- (* v y)) (* k k) (- (* 2 z k))))) 0))
(check-sat)
"""
    result=subprocess.run(['z3','-in'],input=query,capture_output=True,text=True,check=True)
    assert result.stdout.strip()=='unsat',result.stdout
    print('No feasible positive prefix with 2 < P <= 29/10. The rational P=4 scalar control passes.')


if __name__=='__main__':
    polynomial_identities()
    decide()
