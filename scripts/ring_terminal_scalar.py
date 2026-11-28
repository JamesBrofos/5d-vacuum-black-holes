"""Exact terminal scalar target and continuations to its finite lengths."""
import json
from fractions import Fraction as Q

from flint import ctx

from general_rod_search import ROOT
from ring_gauge_continuation import trace
from ring_implicit_balance_search import OUTPUT as DIRECT
from ring_terminal_guards import OUTPUT as GUARDS


def exact():
    h,s,S=Q(1,10**6),Q(1,9999),Q(1,2499)
    r,q=Q(100),Q(50)
    assert r*r==1+1/s and q*q==1+1/S
    z,a,f=Q(31,32),Q(497,500),-Q(2,125)
    Y,Z=h+s,h+S
    e=S-s
    mu,theta=Y/Z,s/S
    V=1-a*a
    K=(q-1)/r
    F=1-q*V
    B,T=1-z*z,1-(1-z)**2
    margins=[1-(1+mu*r)/q,z-Q(1,2),1-z,K-B,
             (1-theta)*(1-mu)*B/q+theta*mu*r*T/q-B,
             F,V-Z*(1-1/q**2)-Y/e*r*f*f,(q-1)*(V+r*f*f)-r*V,
             F*(z*z-1+(q-1)/r)-((q-1)*f+a*z)**2,1-117*h]
    assert all(m>0 for m in margins)
    return [str(v) for v in margins]


def main():
    ctx.prec,ctx.cap=512,2
    result=dict(target_margins=exact(),models={})
    output=ROOT/'data/ring-terminal-scalar.json'
    for i,start in enumerate([('0-one3-free horizon',DIRECT,'closest'),
                              ('0-0',GUARDS,'closest'),('1-0',GUARDS,'closest')]):
        for j,mode in enumerate(('short first smaller spin','short first larger spin',
                                 'long first smaller spin','long first larger spin')):
            d=trace((*start,'terminal scalar '+mode),1e-6,90)
            result['models'][f'{i}-{j}']=d
            last=d['last']
            print(i,j,d['reached'],d['stats'],float(last['target']),last['gaps'],flush=True)
            output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
