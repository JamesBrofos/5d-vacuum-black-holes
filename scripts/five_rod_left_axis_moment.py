"""The exact reciprocal left-axis moment and the speed dependence of the sharp bound."""

from pathlib import Path
import csv
import numpy as np
import sympy as sp

from five_rod_system import five


def exact_rows():
    m,z,e,S,c,j1,j2,h,b,cl,y=sp.symbols("m z e S c j1 j2 h b cl y")
    D=sp.Matrix([[m+1,1]])
    E=sp.Matrix([[m,1]])
    cE=sp.Matrix([-e*z,e+m*e*z])
    row=D*(sp.eye(2)-cE*E/e)
    assert (row-sp.Matrix([[1+m*z,z]])).applyfunc(sp.expand)==sp.zeros(1,2)
    XR=sp.Matrix([[-1,sp.Symbol("a"),0],[0,-e,0],[0,c,-1]])
    raw=sp.Matrix([[0,*row]])*XR
    assert sp.expand(raw[0,2]+z)==0
    assert (sp.Matrix([[0,m,1]])*XR.subs(e,0))[0,2]==-1
    first=sp.Matrix([1+(1+j2*b/y)/(y-h),-j1/(y-h)+cl*j2/(y*(y-h)),j2/(y*(y-h))])
    assert sp.cancel(sp.residue(first[0],y,h)-1-j2*b/h)==0
    assert sp.cancel(sp.residue(first[2],y,h)-j2/h)==0
    ell=sp.symbols("ell")
    assert sp.cancel(ell-(ell*b)**2/(1+ell*b*b)-ell/(1+ell*b*b))==0


def speed_minimum():
    H,c=sp.symbols('H c',positive=True)
    ell=(1+H)*c/(H+c)
    k=sp.cancel((2+H+ell)**2/(H*ell))
    num=H**2+2*H*c+2*H+3*c
    poly=H**4-6*c*H**2-4*c*(1+c)*H-3*c*c
    assert sp.cancel(k.diff(H)-num*poly/(H**2*c*(H+1)**2*(H+c)**2))==0
    assert sp.cancel(k.diff(c)+(H**2+2*H+c)*num/(c**2*(H+1)*(H+c)**2))==0


def controls():
    Q=sp.Rational
    for n,raw in [(0,("1/6","1/2",0,0,0,0,0,"-1/12",0,"1/6")),
                  (1,("1258623/2896577","1252125/2896577","2285360/2896577",0,"125/224",
                      "891/8480","8037/59360","-7600509/23172616","-45/1484","298125/2896577"))]:
        m=five(n,*map(Q,raw))
        assert not any(m.symmetry()) and not any(m.lower_gauges())
        L,_,_,_,dp,_,ep,_=m.endpoint_residues()
        ell,p,q=-2*L,-2*dp,-2*ep
        b=m.rods[0].upper[0]; z=m.rods[3].upper[1]/m.lengths[2]
        assert ell/(1+ell*b**2)+z**2/p+1/q==1
    rows=0
    for path in (Path(__file__).resolve().parents[1]/"data/five-rod-surfaces").glob("*.csv"):
        with path.open() as stream:
            for row in csv.DictReader(stream):
                ell,p,q=(-2*float(row[k]) for k in ('rLp','rDp','rEp'))
                z=float(row['f1E'])/float(row['e'])
                b=float(row['w2'])-float(row['f0D'])-float(row['f0E'])
                error=abs(ell/(1+ell*b*b)+z*z/p+1/q-1)
                assert np.isfinite(error) and error<5e-7
                rows+=1
    print("Reciprocal left-axis identity and fixed-speed minimum passed; signed controls and",rows,"printed rows.")


if __name__=="__main__":
    exact_rows()
    speed_minimum()
    controls()
