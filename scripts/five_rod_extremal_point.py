"""Trace and enclose finite endpoint-admissible points near the extremal double collapse.

A raw unbalanced gap near 5/2 excludes a simultaneous root throughout each
reported contraction box, even when both relative gaps meet the discovery test.
"""

import argparse
import csv
import json
from math import comb
from pathlib import Path

import mpmath as mp
import sympy as sp

from five_rod_extremal_surfaces import build,branch_polynomials,centre,unknown,s
from five_rod_system import C,five
from five_rod_surface_map import DEFAULT_DATA,FIELDS

SIGNS = (-1,-1,1,1,-1,1,-1,1)


def point(z,q):
    v,c,U,V,F,G,b=q
    h=d=z*z
    j=1-c*h
    x=-d+F*z**3
    f=-x+U*z**4
    t=G*z**3
    g=-t+V*z**4
    return [1,d,b*z**3,j,z*0,(1-h)/j,v*h,f,x,g,t]


def signature_coefficients(sys):
    out=[]
    for k,row in enumerate(sys.diagonal_spectral_residues()):
        left=[(sys.z[k-1] if k else sys.z[0])-v for v in sys.z]
        right=[-1 if k==0 else 1]*4 if k in (0,4) else [sys.z[k]-v for v in sys.z]
        cc=[0]*4
        for i,r in enumerate(row):
            terms=[r]
            for z in range(4):
                if i!=z:
                    terms=[a+b for a,b in zip([q*left[z] for q in terms]+[0],
                                              [0]+[q*right[z] for q in terms])]
            cc=[a+b for a,b in zip(cc,terms)]
        sign=(-1)**(4-k)*(-1 if k==1 else 1)
        out.append([q*sign/comb(3,i) for i,q in enumerate(cc)])
    return out


def signature_margin(coeff,depth=0):
    tol=max(map(abs,coeff))*mp.mpf("1e-12")
    if min(coeff)>tol:
        return True
    if min(coeff[0],coeff[-1])<=tol or depth==12:
        return False
    rows=[list(coeff)]
    for _ in range(3):
        rows.append([(a+b)/2 for a,b in zip(rows[-1],rows[-1][1:])])
    return (signature_margin([a[0] for a in rows],depth+1)
            and signature_margin([a[-1] for a in reversed(rows)],depth+1))


def root_at(pp,z,seed):
    fun=sp.lambdify((s,*unknown),pp,cse=True,modules="mpmath")
    return list(mp.findroot(lambda *a:fun(z,*a),seed,tol=mp.power(10,-mp.mp.dps+16)))


def setup(equations,k,winding):
    if winding == 1:
        pp,_=branch_polynomials(equations,k)
        return pp,centre,point,[*equations[:6],equations[6+k]]
    from five_rod_extremal_zero import centre0,polynomial_system,state
    if k!=0:
        raise ValueError("Only the inner-balanced winding-zero branch is defined.")
    pp,_=polynomial_system(equations)
    def point0(z,q):
        h,d,e,j,w2,f,x,g,t=state(z,q)
        return [0,d,e,j,z*0,(1-h)/j,w2,f,x,g,t]
    return pp,centre0,point0,equations


def trace(equations,z_values,directory,winding,kinds,certified=False):
    mp.mp.dps=100
    path=directory/"extremal.csv"
    key_fields=["n","kind","d"]
    existing=set()
    if path.exists():
        with path.open() as stream:
            existing={tuple(row[x] for x in key_fields) for row in csv.DictReader(stream)}
    with path.open("a",newline="",buffering=1) as stream:
        writer=csv.DictWriter(stream,[*FIELDS,"bernstein_positive"],lineterminator="\n")
        if not path.stat().st_size:
            writer.writeheader()
        for kind in kinds:
            k=("DE","ER").index(kind)
            pp,initial,make_point,_=setup(equations,k,winding)
            zz=[mp.mpf(str(sp.N(x,90))) for x in initial]
            for text in z_values:
                z=mp.mpf(text)
                zz=root_at(pp,z,zz)
                p=make_point(z,zz)
                A=five(*p)
                r=A.endpoint_residues()
                g=[-r[i]-r[i+1] for i in (4,6)]
                rel=[a/(abs(r[i])+abs(r[i+1])) for a,i in zip(g,(4,6))]
                err=max(abs(A.symmetry()))
                margin=min(sign*a for sign,a in zip(SIGNS,r))
                h,d,e=A.h,p[1],p[2]
                X,t=d+p[8],p[10]
                N=(X*(X+t)*((d+2*e+1)*t-e*(4*d+2*e+2*h+1))
                   +e*X*((d+h)*(3*d+h)+e*(3*d+2*h))
                   +t*((d+e)*(d+h)*(d+2*e+h)-e**2))
                coeff=signature_coefficients(A)
                pos=all(min(c)>0 for c in coeff)
                margin_pass=all(signature_margin(c) for c in coeff)
                values=[kind,"extremal-continuation",winding,*p[1:],h,d/h,e/h,*r,*g,*rel,
                        err,margin,int(margin_pass),*( [X,X+t,N] if winding==1 else ["","",""] ),int(pos)]
                row={field:(val if isinstance(val,(str,int)) else mp.nstr(val,82))
                     for field,val in zip([*FIELDS,"bernstein_positive"],values)}
                key=tuple(str(row[x]) for x in key_fields)
                if key not in existing:
                    writer.writerow(row)
                print(kind,text,"relative",*[mp.nstr(a,12) for a in rel],"raw",
                      *[mp.nstr(a,12) for a in g],"skew",mp.nstr(err,4),
                      "endpoint",mp.nstr(margin,4),"signature",int(margin_pass),flush=True)
                if min(h,d,e)>0 and err<mp.mpf("1e-8") and margin>0 and max(map(abs,rel))<mp.mpf("1e-8"):
                    if certified:
                        continue
                    (directory/"discovery.json").write_text(json.dumps(row,indent=2))
                    raise SystemExit("DISCOVERY threshold met; suspend other work and certify this point.")


# Each bound is an integer divided by 2^1024. Multiplication and reciprocal
# round outwards. All four endpoint arithmetic operations are rational.
class Box:
    scale=1<<1024
    def __init__(self,lo,hi=None):
        self.lo=lo
        self.hi=lo if hi is None else hi
    @classmethod
    def from_rational(cls,q):
        q=sp.Rational(q)
        u,v=int(q.p)*cls.scale,int(q.q)
        return cls(u//v,-((-u)//v))
    @classmethod
    def convert(cls,value):
        return value if isinstance(value,cls) else cls(int(value)*cls.scale)
    def __add__(self,q):
        q=self.convert(q)
        return Box(self.lo+q.lo,self.hi+q.hi)
    __radd__=__add__
    def __neg__(self):
        return Box(-self.hi,-self.lo)
    def __sub__(self,q):
        return self+(-self.convert(q))
    def __rsub__(self,q):
        return self.convert(q)+(-self)
    def __mul__(self,q):
        q=self.convert(q)
        vals=[a*b for a in (self.lo,self.hi) for b in (q.lo,q.hi)]
        return Box(min(vals)//self.scale,-((-max(vals))//self.scale))
    __rmul__=__mul__
    def inv(self):
        assert not self.lo<=0<=self.hi
        a=self.scale**2
        return Box(a//self.hi,-((-a)//self.lo))
    def __truediv__(self,q):
        return self*self.convert(q).inv()
    def __rtruediv__(self,q):
        return self.convert(q)*self.inv()
    def __pow__(self,n):
        if n<0:
            return self.inv()**(-n)
        if n==0:
            return self.convert(1)
        if n==1:
            return self
        half=self**(n//2)
        out=half*half
        return out*self if n%2 else out
    def mag(self):
        return max(abs(self.lo),abs(self.hi))


def enclose(equations,text,kind,winding):
    mp.mp.dps=240
    k=("DE","ER").index(kind)
    z=mp.mpf(text)
    pp,initial,make_point,chosen=setup(equations,k,winding)
    zz=root_at(pp,z,[mp.mpf(str(sp.N(q,235))) for q in initial])
    A=sp.Matrix(pp).jacobian(unknown)
    deriv=sp.lambdify((s,*unknown),A.tolist(),cse=True,modules="math")
    eval_P=sp.lambdify((s,*unknown),pp,cse=True,modules="math")
    inverse=mp.matrix(deriv(z,*zz))**-1
    B=[[Box(int(mp.floor(inverse[i,j]*(1<<650)))*(1<<(1024-650))) for j in range(7)] for i in range(7)]
    radius=1<<(1024-490)
    c=[Box(int(mp.floor(q*(1<<650)))*(1<<(1024-650))) for q in zz]
    x=[Box(q.lo-radius,q.hi+radius) for q in c]
    z=Box.from_rational(sp.Rational(text))
    J=deriv(z,*x)
    residual=eval_P(z,*c)
    lipschitz=[]
    for i in range(7):
        row=sum((int(i==j)-sum(B[i][u]*J[u][j] for u in range(7))).mag() for j in range(7))
        correction=sum(B[i][u]*residual[u] for u in range(7)).mag()
        assert row<Box.scale//1000 and correction*Box.scale+radius*row < radius*Box.scale
        lipschitz.append(row)
    for _,_,den in chosen:
        value=sp.lambdify((s,*unknown),den,modules="math")(z,*x)
        Box.convert(value).inv()
    p=make_point(z,x)
    sys=five(*p)
    for idx,pivot in enumerate((2,0,2,2)):
        mat=-C@sys.adapted(0,sys.z[idx],idx).T@C
        Box.convert(mat[pivot,pivot]).inv()
    r=sys.endpoint_residues()
    assert min(q.lo for q in (sys.h,*p[1:3]))>0
    assert all((v*sign).lo>0 for sign,v in zip(SIGNS,r))
    assert all(q.lo>0 for row in signature_coefficients(sys) for q in row)
    idx=6 if k==0 else 4
    raw=-r[idx]-r[idx+1]
    relative=raw/(-r[idx]+r[idx+1])
    bound=250 if winding==1 else 200
    assert raw.lo*100>(bound-1)*Box.scale and raw.hi*100<(bound+1)*Box.scale
    assert relative.lo>0
    print(kind,text,"7 normalized equations enclose a unique root. All 8 signs and 20 Bernstein coefficients verified.")
    digits=10**22
    lo=relative.lo*digits//Box.scale
    hi=-((-relative.hi*digits)//Box.scale)
    print(f"Other raw gap in ({bound-1},{bound+1})/100. Relative gap is in ({lo},{hi})/10^22.")
    print("Contraction norm at most",raw_float(max(lipschitz)))
    if relative.hi*10**8<Box.scale:
        print("Relative discovery threshold certified; the remaining raw gap excludes joint balance in the box.")


def raw_float(n):
    return float(sp.Rational(n,Box.scale))


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode",choices=["trace","enclose","certify-and-record"])
    ap.add_argument("--s",nargs="+",default=[".02",".006",".002",".0007",".00025",".00008"])
    ap.add_argument("--surface",choices=["DE","ER"],default=None)
    ap.add_argument("--winding",choices=[0,1],type=int,default=1)
    ap.add_argument("--directory",type=Path,default=DEFAULT_DATA)
    args=ap.parse_args()
    if args.winding==1:
        _,equations=build()
    else:
        from five_rod_extremal_zero import equations as build_zero
        _,equations=build_zero()
    kinds=[args.surface] if args.surface else (["DE","ER"] if args.winding==1 else ["DE"])
    if args.mode=="trace":
        trace(equations,args.s,args.directory,args.winding,kinds)
    else:
        for kind in kinds:
            for q in args.s:
                enclose(equations,q,kind,args.winding)
            if args.mode=="certify-and-record":
                trace(equations,args.s,args.directory,args.winding,[kind],certified=True)
