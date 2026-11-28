"""Re-evaluate numerical CSV coordinates at 160 bits and summarize both balance surfaces."""

import argparse
import collections
import csv
from math import atan2, comb, pi
from pathlib import Path

from flint import arb, ctx
import numpy as np
import sympy as sp

from five_rod_search import positive_bernstein
from five_rod_surface_map import DEFAULT_DATA, FIELDS, PARAMS, RESIDUES
from five_rod_system import five


def evaluator():
    args = sp.symbols(" ".join(PARAMS))
    S = five(*args)
    exprs = [*S.symmetry(), *S.endpoint_residues(), *S.diagonal_spectral_residues().flat]
    return sp.lambdify(args,exprs,cse=True,modules="math")


def signature(z,diag):
    for k in range(5):
        row = diag[4*k:4*k+4]
        L = [(z[k-1] if k else z[0])-a for a in z]
        R = [-1 if k==0 else 1]*4 if k in (0,4) else [z[k]-a for a in z]
        cc = [arb(0)]*4
        for i,r in enumerate(row):
            terms = [r]
            for v in range(4):
                if v!=i:
                    terms=[a+b for a,b in zip([q*L[v] for q in terms]+[0],
                                              [0]+[q*R[v] for q in terms])]
            cc = [a+b for a,b in zip(cc,terms)]
        sign = (-1)**(4-k)*(-1 if k==1 else 1)
        if not positive_bernstein(np.array([float(a*sign/comb(3,i)) for i,a in enumerate(cc)])):
            return False
    return True


def recheck(path,ev):
    corrected=[]
    tallies=collections.Counter()
    for row in csv.DictReader(path.open()):
        p=[arb(row[f]) for f in PARAMS]
        n=int(row["n"])
        _,d,e,j1,j2,w1,w2,_,x,_,t=p
        h=1-j1*w1-j2*w2
        values=ev(*p)
        skew,r,diag=values[:12],values[12:20],values[20:]
        err=max(map(abs,skew))
        margin=min(q*sg for q,sg in zip(r,(-1,-1,1,1,-1,1,-1,1)))
        if not (min(d,e,h)>0 and err<=arb("1e-8") and margin>0):
            tallies["failed length/symmetry/residue at 160 bits"]+=1
            continue
        raw=[-r[4]-r[5],-r[6]-r[7]]
        rel=[a/(abs(r[i])+abs(r[i+1])) for a,i in zip(raw,(4,6))]
        if min(max(map(abs,raw)),max(map(abs,rel)))<=arb("1e-8"):
            raise RuntimeError(f"DISCOVERY in {path} at {p}: raw {raw}; relative {rel}")
        if max(map(abs,rel))<arb("1e-3"):
            raise RuntimeError(f"NEAR in {path} at {p}: continue before proceeding")
        if not signature([arb(0),h,h+d,h+d+e],diag):
            tallies["failed 1e-12 signature margin at 160 bits"]+=1
            continue
        k=min(range(2),key=lambda i:float(abs(rel[i])))
        kind=("DE","ER")[k] if max(abs(raw[k]),abs(rel[k]))<=arb("1e-8") else "free"
        if kind!=row["kind"]:
            tallies[row["kind"]+" to "+kind]+=1
        row["kind"]=kind
        metrics=[("h",h),("d_h",d/h),("e_h",e/h),*zip(RESIDUES,r),
                 *zip(("B_DE","B_ER","b_DE","b_ER"),[*raw,*rel]),
                 ("symmetry",err),("endpoint_margin",margin)]
        if n==1 and j2==0:
            X=d+x
            N=(X*(X+t)*((d+2*e+1)*t-e*(4*d+2*e+2*h+1))
               +e*X*((d+h)*(3*d+h)+e*(3*d+2*h))
               +t*((d+e)*(d+h)*(d+2*e+h)-e**2))
            metrics.extend([("X",X),("X_plus_t",X+t),("N",N)])
        row.update({key:repr(float(v)) for key,v in metrics})
        corrected.append(row)
    temp=path.with_suffix(".tmp")
    with temp.open("w",newline="") as f:
        out=csv.DictWriter(f,FIELDS,lineterminator="\n")
        out.writeheader()
        out.writerows(corrected)
    temp.replace(path)
    print(path.name,len(corrected),dict(tallies),flush=True)


def summarize(path):
    rows=list(csv.DictReader(path.open()))
    print(path.name,len(rows),dict(collections.Counter(r["kind"] for r in rows)))
    for k,target in (("DE","b_ER"),("ER","b_DE"),("all","b_ER")):
        pool=[r for r in rows if k=="all" or k==r["kind"]]
        if not pool:
            continue
        best=min(pool,key=lambda r:abs(float(r[target])))
        sectors={int((atan2(float(r["j2"]),float(r["j1"]))%(2*pi))*16/(2*pi))
                 for r in pool if float(r["j1"]) or float(r["j2"])}
        print(k,"sectors",len(sectors),*[float(best[q]) for q in
                                          (target,"h","d_h","e_h","j1","j2")])


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode",choices=["recheck","summarize"])
    ap.add_argument("--directory",type=Path,default=DEFAULT_DATA)
    ap.add_argument("--n",nargs="+",type=int,default=list(range(-3,5)))
    args=ap.parse_args()
    ctx.prec=160
    evaluate=evaluator() if args.mode=="recheck" else None
    for n in args.n:
        path=args.directory/f"n{n:+d}.csv"
        if args.mode=="recheck":
            recheck(path,evaluate)
        else:
            summarize(path)
