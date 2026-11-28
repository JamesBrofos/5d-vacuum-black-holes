"""Survey two finite axes separated by the horizon. Recalculate all signs from the matrices."""

import argparse
import csv
import itertools
import warnings
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.optimize import root

from five_rod_search import positive_bernstein
from five_rod_split import SplitSystem


def evaluators(a, b):
    inputs = sp.symbols("d e j1 j2 w1 w2 f0 f1 g0 g1")
    model = SplitSystem(a, b, *inputs)
    def fn(expr):
        ev = sp.lambdify(inputs, expr.tolist(), cse=True, docstring_limit=0)
        return lambda q: np.asarray(ev(*q), dtype=float)
    return [fn(s) for s in (model.lower_gauges(), model.symmetry(),
                            model.endpoint_residues(), model.diagonal_spectral_residues())]


def whole_rods(poles, spectral):
    for rod, row in enumerate(spectral):
        left = poles[max(0, rod-1)] - poles
        right = (poles[rod] - poles) if 0 < rod < 4 else np.full(4, -1 if rod == 0 else 1)
        coeff = np.zeros(4)
        for i, residue in enumerate(row):
            term = np.array([residue])
            for j in range(4):
                if i != j:
                    term = np.convolve(term, (left[j], right[j]))
            coeff += term
        coeff *= (-1)**(4-rod) * (-1 if rod == 2 else 1)
        if not positive_bernstein(coeff / [1, 3, 3, 1]):
            return False
    return True


def gaps(r):
    incident = r[[0, 1, 6, 7]].reshape(2, 2)
    raw = -np.sum(incident, axis=1)
    return raw, raw / np.maximum(np.sum(np.abs(incident), axis=1), 1e-40)


def survey(a, b, writer):
    gauge, skew, res, diag = evaluators(a, b)
    signs = np.array([-1, 1, -1, -1, 1, 1, -1, 1])
    seen = set()
    accepted = []

    def accept(q, source):
        if not np.all(np.isfinite(q)):
            return
        d, e, j1, j2, w1, w2 = q[:6]
        h = 1-w1*j1-w2*j2
        if min(d,e,h) <= 0:
            return
        r = res(q)
        err = np.max(np.abs(skew(q)))
        if not np.isfinite(err) or err > 1e-8 or not np.all(np.isfinite(r) & (r * signs > 0)):
            return
        raw, rel = gaps(r)
        if max(abs(rel)) <= 1e-8:
            print("DISCOVERY",a,b,q,r,err,raw,rel,flush=True)
            raise SystemExit(2)
        if max(abs(rel)) < 1e-3 and source != "near-continuation":
            # Follow a near point immediately with both spins free at fixed d,e.
            def all_eq(x):
                p = np.r_[q[:2], x]
                return np.r_[gauge(p), gaps(res(p))[1]]
            s = root(all_eq, q[2:], tol=1e-12)
            accept(np.r_[q[:2],s.x], "near-continuation")
        if not whole_rods(np.cumsum([0,d,h,e]), diag(q)):
            return
        key = tuple(np.round(q,10))
        if key not in seen:
            seen.add(key)
            writer.writerow([a,b,source,*q,*r,*raw,*rel,err])
            accepted.append((q.copy(),rel.copy()))
        return r

    for d,e in ((.05,.05),(.12,.9),(.9,.12),(.45,.45),(1.,1.),(.5,3.),(3.,.5),(3.,3.)):
        base = np.array([0.,0.,0.,-a*d/(1+a*a),0.,-b*e/(1+b*b)])
        static = []
        for f,g in itertools.product((-1.,0.,1.),repeat=2):
            seed = base + [0,0,0,f*d,0,g*e]
            fix = [d,e,0.,0.]
            sol = root(lambda x: gauge([*fix,*x]), seed,tol=1e-11)
            q = np.r_[fix,sol.x]
            if accept(q,"static") is not None and all(np.linalg.norm(sol.x-s)>1e-7 for s in static):
                static.append(sol.x.copy())
        for s in static:
            for theta in np.arange(8)*np.pi/4:
                last=s
                for radius in (.18,.42,.68,.90,1.12):
                    fix = [d,e,* (radius * np.array([np.cos(theta),np.sin(theta)]))]
                    sol=root(lambda x: gauge([*fix,*x]), last, tol=1e-11)
                    q=np.r_[fix,sol.x]
                    if accept(q,"spin") is None:
                        break
                    last=sol.x
    # For each corner bracketed along fixed-length spin rays or close to zero,
    # solve that corner and all six gauges, keeping the spin direction fixed.
    for which in range(2):
        selected=sorted(accepted,key=lambda p:abs(p[1][which]))[:18]
        for q,_ in selected:
            radius=np.linalg.norm(q[2:4])
            if radius < 1e-14:
                continue
            direction=q[2:4]/radius
            def point(x):
                return np.r_[q[:2],x[0]*direction,x[1:]]
            def eq(x):
                p=point(x)
                return np.r_[gauge(p),gaps(res(p))[1][which]]
            sol=root(eq,np.r_[radius,q[4:]],tol=1e-11)
            accept(point(sol.x), "LD-solve" if which==0 else "ER-solve")
    for inner in (True,False):
        # D collapse leaves the ring precisely when b=0. E collapse requires a=0.
        if (b if inner else a) != 0:
            continue
        states = [np.array([8/7,.5,0.,0.,0.,0.,0.]) if inner
                  else np.array([8/7,0.,.5,0.,0.,0.,0.])]
        for eps in (.001,.003,.01,.03,.07,.15,.3,.6,1.):
            which=1 if inner else 0
            def point(x):
                return np.r_[[eps,9/7,x[0],0.] if inner else [9/7,eps,0.,x[0]],x[1:]]
            def eq(x):
                p=point(x)
                return np.r_[gauge(p),gaps(res(p))[1][which]]
            for seed in states:
                sol=root(eq,seed,tol=1e-12)
                p=point(sol.x)
                if accept(p,"ring-ER" if inner else "ring-LD") is not None:
                    states=[sol.x]
                    break
            else:
                break
    print("split", a, b,len(accepted),"accepted;", [
        min((abs(rel[1-i]) for _,rel in accepted if abs(rel[i])<1e-8), default=None)
        for i in range(2)],flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out",type=Path)
    args=parser.parse_args()
    with args.out.open("w") as stream, np.errstate(all="ignore"), warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)
        writer=csv.writer(stream)
        writer.writerow("a b source d e j1 j2 w1 w2 f0D f1D f0E f1E rLp rDm rDp rHm rHp rEm rEp rRm B_LD B_ER b_LD b_ER symmetry".split())
        for pair in [(0,0),(0,1),(1,0),(1,1),(1,-1),(1,2),(-2,2)]:
            survey(*pair,writer)
