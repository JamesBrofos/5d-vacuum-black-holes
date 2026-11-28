"""Explore the signed six-rod system with slopes (2,1,0).

Run with --csv PATH to save the distinct accepted rows. The default reports
counts and extrema without writing a data file.
"""
import argparse
import csv
import itertools
from contextlib import nullcontext

import numpy as np
import sympy as sp
from scipy.optimize import root

from five_rod_system import RodSystem


LENGTHS = [(1,1,1),(.2,.2,.2),(.05,.05,.5),(.01,.01,.2),(.003,.01,1),
           (.001,.03,1),(.02,.003,.2),(.03,.04,.1),(.05,.06,.5),
           (.001,.001,.02),(.002,.002,.001),(.1,.004,2),(.025,.01,4),(.006,.001,.1)]


def bernstein_positive(coefficients, depth=0):
    bound = 1e-12 * max(abs(coefficients))
    if min(coefficients) > bound:
        return True
    if min(coefficients[0], coefficients[-1]) <= bound or depth > 10:
        return False
    rows = [coefficients]
    while len(rows[-1]) > 1:
        rows.append((rows[-1][1:] + rows[-1][:-1])/2)
    return (bernstein_positive(np.array([row[0] for row in rows]), depth+1) and
            bernstein_positive(np.array([row[-1] for row in reversed(rows)]), depth+1))


def all_rod_signs(lengths, residues):
    poles = np.cumsum([0,*lengths])
    for rod, row in enumerate(residues):
        left = poles[max(0,rod-1)] - poles
        right = poles[rod]-poles if 0 < rod < 5 else np.full(5, -1 if rod == 0 else 1)
        coefficients = np.zeros(5)
        for i, residue in enumerate(row):
            term = [residue]
            for j in range(5):
                if i != j:
                    term = np.convolve(term, (left[j],right[j]))
            coefficients += term
        coefficients *= (-1)**(5-rod)*(-1 if rod == 1 else 1)
        if not np.isfinite(coefficients).all() or not bernstein_positive(coefficients/[1,4,6,4,1]):
            return False
    return True


def run(output):
    inputs = sp.symbols("d e g j1 j2 w1 w2 f x k t v z")
    model = RodSystem((2,1,0),inputs[:3],list(zip(inputs[7::2],inputs[8::2])),inputs[3:5],inputs[5:7])

    def compile_rows(expressions):
        evaluate = sp.lambdify(inputs,expressions.tolist(),cse=True,docstring_limit=0)
        return lambda p: np.asarray(evaluate(*p),dtype=float)

    gauge = compile_rows(model.lower_gauges())
    skew = compile_rows(model.symmetry())
    endpoints = compile_rows(model.endpoint_residues())
    spectral = compile_rows(model.diagonal_spectral_residues())
    seen = set()
    points = []
    rng = np.random.default_rng(3061)

    def gaps(p):
        ends = endpoints(p)[4:].reshape(3,2)
        return -np.sum(ends,axis=1)/np.sum(abs(ends),axis=1)

    def accept(p, source):
        if not np.isfinite(p).all():
            return False
        h = 1-p[3]*p[5]-p[4]*p[6]
        if min(h,*p[:3]) <= 0:
            return False
        signed = endpoints(p)
        errors = skew(p)
        if (not np.isfinite(errors).all() or max(abs(errors)) > 1e-8 or
                not np.isfinite(signed).all() or
                min(signed*[-1,-1,1,1,-1,1,-1,1,-1,1]) <= 0):
            return False
        relative = gaps(p)
        if max(abs(relative)) < 1e-8:
            raise RuntimeError(f"Candidate at {source}: {p.tolist()}, residues {signed}, gaps {relative}")
        lower = gauge(p)
        if not np.isfinite(lower).all() or max(abs(lower)) > 1e-7 or not all_rod_signs((h,*p[:3]),spectral(p)):
            return False
        key = tuple(np.round(p,11))
        if key not in seen:
            seen.add(key)
            points.append((p.copy(),relative.copy(),h))
            if output is not None:
                output.writerow([source,*p,h,*signed,*relative,max(abs(errors))])
        return True

    for triple in LENGTHS:
        lengths = np.array(triple)
        static = []
        for index in range(9):
            initial = np.zeros(8)
            initial[[3,5,7]] = lengths*(np.array([-.4,-.3,.2])+rng.normal(0,.3,size=3)*(index>0))
            assemble = lambda x: np.r_[lengths,[0,0],x]
            solution = root(lambda x: gauge(assemble(x)),initial,tol=1e-11)
            if accept(assemble(solution.x),'static') and all(np.linalg.norm(solution.x-x)>1e-8 for x in static):
                static.append(solution.x.copy())
        for start in static:
            for angle in np.linspace(-np.pi/2,np.pi/2,17):
                direction = np.array([np.cos(angle),np.sin(angle)])
                previous, last, target = start.copy(), 0, .1
                for _ in range(80):
                    assemble = lambda x: np.r_[lengths,direction*target,x]
                    solution = root(lambda x: gauge(assemble(x)),previous,tol=2e-11)
                    if not accept(assemble(solution.x),'spin'):
                        target = (last+target)/2
                        if target-last < .0003:
                            break
                        continue
                    previous, last = solution.x.copy(), target
                    if 1-last*direction@previous[:2] < .00015 or last >= 2.5:
                        break
                    target += min(.07,2.5-target)

    for count in (1,2,3):
        for corners in itertools.combinations(range(3),count):
            columns = list(corners)
            ordered = sorted(points,key=lambda pt: max(abs(pt[1][columns])))
            if not ordered:
                continue
            seeds = ordered[:60]+[ordered[i] for i in rng.integers(0,len(ordered),size=min(len(ordered),60))]
            free = list(range(5,13))+list((3,4,2)[:count])
            for p,_,_ in seeds:
                def assemble(x):
                    result = p.copy()
                    result[free] = x
                    return result

                def equations(x):
                    result = assemble(x)
                    return np.r_[gauge(result),gaps(result)[columns]]

                solution = root(equations,p[free],tol=6e-12,options={'maxfev':550})
                accept(assemble(solution.x),'solve'+str(corners))
    print('Distinct signed rows:',len(points),'single-spin rows:',sum(abs(p[4])<1e-12 for p,_,_ in points))
    print('Least maximum absolute relative gap:',min(max(abs(z)) for _,z,_ in points))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--csv')
    args = parser.parse_args()
    with (open(args.csv,'w',newline='') if args.csv else nullcontext()) as stream, np.errstate(all='ignore'):
        run(csv.writer(stream) if stream else None)
