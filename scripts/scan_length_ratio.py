"""Scan C/[λ_D(λ_H+λ_D)] at n = 2, 3, 10. See notes/length-ratio-scan.md."""

import argparse

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.optimize import brentq, root

from explore_n1 import RESIDUE_SIGNS, ROD_LENGTHS
from lens_system import balance, f0, f1, horizon_rod_length, j1, j2, lam_d, moduli_equations, n, w1, w2
from residues import residues


def prepare():
    x, y, p, q = coords = sp.symbols("x y p q")
    i, s = sp.symbols("i s")
    omega = n*s*p + i*x
    potentials = {f0: s*p, f1: lam_d*s*q, w1: omega, w2: y+s*p}
    r = n+j2*(i*x-n*y)
    momentum = j2+n*j1
    scaled_d = i*((1-omega*j1)*(1-j1*(i*x-n*y)) - momentum*s*p - omega*j2*r) + s*(2*n+(n**2-1)*s*q)*r
    equations = sp.Matrix([
        j1-omega*(1-j2*y)-s*(1+n*s*q)*x,
        j2+s*p-(1-omega*j1)*y+s**2*q*x,
        p*scaled_d-momentum+r*i*x,
        q*scaled_d+r,
    ])
    scales = {i: 1/(1+lam_d), s: lam_d/(1+lam_d)}
    for eq, raw, mult in zip(equations, moduli_equations(), (1, 1, lam_d, lam_d**2), strict=True):
        assert sp.cancel((eq*mult-raw.subs(potentials)).subs(scales)) == 0
    ring = {n: 0, lam_d: sp.Rational(9,7), j1: sp.Rational(8,7), w1: sp.Rational(1,2),
            j2: 0, w2: 0, f0: 0, f1: 0}
    assert all(e.subs(ring) == 0 for e in [*moduli_equations(), balance()])
    assert horizon_rod_length().subs(ring) > 0
    signed = [value*RESIDUE_SIGNS[key] for key, value in residues().items()]
    assert all(e.subs(ring) > 0 for e in signed)
    args = (coords, n, j1, j2, i, s)
    eqs = sp.lambdify(args, list(equations), "numpy", cse=True)
    jac = sp.lambdify(args, equations.jacobian(coords), "numpy", cse=True)
    variables = (n, lam_d, j1, j2, f0, f1, w1, w2)
    fields = [horizon_rod_length(), balance(), *signed]
    evaluate = sp.lambdify(variables, fields, "numpy", cse=True)
    high_precision = sp.lambdify(variables, [*moduli_equations(), *fields], "mpmath", cse=True)
    for number in (2, 3, 10):
        t = sp.symbols("t", positive=True)
        static = {n: number, lam_d: (t+number**2)/(t**2-number**2),
                  f1: -number/(t**2-number**2), j1: 0, j2: 0, w1: 0, w2: 0, f0: 0}
        ratio = (balance()/(lam_d*(horizon_rod_length()+lam_d))).subs(static)
        assert sp.cancel(ratio - (1+t-t/(t+number**2))) == 0
        assert sp.limit(ratio, t, number, dir="+") == sp.Rational(number*(number+2), number+1)
    return eqs, jac, evaluate, high_precision


def scan(number, divisions, lengths, eqs, jac, evaluate):
    best = (np.inf, ())
    accepted = 0
    for d in lengths:
        i, s = 1/(1+d), d/(1+d)
        t = (1+np.sqrt(1+4*d*number**2*(1+d)))/(2*d)
        static = (0., 0., 0., -number/(s*(t+number**2)))
        prev = {}
        local = (np.inf, ())
        for a in range(int(1.5*divisions)+1):
            spin1 = a/divisions
            row = {}
            for direction in (1, -1):
                nb = row.get(0)
                for b in range(int(direction<0), divisions+1):
                    k = direction*b
                    spin2 = k/divisions
                    seeds = [v for v in (nb, prev.get(k)) if v is not None]
                    if a == k == 0:
                        seeds = [static]
                    for seed in seeds:
                        args = (number, spin1, spin2, i, s)
                        fit = root(eqs, seed, args=args, jac=jac, tol=2e-11)
                        if not np.all(np.isfinite(fit.x)) or max(abs(fit.fun)) > 2e-10:
                            continue
                        x, y, p, q = fit.x
                        point = (number, d, spin1, spin2, s*p, d*s*q, number*s*p+i*x, y+s*p)
                        if 1-point[6]*spin1-point[7]*spin2 <= 1e-8:
                            continue
                        h, c, *signed = evaluate(*point)
                        if not np.all(np.isfinite((h,c,*signed))) or min(signed) <= 1e-8:
                            continue
                        ratio = c/(d*(h+d))
                        if ratio <= 1e-7:
                            raise RuntimeError(f"Inspect possible balance or sign crossing {point}, ρ={ratio}")
                        row[k] = fit.x
                        accepted += 1
                        if ratio < local[0]:
                            local = ratio, point
                        break
                    nb = row.get(k)
            prev = row
        print(f"n={number}, d={d:g}, min={local[0]:.12g}, spins={local[1][2:4]}", flush=True)
        if local[0] < best[0]:
            best = local
    print(f"n={number}, accepted={accepted}, min={best[0]:.14g}, point={best[1]}", flush=True)
    return best


def first_spin(number, d, v):
    """Paper's admissible branch (53)–(62), evaluated at a signed v."""
    u = -v / mp.sqrt(1+d)
    a = 1-v*v
    t = a*(a+mp.sqrt(a*a+4*d*number**2*(1+d)))/(2*d)
    ernst1 = -number*d/(t+number**2)
    return (number,d,v*mp.sqrt(1+d),0,ernst1*u,ernst1,(number*ernst1-1)*u,ernst1*u)


def boundary_scan(number, eqs, evaluate, lengths):
    """Continue in ω₂−f₀ᴰ at fixed d and small positive λ_H from j₂=0."""
    for d in lengths:
        i, s = 1/(1+d), d/(1+d)
        target = min(1e-5, d/100)
        def discrepancy(v):
            point = first_spin(number,d,v)
            return float(1-point[2]*point[6]-target)
        v = brentq(discrepancy, 0, 1)
        _, _, spin1, _, f, g, w, _ = map(float,first_spin(number,d,v))
        start = ((w-number*f)/i, f/s, g/(d*s), spin1, 0)
        best = (np.inf, ())
        accepted = 0
        for direction in (1,-1):
            seed = start
            magnitudes = np.geomspace(1e-9, 12, 400)
            if direction == 1:
                magnitudes = np.r_[0, magnitudes]
            for y in direction*magnitudes:
                def residual(z):
                    x,p,q,a,b = z
                    return (*eqs((x,y,p,q),number,a,b,i,s),
                            1-(number*s*p+i*x)*a-(s*p+y)*b-target)
                fit = root(residual,seed,tol=2e-11)
                if not np.all(np.isfinite(fit.x)) or max(abs(fit.fun)) > 2e-10:
                    break
                x,p,q,a,b = fit.x
                pt = (number,d,a,b,s*p,d*s*q,number*s*p+i*x,s*p+y)
                h,c,*signed = evaluate(*pt)
                if not np.all(np.isfinite((h,c,*signed))) or min(signed) <= 0 or h <= 0:
                    break
                seed = fit.x
                accepted += 1
                rho = c/(d*(d+h))
                if rho <= 1e-7:
                    raise RuntimeError(f"Inspect possible balanced point {pt}, ρ={rho}")
                if rho < best[0]:
                    best = rho, pt
        print(f"Near extremality n={number} d={d:g} h={target:.3g} "
              f"accepted={accepted} min={best[0]:.12g} spins={best[1][2:4]}", flush=True)

def high_precision_corners(number, high):
    """Use original equations at 160 digits for short and long finite rods."""
    with mp.workdps(160):
        for d in map(mp.mpf, ("1e-8", "1e-24", "1e8", "1e24")):
            if d < 1:
                # The singly spinning starting point has j₁=1.
                base = first_spin(number, d, 1/mp.sqrt(1+d))
                target = 1-base[2]*base[6]
            else:
                target = 1/d
                def length_error(v):
                    pt = first_spin(number, d, v)
                    return 1-pt[2]*pt[6]-target
                v = mp.findroot(length_error, mp.sqrt(mp.mpf(1+number)/(number*d)))
                base = first_spin(number, d, v)
            i, s = 1/(1+d), d/(1+d)
            _,_,a,b,f,g,w,_ = base
            seed = ((w-number*f)/i, f/s, g/(d*s), a, b)
            # Solve off j₂=0 while keeping the positive horizon length fixed.
            y = mp.mpf("0.001")*min(d,1)
            def fields(z):
                x,p,q,a,b = z
                pt = (number,d,a,b,s*p,d*s*q,number*s*p+i*x,s*p+y)
                return high(*pt)
            def residual(*z):
                e1,e2,e3,e4,h,*rest = fields(z)
                return (e1,e2,e3/d,e4/(d*d),h-target)
            point = mp.findroot(residual,seed,tol=mp.mpf("1e-110"),maxsteps=75)
            assert max(map(abs,residual(*point))) < mp.mpf("1e-95")
            _,_,_,_,h,c,*signed = fields(point)
            assert h>0 and min(signed)>0
            rho = c/(d*(h+d))
            if rho <= mp.mpf("1e-7"):
                raise RuntimeError(f"Inspect possible balanced point n={number} d={d} {point} ρ={rho}")
            print("160 digits", "n", number, "d", mp.nstr(d,4), "j₁", mp.nstr(point[3],15),
                  "j₂",mp.nstr(point[4],8),"h",mp.nstr(h,8),"ρ",mp.nstr(rho,35),flush=True)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--divisions", type=int, default=50)
    ap.add_argument("--n", nargs="+", type=int, default=(2,3,10))
    ap.add_argument("--lengths", nargs="+", type=float, default=ROD_LENGTHS)
    ap.add_argument("--boundary", action="store_true")
    ap.add_argument("--corners", action="store_true")
    opt = ap.parse_args()
    eqs, jac, evaluate, high = prepare()
    for number in opt.n:
        if opt.corners:
            high_precision_corners(number, high)
        elif opt.boundary:
            boundary_scan(number, eqs, evaluate, opt.lengths)
        else:
            scan(number, opt.divisions, opt.lengths, eqs, jac, evaluate)


if __name__ == "__main__":
    main()
