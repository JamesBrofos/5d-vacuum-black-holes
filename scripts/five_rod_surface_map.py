"""Map the two five-rod balance surfaces, retaining every distinct accepted sample.

Run from the repository root. Each requested winding writes its own CSV file.
All acceptance and stop tests use the matrix system of five_rod_system.py.
"""

import argparse
import csv
import ctypes
import hashlib
import inspect
import json
import itertools
from pathlib import Path
import subprocess
import tempfile
import warnings

import numpy as np
import sympy as sp
from scipy.optimize import brentq, least_squares, minimize, root
from scipy.stats import qmc

from five_rod_search import SIGNS, TOL, corner, full_signature
from five_rod_system import five

HERE = Path(__file__).resolve().parent
DEFAULT_DATA = HERE.parent / "data" / "five-rod-surfaces"
PARAMS = "n d e j1 j2 w1 w2 f0D f1D f0E f1E".split()
RESIDUES = "rLp rHm rHp rDm rDp rEm rEp rRm".split()
FIELDS = ["kind", "source", *PARAMS, "h", "d_h", "e_h", *RESIDUES,
          "B_DE", "B_ER", "b_DE", "b_ER", "symmetry", "endpoint_margin",
          "signature", "X", "X_plus_t", "N"]


def emit_kernels(path):
    """Generate compiled evaluators from the established symbolic matrix system."""
    args = sp.symbols(" ".join(PARAMS))
    system = five(*args)
    exprs = {"gaps_gauges": [*system.lower_gauges(), *system.endpoint_residues()],
             "symmetry": system.symmetry(), "spectral": system.diagonal_spectral_residues().flat}
    source = ["#include <math.h>"]
    for name, expressions in exprs.items():
        source.append(f"void {name}(const double *p, double *out) {{")
        source.extend(f"  const double {a} = p[{i}];" for i, a in enumerate(args))
        aux, reduced = sp.cse(list(expressions))
        source.extend(f"  const double {a} = {sp.ccode(b)};" for a, b in aux)
        source.extend(f"  out[{i}] = {sp.ccode(b)};" for i, b in enumerate(reduced))
        source.append("}")
    with tempfile.TemporaryDirectory(dir=path.parent) as work:
        c = Path(work) / "five.c"
        c.write_text("\n".join(source))
        lib = c.with_suffix(".so")
        subprocess.run(["cc", "-O2", "-ffp-contract=off", "-fPIC", "-shared", str(c),
                        "-o", str(lib)], check=True)
        lib.replace(path)


class Matrices:
    def __init__(self):
        cache = HERE / "__pycache__"
        cache.mkdir(exist_ok=True)
        digest = hashlib.sha256((HERE / "five_rod_system.py").read_bytes()
                                + inspect.getsource(emit_kernels).encode()).hexdigest()[:12]
        path = cache / f"surface-matrices-{digest}.so"
        if not path.exists():
            emit_kernels(path)
        self.dll = ctypes.CDLL(str(path))
        for name in ("gaps_gauges", "symmetry", "spectral"):
            fn = getattr(self.dll, name)
            fn.argtypes = (ctypes.c_void_p, ctypes.c_void_p)
            fn.restype = None

    def evaluate(self, name, p, size):
        p = np.ascontiguousarray(p, dtype="d")
        out = np.empty(size)
        getattr(self.dll, name)(p.ctypes.data, out.ctypes.data)
        return out

    def gauges_residues(self, p):
        vals = self.evaluate("gaps_gauges", p, 14)
        return vals[:6], vals[6:]

    def symmetry(self, p):
        return self.evaluate("symmetry", p, 12)

    def spectral(self, *p):
        return self.evaluate("spectral", p, 20).reshape(5, 4)


def horizon(p):
    return 1 - p[3]*p[5] - p[4]*p[6]


def slice_values(p, h):
    if p[0] != 1 or p[4] != 0:
        return ["", "", ""]
    d, e, x, t = p[1], p[2], p[1] + p[8], p[10]
    N = (x*(x+t)*((d+2*e+1)*t-e*(4*d+2*e+2*h+1))
         + e*x*((d+h)*(3*d+h)+e*(3*d+2*h))
         + t*((d+e)*(d+h)*(d+2*e+h)-e**2))
    return [x, x+t, N]


def encode(p):
    return tuple(f"{float(v):.10g}" if v else "0" for v in p)


class Store:
    def __init__(self, directory, n, matrices, resume):
        self.directory = directory
        directory.mkdir(parents=True, exist_ok=True)
        self.matrices = matrices
        self.counts = {}
        self.seen = set()
        self.near = []
        self.handling_near = False
        self.best = {}
        self.table = {k: [] for k in ("DE", "ER", "free")}
        path = directory / f"n{n:+d}.csv"
        if path.exists() and not resume:
            raise FileExistsError(f"{path} exists; use a fresh directory or --resume")
        if path.exists():
            with path.open(newline="") as f:
                for row in csv.DictReader(f):
                    p = np.array([float(row[k]) for k in PARAMS])
                    self.remember(p, row["kind"], float(row["b_DE"]), float(row["b_ER"]))
        self.file = path.open("a", newline="", buffering=1)
        self.writer = csv.writer(self.file, lineterminator="\n")
        if not path.stat().st_size:
            self.writer.writerow(FIELDS)

    def remember(self, p, kind, b0, b1):
        self.seen.add(encode(p))
        self.table[kind].append(p.copy())
        if kind in ("DE", "ER"):
            other = abs(b1 if kind == "DE" else b0)
            if kind not in self.best or other < self.best[kind][0]:
                self.best[kind] = (float(other), p.copy())

    def add(self, p, source):
        if (self.directory / "discovery.json").exists():
            raise SystemExit("Discovery marker present")
        p = np.array(p, dtype=float)
        if not np.all(np.isfinite(p)):
            return None
        h = horizon(p)
        if min(h, p[1], p[2]) <= 0:
            return None
        err = np.max(np.abs(self.matrices.symmetry(p)))
        if not np.isfinite(err) or err > TOL:
            return None
        _, r = self.matrices.gauges_residues(p)
        margin = float(np.min(SIGNS*r))
        if not np.isfinite(r).all() or margin <= 0:
            return None
        raw, rel = corner(r)
        if min(max(abs(raw)), max(abs(rel))) <= TOL:
            record = dict(source=source, parameters=p.tolist(), residues=r.tolist(),
                          raw=raw.tolist(), relative=rel.tolist(), symmetry=float(err))
            marker = self.directory / "discovery.json"
            marker.write_text(json.dumps(record, indent=2))
            raise SystemExit(f"DISCOVERY {record}")
        key = encode(p)
        if max(abs(rel)) < 1e-3 and key not in self.seen:
            self.near.append(p.copy())
            print(f"NEAR {source} {p.tolist()} {rel.tolist()}", flush=True)
            with (self.directory / f"near-n{int(p[0]):+d}.csv").open("a", newline="") as near:
                csv.writer(near).writerow([source, *p, *raw, *rel, err])
            if not self.handling_near:
                self.handling_near = True
                try:
                    refine_near(self, p)
                finally:
                    self.handling_near = False
        if not full_signature(p, self.matrices.spectral):
            return None
        index = int(np.argmin(np.abs(rel)))
        kind = ("DE", "ER")[index] if max(abs(raw[index]), abs(rel[index])) <= TOL else "free"
        if key not in self.seen:
            self.remember(p, kind, *rel)
            self.writer.writerow([kind, source, int(p[0]), *p[1:], h, p[1]/h, p[2]/h,
                                  *r, *raw, *rel, err, margin, 1, *slice_values(p, h)])
            self.counts[(kind, source)] = self.counts.get((kind, source), 0) + 1
        return p, kind, rel


def bounded(values):
    return np.nan_to_num(values, nan=1e12, posinf=1e12, neginf=-1e12)


def unit(theta):
    pair = np.array([np.cos(theta), np.sin(theta)])
    pair[abs(pair) < 1e-14] = 0.0
    return pair


def ring_surface(store):
    """Continue the certified rotating point, keeping d,e,j2 fixed per solve."""
    m = store.matrices
    anchor = np.array([1, .01, 9/7, 1.1524516420131486, 0., .5070161367015284,
                       .00029765429712328017, .005014799172465528, -.009989709862564398,
                       -.004717144875342248, .009490644681439409])
    assert store.add(anchor, "rotating-certificate")[1] == "ER"

    def solve(d, e, j2, old, source="ring-continuation"):
        def point(q):
            return np.array([1, d, e, q[0], j2, *q[1:]])
        def equations(q):
            p = point(q)
            gauge, r = m.gauges_residues(p)
            return bounded(np.r_[gauge, -(r[6]+r[7])])
        q = old[[3, 5, 6, 7, 8, 9, 10]].copy()
        q[[3, 4]] *= d/old[1]
        q[[5, 6]] *= e/old[2]
        sol = root(equations, q, tol=1e-11, options={"maxfev": 180})
        hit = store.add(point(sol.x), source)
        return hit[0] if hit and hit[1] == "ER" else None

    for direction in (-1, 1):
        previous_e = anchor
        for e in ([9/7, 1., .65, .4, .25, .16, .1, .065, .04, .025, .016, .01, .006]
                  if direction == -1 else [1.6, 2., 3., 4.5, 7., 11., 17., 26., 40.,
                                           63., 100., 160., 250., 400., 630., 1000.]):
            seed = solve(.01, e, 0., previous_e)
            if seed is None:
                break
            previous_e = seed
            for factor in (.55, 1.5):
                last_d = seed
                for i in range(1, 22):
                    d = .01 * factor**i
                    if d < 1e-5 or d > 1200:
                        break
                    solved = solve(d, e, 0., last_d)
                    if solved is None:
                        break
                    last_d = solved
                    if i % 2:
                        continue
                    for sign in (-1., 1.):
                        last_spin = solved
                        for j2 in sign*np.array([.025, .06, .11, .17, .25, .35, .50, .75]):
                            s = solve(d, e, j2, last_spin)
                            if s is None:
                                break
                            last_spin = s


def ring_neighbours(store):
    anchor = next(p for p in store.table["ER"] if abs(p[1]-.01)<1e-14
                  and abs(p[2]-9/7)<1e-14 and p[4] == 0)
    for j1 in (1.145, 1.16, 1.17, 1.185, 1.2, 1.24):
        fixed = [1, .01, 9/7, j1, 0.]
        sol = root(lambda x: bounded(store.matrices.gauges_residues([*fixed, *x])[0]),
                   anchor[5:], tol=1e-12)
        store.add([*fixed, *sol.x], "ring-fixed-spin")


def exact_static(store, n):
    if n >= 2:
        for t in (.5, n-1., n-.75):
            e = t/(n*(n-1)-t*t)
            d = t*e
            p = [n, d, e, 0, 0, 0, 0, 0, -d/n, 0, 0]
            assert store.add(p, "static-family")
    if n == 3:
        T = brentq(lambda T: np.polyval([225, 1140, 2124, 2196, 454, -4, -52, -4, 1], T),
                   .112, .120, xtol=1e-16)
        d = (15*T**4+30*T**3+42*T*T+2*T-1)/(16*T*T*(T-2))
        f = -(21*T**4+38*T**3+44*T*T+2*T-1)/(48*T*T*(T-2))
        assert store.add([n, d, 1/8, 0, 0, 0, 0, 0, f, 0, T/8],
                         "static-certificate")[1] == "DE"


def static_polynomials(n):
    """Eliminate the outer flux from the two exact static gauges at fixed winding."""
    d, e, u, v = sp.symbols("d e u v")
    z = sp.S.Zero
    gauges = five(n, d, e, z, z, z, z, z, d*u, z, e*v).lower_gauges()
    A, B = (sp.fraction(sp.cancel(gauges[i]))[0] for i in (3, 5))
    factors = [p for p, _ in sp.factor_list(sp.resultant(A, B, v))[1] if p.has(u)]
    get_u = [sp.lambdify((d, e), sp.Poly(p, u).all_coeffs(), cse=True) for p in factors]
    get_v = [sp.lambdify((d, e, u), sp.Poly(p, v).all_coeffs(), cse=True) for p in (A, B)]
    return get_u, get_v


def real_roots(coeff):
    roots = np.roots(np.trim_zeros(np.asarray(coeff, dtype=float), "f"))
    return [float(z.real) for z in roots if abs(z.imag) < 1e-6*(1+abs(z.real))]


def static_solutions(store, n, a, b, poly):
    get_u, get_v = poly
    out = []
    guesses = []
    for polynomial in get_u:
        for u in real_roots(polynomial(a, b)):
            for recover_v in get_v:
                guesses.extend((u, v) for v in real_roots(recover_v(a, b, u)))
    # At badly scaled roots a numerical resultant can lose digits.
    guesses.extend([(0., 0.), (-n/(1+n*n), -(n-1)/(1+(n-1)**2)),
                    (-1/n if n else 0., 0.)])
    tried = set()

    def point(uv):
        return [n, a, b, 0., 0., 0., 0., 0., a*uv[0], 0., b*uv[1]]

    def fun(uv):
        return bounded(store.matrices.gauges_residues(point(uv))[0][[3, 5]])

    for guess in guesses:
        guess_key = tuple(np.round(guess, 7))
        if guess_key in tried:
            continue
        tried.add(guess_key)
        sol = root(fun, guess, tol=1e-12, options={"maxfev": 65})
        hit = store.add(point(sol.x), "static-resultant")
        if hit and not any(np.max(abs(q - hit[0])) < 1e-9*(1+max(abs(q))) for q in out):
            out.append(hit[0])
    return out


def chart(p):
    # (log(d/h),log(e/h),j1,j2,omega1,omega2, scaled D and E jumps).
    h = horizon(p)
    d, e = p[1:3]
    return np.array([np.log(d/h), np.log(e/h), *p[3:7], p[7]*(1+d)/d,
                     p[8]/d, p[9]*(1+e)/e, p[10]/e])


def unchart(n, x):
    j1, j2, w1, w2, s, f, v, g = x[2:]
    h = 1-j1*w1-j2*w2
    d, e = h*np.exp(np.clip(x[:2], -25, 25))
    return np.array([n,d,e,j1,j2,w1,w2,d*s/(1+d),d*f,e*v/(1+e),e*g])


def gaps_and_gauges(m, p, surface=None):
    gauge, r = m.gauges_residues(p)
    if surface is None:
        return bounded(gauge)
    j = 4 if surface == "DE" else 6
    gap = -(r[j]+r[j+1])/(1+abs(r[j])+abs(r[j+1]))
    return bounded(np.r_[gauge, gap])


def improve(m, n, x, surface, variable, fixed=None):
    """Hold three controls or both lengths and spins fixed; solve the remaining equations."""
    base = x.copy()
    if fixed:
        for i, v in fixed.items():
            base[i] = v
    indices = list(range(4, 10)) if variable is None else [variable, *range(4, 10)]
    indices = np.array(indices)
    def point(q):
        z = base.copy()
        z[indices] = q
        return unchart(n, z)
    def fun(q):
        return gaps_and_gauges(m, point(q), surface)
    q0 = base[indices]
    sol = root(fun, q0, tol=5e-12, options={"maxfev": 130, "factor": 6})
    return point(sol.x)


def sample_free(store, n, power):
    m = store.matrices
    poly = static_polynomials(n)
    sobol = qmc.Sobol(4, scramble=True, seed=20261128+n).random_base2(power)
    # Each logarithmic face, both single-rod collapses, double collapse,
    # and each ordering of scales is supplemented by explicit end points.
    edges = [(a, b) for a in (-3, 0, 3) for b in (-3, 0, 3)]
    edges += [(-3, -1.5), (-1.5, -3), (3, 1.5), (1.5, 3)]
    controls = [(10**(6*u-3), 10**(6*v-3), 2*np.pi*ang, rad)
                for u,v,ang,rad in sobol]
    controls += [(10**a, 10**b, np.pi*k/4, .35+.1*(k%3))
                 for k,(a,b) in enumerate(edges)]
    if n == 1:
        controls += [(10**(6*u-3), 10**(6*v-3), np.pi*(k%2), rad)
                     for k,(u,v,_,rad) in enumerate(sobol[:32])]
    for i, (a,b,ang,rad) in enumerate(controls):
        if (store.directory/"discovery.json").exists():
            raise SystemExit("Discovery marker present")
        seeds = static_solutions(store, n, a, b, poly)
        for seed in seeds:
            start = chart(seed)
            ray = unit(ang)
            previous = start.copy()
            accepted = [(seed, corner(m.gauges_residues(seed)[1])[1])]
            for amplitude in (.13, .32+.16*rad, .62+.2*rad, .85+.32*rad, 1.24+.55*rad):
                j = amplitude*ray
                v = improve(m, n, previous, None, None, {2:j[0], 3:j[1]})
                hit = store.add(v, "sobol-spin")
                if hit is None:
                    break
                previous = chart(hit[0])
                accepted.append((hit[0], hit[2]))
            # Keep the gauge root and let one physical control vary to hit the chosen corner.
            for k, surface in enumerate(("DE", "ER")):
                ordered = sorted(accepted, key=lambda row: abs(row[1][k]))
                for count, (p, _) in enumerate(ordered[:2]):
                    x = chart(p)
                    indices = ([0,1,2,3] if count == 0 else [2,3])
                    for variable in indices:
                        v = improve(m, n, x, surface, variable)
                        store.add(v, "sobol-projection")
        if i and i % 32 == 0:
            print(f"n={n} Sobol controls {i}/{len(controls)}; "
                  f"surface minima {[(k,v[0]) for k,v in store.best.items()]}", flush=True)


def refine_near(store, p):
    """Release two more controls, project to joint balance, and follow both nearby surfaces."""
    x = chart(p)
    n = int(p[0])
    for pair in itertools.combinations(range(4), 2):
        idx = [*pair, *range(4, 10)]
        def point(q):
            z = x.copy()
            z[idx] = q
            return unchart(n, z)
        def fun(q):
            z = point(q)
            gauge, r = store.matrices.gauges_residues(z)
            return bounded(np.r_[gauge, corner(r)[1]])
        sol = root(fun, x[idx], tol=1e-12, options={"maxfev":400, "factor":1})
        store.add(point(sol.x), "near-joint-corrector")
    for surface in ("DE", "ER"):
        for step in (-.05, -.01, .01, .05):
            for i in (0, 1):
                for j in (2, 3):
                    v = improve(store.matrices, n, x, surface, j, {i:x[i]+step})
                    store.add(v, "near-surface-continuation")


def feature(x):
    return np.array([x[0], x[1], 1.8*np.arctan(x[2]), 1.8*np.arctan(x[3])])


def ray_surface(m, n, old, la, lb, angle, surface):
    ray = unit(angle)
    base = chart(old)
    base[:2] = [la,lb]
    q0 = np.r_[np.dot(base[2:4], ray), base[4:]]
    if abs(q0[0]) < 1e-3:
        q0[0] = .45
    def point(q):
        return unchart(n, np.r_[base[:2], ray*q[0], q[1:]])
    def fun(q):
        return gaps_and_gauges(m, point(q), surface)
    sol = root(fun, q0, tol=5e-12, options={"maxfev":160, "factor":4})
    return point(sol.x)


def surface_walk(store, n, power):
    """Project from existing sheets at log-uniform positive-length and spin-angle targets."""
    rng = np.random.default_rng(2700+n)
    sobol = qmc.Sobol(4, scramble=True, seed=28112026+n).random_base2(power)
    for surface in ("DE", "ER"):
        if not store.table[surface]:
            continue
        entries = list(store.table[surface])
        for step,(u,v,t,k) in enumerate(sobol):
            targets = np.array([(6*u-3)*np.log(10), (6*v-3)*np.log(10)])
            theta = 2*np.pi*t
            if n == 1 and step%8 == 0:
                theta = np.pi*(step%16 == 0)
            ft = [feature(chart(p)) for p in entries]
            query = np.r_[targets,1.8*np.arctan(unit(theta))]
            nearest = np.argsort(np.linalg.norm(np.asarray(ft)-query, axis=1))[:3]
            for ii in nearest:
                old = entries[ii]
                p = ray_surface(store.matrices, n, old, *targets, theta, surface)
                hit = store.add(p,"surface-sobol")
                if hit and hit[1] == surface:
                    entries.append(hit[0]); break
            # Vary three independent controls locally to stay on compact or folded sheets.
            old = entries[rng.integers(len(entries))]
            x = chart(old)
            q = x.copy()
            q[:2] += rng.normal(0, .65, 2)
            q[2:4] += rng.normal(0, .23, 2)
            q[:2] = np.clip(q[:2], -3*np.log(10),3*np.log(10))
            var = int(4*k)
            q[var] = x[var]
            p = improve(store.matrices, n, q, surface, var)
            hit = store.add(p, "surface-walk")
            if hit and hit[1] == surface:
                entries.append(hit[0])


def select_seeds(rows, m, target, count):
    selected = []
    features = []
    k = 0 if target == "DE" else 1
    ordered = sorted(rows, key=lambda p: abs(corner(m.gauges_residues(p)[1])[1][k]))
    for p in ordered:
        x = feature(chart(p))
        if all(np.linalg.norm(x-f)>.55 for f in features):
            selected.append(p)
            features.append(x)
        if len(selected) >= count:
            break
    return selected


def optimize_gap(store, n, starts):
    """Minimize a relative gap locally with gauges, endpoint signs and the chosen surface."""
    m = store.matrices
    bound = 3*np.log(10)
    for surface, target in (("DE","ER"), ("ER","DE"), (None,"ER"), (None,"DE")):
        pool = store.table[surface] if surface else store.table["free"]
        seeds = [(p, False) for p in select_seeds(pool,m,target,starts)]
        if n == 1:
            seeds += [(p, True) for p in select_seeds([v for v in pool if v[4]==0],m,target,4)]
        for p, slice_only in seeds:
            x0 = chart(p)
            if max(abs(x0[:2])) > bound+.0001:
                continue
            bounds = [(-bound,bound),(-bound,bound),(-80,80),(-80,80),
                      (-20,20),(-20,20),*[(None,None)]*4]
            if slice_only:
                bounds[3] = (0.,0.)
            kk = 0 if target == "DE" else 1
            equal_k = 0 if surface == "DE" else 1
            def values(x):
                p = unchart(n, x)
                gauge,r = m.gauges_residues(p)
                relative = corner(r)[1]
                return (bounded(gauge/(1+np.repeat(abs(r[[1,3,5]]),2))),
                        bounded(relative),bounded(SIGNS*r/(1+abs(r))),horizon(p))
            def eq(x):
                g,b,_,_ = values(x)
                return np.r_[g,b[equal_k]] if surface else g
            def objective(x):
                return values(x)[1][kk]**2
            def inequalities(x):
                _,_,r,h = values(x)
                return np.r_[r-1e-10,h-1e-7]
            source = ("minimum-on-"+surface if surface else "free-minimum-"+target)
            def callback(x):
                store.add(unchart(n, x), source)
            sol = minimize(objective,x0,method="SLSQP",bounds=bounds,callback=callback,
                           constraints=[{"type":"eq","fun":eq},{"type":"ineq","fun":inequalities}],
                           options={"ftol":3e-13,"maxiter":100})
            callback(sol.x)
            if surface:
                for var in range(4):
                    if slice_only and var == 3:
                        continue
                    store.add(improve(m,n,sol.x,surface,var),source+"-correction")
            else:
                pnew = improve(m,n,sol.x,None,None)
                hit = store.add(pnew,source+"-correction")
                if hit:
                    for var in range(4):
                        if slice_only and var == 3:
                            continue
                        store.add(improve(m,n,chart(pnew),target,var),"minimum-projection")
        print(f"n={n} {surface or 'free'} minimize {target}: "
              f"{[(k,v[0]) for k,v in store.best.items()]}", flush=True)


def independent_starts(store,n,power):
    """Search disconnected real sheets from Sobol guesses for spins and all six fields."""
    sobol = qmc.Sobol(11, scramble=True, seed=19012027+n).random_base2(power)
    m = store.matrices
    for i,u in enumerate(sobol):
        a,b = 10**(6*u[:2]-3)
        ray = unit(2*np.pi*u[2])
        if n == 1 and i%8 == 0:
            ray = np.array([(-1.)**(i//8),0.])
        rad = .05+(1.6 if i%5 else 1.6*np.sqrt(1+b))*u[3]
        spin = ray*rad
        w = (1-u[4])/rad*ray+(2*u[5]-1)*ray[::-1]*[-1,1]
        x = np.r_[np.log([a,b]),spin,w,2*u[6]-1,
                  -n/(1+n*n)+2*u[7]-1,2*u[8]-1,-(n-1)/(1+(n-1)**2)+2*u[9]-1]
        choices = [None,"DE","ER"]
        for k,surface in enumerate(choices):
            var = (i+k)%4 if surface else None
            p = improve(m,n,x,surface,var)
            hit = store.add(p,"independent-sobol")
            if hit and not surface and u[10] < .5:
                # A converged off-static sheet offers a second seed for each equality.
                for j,target in enumerate(("DE","ER")):
                    store.add(improve(m,n,chart(p),target,(i+j)%4),"independent-projection")


def collapse_paths(store,n):
    """Trace all four certified one-rod deletion controls and three double-collapse ratios."""
    m = store.matrices
    for name,wind,length,j1,j2,w1,w2,f0,f1 in (
        ("ring",0,9/7,8/7,0.,.5,0.,0.,0.),("static",1,1.,0.,0.,0.,0.,0.,-1/3)):
        for inner in (True,False):
            if n != wind+int(inner):
                continue
            previous = np.array([w1,w2,0.,-1.,f0,f1] if inner else [w1,w2,f0,f1,0.,0.])
            scl = [2,3] if inner else [4,5]
            source = "collapse-"+("D-" if inner else "E-")+name
            for eps in (.03,.01,.003,.001,.0003,.0001,.00003,.00001):
                fixed = [n,eps if inner else length,length if inner else eps,j1,j2]
                def point(q):
                    v = q.copy()
                    v[scl] *= eps
                    return np.r_[fixed,v]
                guesses = [previous.copy()]
                for slope in (-1.,-.5,0.,.5,1.):
                    q = previous.copy()
                    q[scl] = [0.,slope]
                    guesses.append(q)
                for guess in guesses:
                    sol = root(lambda q: bounded(m.gauges_residues(point(q))[0]),
                               guess,tol=5e-12, options={"maxfev":160})
                    hit = store.add(point(sol.x),source)
                    if not hit:
                        sol = least_squares(lambda q:bounded(m.symmetry(point(q))),guess,
                                            max_nfev=120,gtol=1e-13,xtol=1e-13,ftol=1e-13)
                        hit = store.add(point(sol.x),source)
                    if hit:
                        previous = sol.x
                        break
    j1,j2,w1,w2 = 9/35.,-16/35.,1/3.,-.5
    for aa,bb in ((1,1),(2,1),(1,2)):
        previous = np.array([w1,w2,0.,-n/(1+n*n),0.,-(n-1)/(1+(n-1)**2)])
        for eps in (.1,.04,.015,.006,.0025,.001):
            d,e = eps**aa,eps**bb
            fixed = [n,d,e,j1,j2]
            def point(q):
                return np.r_[fixed,q*np.array([1,1,d,d,e,e])]
            sol=root(lambda q:bounded(m.gauges_residues(point(q))[0]),previous,
                     tol=5e-12,options={"maxfev":170})
            hit=store.add(point(sol.x),f"double-collapse-{aa}-{bb}")
            if not hit:
                sol=least_squares(lambda q:bounded(m.symmetry(point(q))),previous,
                                  max_nfev=160,gtol=1e-13,xtol=1e-13,ftol=1e-13)
                hit=store.add(point(sol.x),f"double-collapse-{aa}-{bb}")
            if hit:
                previous=sol.x


def horizon_coordinates(p):
    j=p[3:5]
    r=np.linalg.norm(j)
    ray=j/r
    q=chart(p)
    return np.r_[q[:2],np.arctan2(ray[1],ray[0]),r,np.dot(p[5:7],[-ray[1],ray[0]]),q[6:]]


def from_horizon(n,h,y):
    la,lb,phi,r,wperp,u,f,v,g=y
    a,b=np.exp(np.clip([la,lb],-25,25))
    d,e=h*a,h*b
    ray=unit(phi)
    spin=r*ray
    w=(1-h)/r*ray+wperp*np.array([-ray[1],ray[0]])
    return np.r_[n,d,e,spin,w,d*u/(1+d),d*f,e*v/(1+e),e*g]


def horizon_project(m,n,h,y,surface,pivot):
    idx=([pivot] if surface else [])+list(range(3,9))
    def point(q):
        z=y.copy(); z[idx]=q
        return from_horizon(n,h,z)
    sol=root(lambda q:gaps_and_gauges(m,point(q),surface),y[idx],tol=5e-12,
             options={"maxfev":160,"factor":2})
    return point(sol.x)


def horizon_scan(store,n,starts):
    """Continue at controlled h, independently of loss of precision in 1 - omega.j."""
    m=store.matrices
    for surface in ("DE","ER",None):
        other="DE" if surface=="ER" else "ER"
        k=0 if other=="DE" else 1
        pool=[p for p in store.table[surface or "free"] if np.linalg.norm(p[3:5])>.15]
        seeds=select_seeds(pool,m,other,starts)
        for seed in seeds:
            old=seed
            for _ in range(18):
                h=.64*horizon(old)
                if h<5e-7:
                    break
                y=horizon_coordinates(old)
                variants=[]
                for pivot in ((0,1,2) if surface else (None,)):
                    p=horizon_project(m,n,h,y,surface,pivot)
                    hit=store.add(p,"horizon-continuation")
                    if hit and (not surface or hit[1]==surface):
                        variants.append((abs(hit[2][k]),p))
                if not variants:
                    break
                _,old=min(variants,key=lambda x:x[0])
                y=horizon_coordinates(old)
                if surface:
                    for fixed,pivot in ((2,0),(2,1),(0,1),(1,0),(0,2),(1,2)):
                        for step in (-1.,1.):
                            q=y.copy()
                            q[fixed]+=step*(.12 if fixed==2 else .42)
                            p=horizon_project(m,n,h,q,surface,pivot)
                            hit=store.add(p,"horizon-surface-walk")
                            if hit and hit[1]==surface:
                                variants.append((abs(hit[2][k]),p))
                else:
                    for pivot in (0,1,2):
                        p=horizon_project(m,n,h,y,"ER",pivot)
                        store.add(p,"horizon-outer-projection")
                    for i,step in ((0,.5),(1,.5),(2,.12)):
                        for sign in (-1,1):
                            q=y.copy(); q[i]+=step*sign
                            p=horizon_project(m,n,h,q,None,None)
                            hit=store.add(p,"horizon-free-walk")
                            if hit:
                                variants.append((abs(hit[2][k]),p))
                # Bound continuation of the controls, retaining any accepted
                # intermediate solver return in the CSV for comparison.
                feasible=[v for v in variants if max(abs(chart(v[1])[:2])) < 3*np.log(10)+1e-6]
                if not feasible:
                    break
                _,old=min(feasible,key=lambda x:x[0])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, nargs="+", default=list(range(-3, 5)))
    ap.add_argument("--phase", required=True, choices=["anchors","survey","neighbours","walk","minimize","independent","limits","horizon"])
    ap.add_argument("--starts", type=int, default=8)
    ap.add_argument("--power", type=int, default=7)
    ap.add_argument("--directory", type=Path, default=DEFAULT_DATA)
    ap.add_argument("--resume", action="store_true")
    args = ap.parse_args()
    matrices = Matrices()
    for n in args.n:
        s = Store(args.directory, n, matrices, args.resume)
        if args.phase == "anchors":
            exact_static(s, n)
            if n == 1:
                ring_surface(s)
        elif args.phase == "neighbours":
            ring_neighbours(s)
        elif args.phase == "survey":
            sample_free(s, n, args.power)
        elif args.phase == "walk":
            surface_walk(s,n,args.power)
        elif args.phase == "minimize":
            optimize_gap(s,n,args.starts)
        elif args.phase == "independent":
            independent_starts(s,n,args.power)
        elif args.phase == "limits":
            collapse_paths(s,n)
        elif args.phase == "horizon":
            horizon_scan(s,n,args.starts)
        print(f"n={n} {args.phase}: additions={s.counts} "
              f"best={[(k, v[0]) for k, v in s.best.items()]}", flush=True)
        s.file.close()


if __name__ == "__main__":
    with warnings.catch_warnings(), np.errstate(all="ignore"):
        warnings.simplefilter("ignore", RuntimeWarning)
        main()
