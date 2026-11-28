"""Search the normalized LT equations for a jointly balanced general lens diagram.

Use --check for exact controls, --list for the diagram catalog, and --survey
for a reproducible search. Scratch logs and the shared discovery stop file live
under .git/general-rod-search by default. The transferred matrices use y=2k.
"""

import argparse
from dataclasses import dataclass
import json
from math import comb, gcd
from pathlib import Path
import time

import numpy as np
from scipy.optimize import least_squares


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / '.git/general-rod-search'
C = np.diag([-1, 1, -1])
EYE = np.eye(3, dtype=int)
L, R = (0, 1), (1, 0)
SKEW_I, SKEW_J = [0, 0, 1], [1, 2, 2]


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def complement(v):
    if abs(v[1]) == 1:
        return (1, 0)
    if abs(v[0]) == 1:
        return (0, 1)
    limit = max(map(abs, v))
    pool = [(a, b) for a in range(-limit, limit+1) for b in range(-limit, limit+1)
            if abs(det((a, b), v)) == 1]
    return min(pool, key=lambda w: (w[0]**2+w[1]**2, w))


@dataclass(frozen=True)
class Diagram:
    name: str
    left: tuple
    right: tuple

    def __post_init__(self):
        for rod in (*self.left, *self.right):
            if len(rod) != 2 or gcd(*rod) != 1:
                raise ValueError(f'nonprimitive rod {rod}')
        for side in ((L, *self.left), (*self.right, R)):
            if any(abs(det(a, b)) != 1 for a, b in zip(side, side[1:])):
                raise ValueError(f'nonunimodular corner in {self.name}')

    @property
    def index(self):
        return abs(det(self.left[-1] if self.left else L,
                       self.right[0] if self.right else R))


def catalog():
    rows = [
        ('6a', (), ((2,1),(1,1),(0,1))),
        ('6b', (), ((5,2),(2,1),(1,1))),
        ('6c', ((1,-1),), ((3,2),(1,1))),
        ('6d', ((1,1),), ((3,-2),(1,-1))),
        ('6e', ((1,0),), ((3,2),(1,1))),
        ('6f', ((1,0),(2,1)), ((1,-1),)),
        ('6g', ((1,2),(2,3)), ((1,-1),)),
        ('6h', ((1,-1),(2,-3),(3,-5)), ()),
        ('6i', ((1,-2),), ((2,3),(1,1))),
        ('7a', (), ((5,3),(3,2),(2,1),(1,1))),
        ('7b', (), ((2,1),(1,1),(0,1),(1,1))),
        ('7c', ((1,1),), ((4,-3),(3,-2),(1,-1))),
        ('7d', ((1,-1),), ((2,3),(1,2),(1,1))),
        ('7e', ((1,1),(2,3)), ((3,-2),(1,-1))),
        ('7f', ((1,0),(2,1)), ((2,3),(1,1))),
        ('7g', ((1,0),(1,1)), ((3,1),(2,1))),
        ('7h', ((1,-1),(2,-3),(3,-5)), ((1,1),)),
        ('7i', ((1,-1),(2,-3),(3,-5),(5,-8)), ()),
    ]
    result = [Diagram(*row) for row in rows]
    assert all(d.index >= 2 for d in result)
    return result


class Kernel:
    """Common-endpoint transfer products, batched over parameter points and poles."""

    def __init__(self, diagram):
        self.diagram = diagram
        self.axes = (*diagram.left, *diagram.right)
        self.m = len(self.axes)
        self.k = self.m + 2
        self.horizon = len(diagram.left) + 1
        self.axis_ids = [i for i in range(1,self.k) if i != self.horizon]
        self.corners = [i for i in range(self.k) if i not in (self.horizon-1,self.horizon)]
        self.expected = np.array([s for i in range(self.k) for s in
                                  ((1 if i == self.horizon else -1),
                                   (-1 if i+1 == self.horizon else 1))])
        self.base = np.broadcast_to(EYE, (self.k+1,3,3)).copy()
        self.inverse = self.base.copy()
        for i, (p,t) in zip(self.axis_ids, self.axes):
            a,b = complement((p,t))
            sg = a*t-b*p
            self.base[i,1:,1:] = [[sg*t,-sg*b],[-sg*p,sg*a]]
            self.inverse[i,1:,1:] = [[a,b],[p,t]]
        self.base[-1] = self.inverse[-1] = [[1,0,0],[0,0,1],[0,1,0]]
        self.base[self.horizon] = [[0,0,1],[1,0,0],[0,1,0]]
        self.inverse[self.horizon] = [[0,1,0],[0,0,1],[1,0,0]]

    def evaluate(self, packed, extra=False):
        """Order is finite lengths, j1,j2,w1,w2, then (f0,f1) per finite axis."""
        x = np.atleast_2d(packed)
        batch, m, k, hrod = len(x), self.m, self.k, self.horizon
        if x.shape[1] != 3*m+4:
            raise ValueError('inconsistent number of parameters')
        dtype = x.dtype
        base = np.broadcast_to(self.base, (batch,k+1,3,3)).astype(dtype, copy=True)
        inv = np.broadcast_to(self.inverse, (batch,k+1,3,3)).astype(dtype, copy=True)
        js, ws = x[:,m:m+2], x[:,m+2:m+4]
        base[:,hrod,0,:2] = -ws
        inv[:,hrod,2,1:] = ws
        lengths = np.empty((batch,k-1), dtype=dtype)
        lengths[:,hrod-1] = 1-(js*ws).sum(axis=1)
        axis_locs = np.array(self.axis_ids)-1
        lengths[:,axis_locs] = x[:,:m]
        z = np.zeros((batch,k), dtype=dtype)
        z[:,1:] = lengths.cumsum(axis=1)
        lo = np.zeros((batch,k+1,2), dtype=dtype)
        up = lo.copy()
        up[:,hrod] = js
        up[:,self.axis_ids] = x[:,m+4:].reshape(batch,m,2)
        f = np.concatenate((-up[:,1:-1],lengths[:,:,None]),axis=2)
        vectors = (base[:,1:-1] @ f[:,:,:,None])[:,:,:,0]
        total = (vectors[:,:,:,None]*inv[:,1:-1,None,2,:]).sum(axis=1)
        up[:,0] = total[:,[0,1],2]
        lo[:,-1] = -total[:,[0,2],1]
        y = np.concatenate((z,-(1+z[:,-1:]),1+2*z[:,-1:]),axis=1) if extra else z
        s = y[:,:,None]-z[:,None,:]
        denom = s.copy()
        piv = np.arange(k)
        denom[:,piv,piv] = 1
        # B(f0,f1,s+1) times the last row of B inverse, at all junctions.
        def outer(frames, inverses, potentials):
            const = (frames[:,:,:,:2] @ potentials[:,:,:,None])[:,:,:,0]
            col = const[:,None,:,:] + (s+1)[:,:,:,None]*frames[:,None,:,:,2]
            return col[:,:,:,:,None] * inverses[:,None,:,None,2,:]
        pre = outer(base[:,:-1],inv[:,:-1],up[:,:-1])
        post = outer(base[:,1:],inv[:,1:],lo[:,1:])
        den = denom[:,:,:,None,None]
        unit = s[:,:,:,None,None]*EYE
        P = ((pre-unit) @ (post-EYE))/den
        Q = ((post-unit) @ (pre-EYE))/den
        unit = np.broadcast_to(EYE, (batch,y.shape[1],3,3))
        prefixes, tails = [unit], [unit]
        for i in range(k):
            prefixes.append(Q[:,:,i] @ prefixes[-1])
            tails.append(P[:,:,k-1-i] @ tails[-1])
        pre_all = np.stack(prefixes,axis=2)
        tail_all = np.stack(tails[::-1],axis=2)
        cq = C @ tail_all[:,:,0]
        mats = -(inv[:,None] @ pre_all @ C @ np.swapaxes(tail_all,-1,-2)
                 @ np.swapaxes(inv[:,None],-1,-2))
        before = mats[:,piv,piv]
        after = mats[:,piv,piv+1]
        residues = np.stack((before[:,:,2,2],after[:,:,2,2]),axis=2).reshape(batch,2*k)/2
        gauges = after[:,:-1,2,:2].reshape(batch,2*(k-1))
        skew = cq[:,:,SKEW_I,SKEW_J] - cq[:,:,SKEW_J,SKEW_I]
        # Rank-one endpoints fix the upper row and the lower column, even off shell.
        upper = before[:,:,2,:2]-before[:,:,2,2,None]*up[:,:-1]
        last_lower = after[:,-1,:2,2]-after[:,-1,2,2,None]*lo[:,-1]
        return {'lengths':lengths, 'z':z, 'total':total, 'up':up, 'lo':lo, 'mats':mats,
                'cq':cq, 'skew':skew, 'residues':residues, 'gauges':gauges,
                'upper':upper, 'last_lower':last_lower}

    def gaps(self, residues):
        pairs = residues.reshape(-1,self.k,2)[:,self.corners]
        return -pairs.sum(axis=2) / np.abs(pairs).sum(axis=2)

    def signatures(self, data, exact=False):
        """Bernstein positivity for each adapted last diagonal on the complete open rod."""
        z = data['z'][0]
        diag = data['mats'][0,:self.k,:,2,2].T
        results = []
        for r, row in enumerate(diag):
            start = z[max(0,r-1)]
            low = start-z
            high = (z[r]-z if 0<r<self.k else np.full_like(low, -1 if r==0 else 1))
            coef = np.zeros(self.k,dtype=z.dtype)
            for i, residue in enumerate(row):
                poly = np.array([residue], dtype=z.dtype)
                for j in range(self.k):
                    if i != j:
                        poly = np.convolve(poly, [low[j],high[j]])
                coef += poly
            sign = (-1)**(self.k-r) * (-1 if r == self.horizon else 1)
            bern = sign*coef / [comb(self.k-1,i) for i in range(self.k)]
            results.append(positive_bernstein(bern, exact))
        return results


def positive_bernstein(b, exact=False, depth=0):
    # A compactification may have zeros at infinity from degree cancellations.
    tol = 0 if exact else 100*np.finfo(float).eps * max(np.max(np.abs(b)),1e-300)
    if np.min(b) >= 0 and np.max(b) > tol:
        return True
    if b[0] < -tol or b[-1] < -tol or np.max(b) <= tol or depth >= 14:
        return False
    left, right, row = [b[0]], [b[-1]], b
    while len(row)>1:
        row = (row[1:]+row[:-1])/2
        left.append(row[0]); right.append(row[-1])
    if left[-1] <= tol:
        return False
    return (positive_bernstein(np.array(left),exact,depth+1)
            and positive_bernstein(np.array(right[::-1]),exact,depth+1))


def exact_checks():
    import sympy as sp
    from general_rod_system import GeneralRodSystem, Axis
    q = sp.Rational
    def check(d, values):
        kernel = Kernel(d)
        x = np.array(list(map(q,values)),dtype=object)
        data = kernel.evaluate(x, extra=True)
        m, k = kernel.m, kernel.k
        axes = [Axis(v,complement(v),x[i],*x[m+4+2*i:m+6+2*i])
                for i,v in enumerate(kernel.axes)]
        split = len(d.left)
        ref = GeneralRodSystem(axes[:split],axes[split:],x[m:m+2],x[m+2:m+4])
        def same(a,b):
            assert np.shape(a) == np.shape(b), (np.shape(a),np.shape(b))
            for u,v in zip(np.ravel(a),np.ravel(b)):
                assert not sp.sympify(u).has(sp.Float), u
                assert sp.cancel(u-v)==0, (d.name,u,v)
        same(data['total'][0,:,0],[1,-x[m],-x[m+1]])
        same(data['z'][0],ref.z)
        same(data['residues'][0],ref.endpoint_residues())
        same(data['skew'][0,:k].ravel(),ref.symmetry())
        same(data['gauges'][0],ref.lower_gauges())
        for iy,y in enumerate([*ref.z,-(1+ref.z[-1]),1+2*ref.z[-1]]):
            for r in range(k+1):
                same(data['mats'][0,iy,r],ref.adapted(r,y,iy if iy<k else None))
        same(data['upper'],np.zeros_like(data['upper']))
        same(data['last_lower'],np.zeros_like(data['last_lower']))
        fl = kernel.evaluate(x.astype(float), extra=True)
        assert np.allclose(fl['mats'], data['mats'].astype(float),rtol=2e-11,atol=2e-10)
        print(d.name,'p',d.index,'all matrices at',k,'poles and 2 regular points agree',flush=True)
        return kernel,data
    ring=Diagram('ring',(),((0,1),))
    k,d=check(ring,['9/7','8/7',0,'1/2',0,0,0])
    assert np.all(d['skew']==0) and np.all(d['gauges']==0) and np.all(k.gaps(d['residues'])==0)
    assert np.all(k.expected*d['residues']>0) and all(k.signatures(d,exact=True))
    models = catalog()
    k,d=check(models[0],['1/9','10/189','95/189',0,0,0,0,0,'-1/18',0,'-5/189',0,'10/189'])
    assert np.all(d['skew']==0) and np.all(d['gauges']==0)
    six_res=[q(t) for t in ['-15/44','-1/2','1/2','31/3','-5/2',1,'-44/19','95/124','-19/12','15/38']]
    assert list(d['residues'][0])==six_res
    assert np.all(k.expected*d['residues']>0) and all(k.signatures(d,exact=True))
    for size, left, right in [(6,((1,0),(0,1)),((0,1),)),
                              (7,((1,0),(0,1)),((1,0),(0,1)))]:
        diag=Diagram(str(size)+'-weyl',left,right)
        k,d=check(diag,[*[2 if v==(1,0) else 3 for v in (*left,*right)],*[0]*(4+2*(size-3))])
        assert np.all(d['skew']==0) and np.all(d['gauges']==0) and np.all(k.expected*d['residues']>0)
        assert all(k.signatures(d,exact=True))
    for diagram in [models[2],models[13]]:
        m=len(diagram.left)+len(diagram.right)
        k,d=check(diagram,[*[q(3+i,5+i) for i in range(m)],'2/7','-3/8','1/4','2/9',
                           *[q((-1)**i*(i+1),7+i) for i in range(2*m)]])
        assert any(v!=0 for v in d['skew'].ravel()) and any(v!=0 for v in d['gauges'].ravel())
    try:
        Diagram('invalid',((2,1),),())
    except ValueError:
        pass
    else:
        raise AssertionError('accepted nonunimodular corner')
    assert not positive_bernstein(np.array([q(1),q(-1),q(1)]),exact=True)
    print('Exact ring, signed lens, two signed Weyl, and two off-shell rotating controls passed.',flush=True)


class Discovery(Exception):
    pass


class Survey:
    def __init__(self, diagram, output, nfev):
        self.kernel = Kernel(diagram)
        self.stop = output/'STOP.json'
        self.nfev = nfev
        self.stopchecks = 0
        self.best = None
        self.stages = {}

    def record(self, x, data, label):
        k = self.kernel
        residues = np.real(data['residues'][0])
        gaps = k.gaps(residues)[0]
        skew = np.max(np.abs(data['skew'][0,:k.k]))
        signed = bool(np.all(k.expected*residues>0))
        if not np.all(data['lengths'][0]>0):
            return None
        if signed and skew<1e-8 and np.max(np.abs(gaps))<1e-8:
            point={'diagram':k.diagram.name,'left':k.diagram.left,'right':k.diagram.right,
                   'parameters':np.real(x).tolist(),'gaps':gaps.tolist(),
                   'residues':residues.tolist(),'skew':float(skew),'label':label}
            try:
                with self.stop.open('x') as f:
                    json.dump(point,f,indent=2)
            except FileExistsError:
                pass
            raise Discovery(f'candidate saved in {self.stop}')
        gauge=np.max(np.abs(data['gauges'][0]))
        return {'label':label, 'skew':float(skew), 'gauge':float(gauge), 'gaps':gaps.tolist(),
                'signed':signed,'maxgap':float(np.max(np.abs(gaps))),
                'parameters':np.real(x).tolist(),'h':float(data['lengths'][0,k.horizon-1])}

    def monitor(self, x, data):
        self.stopchecks += 1
        if self.stopchecks % 32 == 1 and self.stop.exists():
            raise Discovery(f'shared halt file exists: {self.stop}')
        self.record(x, data, 'optimizer evaluation')

    def describe(self, x, label):
        k = self.kernel
        data = k.evaluate(x, extra=True)
        row = self.record(x,data,label)
        row['regular_skew'] = float(np.max(np.abs(data['skew'][0,k.k:])))
        row['all_equations'] = max(row['skew'],row['gauge'],row['regular_skew'])<1e-8
        row['signed_equations'] = row['all_equations'] and row['signed']
        row['open_rods'] = bool(all(k.signatures(data))) if row['signed_equations'] else None
        self.stages[label] = row
        if row['signed_equations'] and (self.best is None or row['maxgap']<self.best['maxgap']):
            self.best = row
        return row

    def residual(self, x, gap_weight=0., sign_penalty=False):
        k = self.kernel
        data = k.evaluate(x)
        if not np.iscomplexobj(x):
            self.monitor(np.atleast_2d(x)[0],data)
        batch=len(data['mats'])
        cq=data['cq']
        skew = data['skew']/np.sqrt(1+cq[:,:,SKEW_I,SKEW_J]**2+cq[:,:,SKEW_J,SKEW_I]**2)
        residues=data['residues'].reshape(batch,k.k,2)
        gauges=data['gauges'].reshape(batch,k.k-1,2)/np.sqrt(1+4*residues[:,:-1,1,None]**2)
        residuals=[skew.reshape(batch,-1),gauges.reshape(batch,-1)]
        if gap_weight:
            pair=residues[:,k.corners]
            rel=pair.sum(axis=2)/np.sqrt(1e-20+(pair**2).sum(axis=2))
            residuals.append(gap_weight*rel)
        if sign_penalty:
            r=residues.reshape(batch,-1)*k.expected
            neg=np.where(r.real<0, r/np.sqrt(1+r**2), 0)
            residuals.append(neg)
        return np.concatenate(residuals,axis=1)

    def fit(self, params, free, lo, hi, unpack, weight=0., signs=False):
        # Complex-step jets of the algebraic equations, in independently perturbed batch rows.
        free=np.asarray(free)
        x0=np.array(params,copy=True)
        def fn(x):
            x=np.atleast_2d(x)
            points=np.broadcast_to(x0,(len(x),len(x0))).astype(x.dtype,copy=True)
            points[:,free]=x
            return self.residual(unpack(points),weight,signs)
        step=1e-24
        delta=1j*step*np.eye(len(free))
        result=least_squares(lambda x:fn(x)[0],np.clip(x0[free],lo[free]+1e-10,hi[free]-1e-10),
                             jac=lambda x: fn(x+delta).imag.T/step,
                             bounds=(lo[free],hi[free]),max_nfev=self.nfev,
                             ftol=2e-11,xtol=2e-11,gtol=2e-11,x_scale='jac')
        x0[free]=result.x
        return x0, {'nfev':result.nfev,'cost':float(result.cost),'termination':result.status}

    def trial(self,rng,rep):
        k=self.kernel
        m=k.m
        ell=np.exp(rng.uniform(np.log(.14),np.log(2.3),m))
        exact_seed = k.diagram.name=='6a' and rep%3==0
        if exact_seed:
            ell=np.array([1/9,10/189,95/189])
        x=np.zeros(3*m+4)
        x[:m]=ell
        spatial=np.arange(m+5,3*m+4,2)
        if exact_seed:
            x[spatial]=[-1/18,-5/189,10/189]
        elif rep%2:
            x[spatial]=rng.normal(0,.3,m)*ell
        phys_lo=np.full(len(x),-10.); phys_hi=-phys_lo
        x,static_info=self.fit(x,spatial,phys_lo,phys_hi,lambda raw:raw)
        self.describe(x,'static')
        # q = (log ell, log |j|, spin angle, log h, orthogonal velocity, f pairs).
        # j=r*u and omega=(1-h)*u/r+tau*(-u2,u1) enforce h>0 throughout.
        def unpack(q):
            bat=len(q)
            s=np.exp(q[:,m:m+1]); angle=q[:,m+1]
            direction=np.stack([np.cos(angle),np.sin(angle)],axis=1)
            perp=np.stack([-direction[:,1],direction[:,0]],axis=1)
            h=np.exp(q[:,m+2:m+3]); tau=q[:,m+3:m+4]
            return np.concatenate((np.exp(q[:,:m]),s*direction,(1-h)*direction/s+tau*perp,
                                   q[:,m+4:].reshape(bat,2*m)),axis=1)
        r=np.exp(rng.uniform(np.log(.18),np.log(1.65)))
        theta=rng.uniform(-np.pi,np.pi)
        hguess=max(.21,1-r*r*rng.uniform(.15,.7))
        q=np.r_[np.log(ell),np.log(r),theta,np.log(hguess),rng.uniform(-.22,.22),x[m+4:]]
        lo=np.r_[np.full(m,np.log(.045)),np.log(.055),-2*np.pi,np.log(.08),-2.2,
                 np.full(2*m,-10.)]
        hi=np.r_[np.full(m,np.log(4.5)),np.log(2.5),2*np.pi,np.log(1.6),2.2,
                 np.full(2*m,10.)]
        openvar=np.arange(m+2,len(q))
        # First solve the original unbalanced system at fixed lengths and angular momenta.
        q,rot_info=self.fit(q,openvar,lo,hi,unpack)
        self.describe(unpack(q[None,:])[0],'rotating')
        # Search joint balance, then project the optimum back to the unbalanced equations.
        weight=(.15,.5,1.)[rep%3]
        q,joint_info=self.fit(q,np.arange(len(q)),lo,hi,unpack,weight=weight,signs=True)
        self.describe(unpack(q[None,:])[0],'joint')
        q,proj_info=self.fit(q,openvar,lo,hi,unpack)
        self.describe(unpack(q[None,:])[0],'projected')
        return {'diagram':k.diagram.name,'p':k.diagram.index,'rep':rep,'left':k.diagram.left,
                'right':k.diagram.right,'fits':[static_info,rot_info,joint_info,proj_info],
                'gap_weight':weight,'evaluations':self.stopchecks,'stages':self.stages,'best':self.best}



def summarize(output, seed, repetitions):
    """Aggregate completed trials by deterministic key, including resumed workers."""
    models=catalog()
    by_name={d.name:d for d in models}
    expected={(m.name,r) for m in models for r in range(repetitions)}
    rows={}
    for file in sorted(output.glob('*.jsonl')):
        for line in file.read_text().splitlines():
            row=json.loads(line)
            key=(row['diagram'],row['rep'])
            if row['seed'] != seed or key not in expected:
                continue
            if key in rows:
                lhs,rhs=rows[key]['stages'],row['stages']
                for label in lhs:
                    if not np.allclose(lhs[label]['parameters'],rhs[label]['parameters'],rtol=1e-11,atol=1e-12):
                        raise ValueError(f'inconsistent duplicate {key} in {file}')
            rows[key]=row
    if missing:=expected-rows.keys():
        print(f'{len(expected)-len(missing)}/{len(expected)} covered, {len(missing)} missing')
        return
    totals={k:0 for k in ['evals','signed_any','signed_rot','open_rot','rot_trials','solver_limited']}
    for diagram in models:
        trials=[v for (name,_),v in rows.items() if name==diagram.name]
        stages=[(job,tag,st) for job in trials for tag,st in job['stages'].items()]
        signed=[v for v in stages if v[2]['signed_equations']]
        rot=[v for v in signed if v[1]!='static']
        assert all(abs(x[2]['parameters'][len(diagram.left)+len(diagram.right)])>1e-10 and
                   abs(x[2]['parameters'][len(diagram.left)+len(diagram.right)+1])>1e-10 for x in rot)
        totals['evals']+=sum(job['evaluations'] for job in trials)
        totals['signed_any']+=len(signed)
        totals['signed_rot']+=len(rot)
        checker=Kernel(diagram)
        for _,_,stage in rot:
            fresh=checker.signatures(checker.evaluate(stage['parameters']))
            if bool(all(fresh)) != stage['open_rods']:
                raise ValueError(f'open-rod signature mismatch in {diagram.name}')
        totals['open_rot']+=sum(s['open_rods'] for _,_,s in rot)
        totals['rot_trials']+=len({job['rep'] for job,_,_ in rot})
        totals['solver_limited']+=sum(fit['termination']==0 for job in trials for fit in job['fits'])
        best=min(rot,key=lambda v:v[2]['maxgap']) if rot else None
        detail='none'
        if best:
            job,label,v=best
            # Re-evaluate the reported minimizer from saved physical parameters.
            k=Kernel(by_name[job['diagram']]); data=k.evaluate(v['parameters'],extra=True)
            assert np.max(np.abs(data['skew']))<1e-8 and np.max(np.abs(data['gauges']))<1e-8
            assert np.all(k.expected*data['residues'][0]>0)
            assert np.allclose(k.gaps(data['residues'])[0],v['gaps'],rtol=1e-13,atol=1e-13)
            detail=f"{v['maxgap']:.10f} rep={job['rep']} {label} h={v['h']:.8f} gaps={v['gaps']}"
        print(diagram.name,diagram.index,len(trials),len(rot),sum(s['open_rods'] for _,_,s in rot),detail)
    print(len(rows),'unique trials',totals,'STOP', (output/'STOP.json').exists())

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--list',action='store_true')
    parser.add_argument('--summary',action='store_true')
    parser.add_argument('--survey',action='store_true')
    parser.add_argument('--diagrams',default='all',help='comma-separated catalog names')
    parser.add_argument('--seed',type=int,default=20261128)
    parser.add_argument('--repetitions',type=int,default=4)
    parser.add_argument('--first',type=int,default=0)
    parser.add_argument('--nfev',type=int,default=90)
    parser.add_argument('--output',type=Path,default=OUT)
    parser.add_argument('--tag',default='survey')
    args=parser.parse_args()
    models=catalog()
    if args.summary:
        summarize(args.output,args.seed,args.repetitions)
    if args.check:
        exact_checks()
    if args.list:
        for model in models:
            print(model.name,model.index,model.left,model.right)
    if args.survey:
        args.output.mkdir(parents=True,exist_ok=True)
        selected={m.name for m in models} if args.diagrams=='all' else set(args.diagrams.split(','))
        if selected-{m.name for m in models}:
            parser.error('unrecognized diagram name')
        path=args.output/(args.tag+'.jsonl')
        if path.exists():
            parser.error(f'the output file already exists: {path}')
        with path.open('x',buffering=1) as log:
            for rep in range(args.first,args.first+args.repetitions):
                for idx,diagram in enumerate(models):
                    if diagram.name not in selected:
                        continue
                    job=Survey(diagram,args.output,args.nfev)
                    if job.stop.exists():
                        raise Discovery(f'shared halt file exists: {job.stop}')
                    rng=np.random.default_rng(np.random.SeedSequence([args.seed,rep,idx]))
                    started=time.monotonic()
                    result=job.trial(rng,rep)
                    result['seed']=args.seed
                    result['seconds']=time.monotonic()-started
                    log.write(json.dumps(result,allow_nan=False)+'\n')
                    best=result['best']
                    print(diagram.name,rep,'signed',bool(best),
                          'maxgap',('%.9f'%best['maxgap'] if best else '-'),
                          'rotating',result['stages']['rotating']['signed_equations'],
                          'seconds',round(result['seconds'],2),flush=True)


if __name__=='__main__':
    main()
