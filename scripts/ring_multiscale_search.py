"""Search the primitive one-sided returning chains on shrinking-length paths."""
import argparse
import json
from collections import Counter
from fractions import Fraction

import numpy as np
from scipy.optimize import least_squares

from bubble_search import BubbleSurvey, STOP_DIR, check_rational_point, exact_controls
from general_rod_search import C, EYE, SKEW_I, SKEW_J, Diagram, Discovery, Kernel, L, R, ROOT
from ring_survivor_search import inventory, prune, ps_control


OUTPUT = ROOT / 'data/ring-multiscale-search.json'
MODELS = (
    Diagram('one3', (), (L, (1,1), L)),
    Diagram('one4-coordinate', (), (L, R, (1,1), L)),
    Diagram('one4-winding', (), (L, (1,2), (1,1), L)),
)
FAMILIES = ('long terminal', 'sqrt terminal', 'linear terminal', 'all linear')
TARGETS = (.04,.025,.016,.010,.0064,.004,.0025,.0016,.001,.00064,.0004,
           .00025,.00016,.0001,.000064,.00004,.000025,.000016,.00001)


def counts(m, bound):
    before, diagrams = inventory(m, bound)
    removed = 0
    surviving_one_sided = 0
    for k, path in diagrams:
        if k != 0 or prune(path,k) != 'retained':
            continue
        # The canonical reflection representative of a one-sided mark has k=0.
        if abs(path[-3][1]) != 1:
            removed += 1
        else:
            surviving_one_sided += 1
    return dict(previous=dict(before), removed=removed,
                retained=before['retained']-removed,one_sided=surviving_one_sided)


class LocalKernel(Kernel):
    """Evaluate a native junction at distances obtained by summing intervening lengths."""
    def evaluate(self, packed, extra=False):
        x = np.atleast_2d(packed)
        b,m,k,H = len(x),self.m,self.k,self.horizon
        base = np.broadcast_to(self.base,(b,k+1,3,3)).astype(x.dtype,copy=True)
        inv = np.broadcast_to(self.inverse,(b,k+1,3,3)).astype(x.dtype,copy=True)
        js,ws=x[:,m:m+2],x[:,m+2:m+4]
        base[:,H,0,:2],inv[:,H,2,1:]=-ws,ws
        lengths=np.empty((b,k-1),dtype=x.dtype)
        lengths[:,H-1]=1-(js*ws).sum(axis=1)
        lengths[:,np.array(self.axis_ids)-1]=x[:,:m]
        z=np.zeros((b,k),dtype=x.dtype)
        z[:,1:]=lengths.cumsum(axis=1)
        lo=np.zeros((b,k+1,2),dtype=x.dtype)
        up=lo.copy()
        up[:,H],up[:,self.axis_ids]=js,x[:,m+4:].reshape(b,m,2)
        shifts=np.concatenate((-up[:,1:-1],lengths[:,:,None]),axis=2)
        total=((base[:,1:-1]@shifts[:,:,:,None])*inv[:,1:-1,None,2,:]).sum(axis=1)
        up[:,0],lo[:,-1]=total[:,[0,1],2],-total[:,[0,2],1]
        offset=np.zeros((b,k+(2 if extra else 0),k,1,1),dtype=x.dtype)
        for i in range(k):
            for j in range(i):
                d=lengths[:,j:i].sum(axis=1)
                offset[:,i,j,0,0]=d
                offset[:,j,i,0,0]=-d
        if extra:
            offset[:,k,:,0,0]=-(1+z[:,-1:]+z)
            offset[:,k+1,:,0,0]=1+2*z[:,-1:]-z
        div=offset.copy()
        ids=np.arange(k)
        div[:,ids,ids]=1

        def factors(basis,inverse,pot):
            row=inverse[:,:,2:3,:]
            axis=basis[:,:,:,2:3]*row
            jump=(basis[:,:,:,:2]@pot[:,:,:,None])*row
            # s X^{-1} and X, with s the displacement from this junction.
            return ((jump+axis)[:,None]+offset*(axis-EYE)[:,None],
                    (jump+(axis-EYE))[:,None]+offset*axis[:,None])

        il,fl=factors(base[:,:-1],inv[:,:-1],up[:,:-1])
        ir,fr=factors(base[:,1:],inv[:,1:],lo[:,1:])
        forward=(il@fr)/div
        backward=(ir@fl)/div
        identity=np.broadcast_to(EYE,(b,offset.shape[1],3,3))
        prefixes,tails=[identity],[identity]
        for i in range(k):
            prefixes.append(backward[:,:,i]@prefixes[-1])
            tails.append(forward[:,:,k-1-i]@tails[-1])
        pre=np.stack(prefixes,axis=2)
        tail=np.stack(tails[::-1],axis=2)
        cq=C@tail[:,:,0]
        mats=-(inv[:,None]@pre@C@np.swapaxes(tail,-1,-2)@np.swapaxes(inv[:,None],-1,-2))
        left,right=mats[:,ids,ids],mats[:,ids,ids+1]
        return dict(z=z,lengths=lengths,up=up,lo=lo,mats=mats,cq=cq,
                    residues=np.stack((left[:,:,2,2],right[:,:,2,2]),axis=2).reshape(b,2*k)/2,
                    gauges=right[:,:-1,2,:2].reshape(b,2*(k-1)),
                    skew=cq[:,:,SKEW_I,SKEW_J]-cq[:,:,SKEW_J,SKEW_I])


def exact_kernels():
    exact_controls()
    ps_control()
    for model in (*MODELS,Diagram('ring',(),(L,))):
        a,b=Kernel(model),LocalKernel(model)
        x=np.array([Fraction(4+i,7+i) for i in range(3*a.m+4)],dtype=object)
        x[a.m+2:a.m+4]/=4
        if a.m==1:
            x=np.array(list(map(Fraction,('15/28','13/14','1/7','2/3','17/12','5/12','-15/56'))))
        orig,local=a.evaluate(x,extra=True),b.evaluate(x,extra=True)
        for key in local:
            assert np.array_equal(orig[key],local[key]),(model.name,key)
        if a.m==1:
            assert all(b.signatures(local,exact=True))


def pack(y, lengths, h):
    """Relative jumps on the axes and coordinates regular at j2=0."""
    y=np.atleast_2d(y)
    j,w2,ratio=y[:,0],y[:,1],y[:,2]
    m=len(lengths)
    ell=lengths*np.exp(y[:,3:3+m])
    jumps=y[:,3+m:].reshape(len(y),m,2)*np.stack((np.sqrt(ell),ell),axis=2)
    return np.column_stack((ell,j,ratio*j,(1-h)/j-ratio*w2,w2,jumps.reshape(len(y),2*m)))


def fit(survey, y, free, lengths, h, lo, hi, weight=0.):
    def residual(v):
        v=np.atleast_2d(v)
        q=np.broadcast_to(y,(len(v),len(y))).astype(v.dtype,copy=True)
        q[:,free]=v
        return survey.residual(pack(q,lengths,h),weight,sign_penalty=bool(weight))
    perturb=1j*1e-24*np.eye(len(free))
    fit=least_squares(lambda p:residual(p)[0],np.clip(y[free],lo[free],hi[free]),
                      jac=lambda p:residual(p+perturb).imag.T/1e-24,
                      bounds=(lo[free],hi[free]),max_nfev=survey.nfev,
                      x_scale='jac',xtol=5e-14,ftol=5e-14,gtol=5e-14)
    output=y.copy()
    output[free]=fit.x
    return output,fit.status


def scaled_lengths(initial,h,family):
    m=len(initial)
    powers=np.linspace(2,.5,m-1)
    if family=='all linear':
        powers=np.ones(m-1)
    terminal={'long terminal':0.,'sqrt terminal':.5,'linear terminal':1.,'all linear':1.}[family]
    return initial*(h/TARGETS[0])**np.r_[powers,terminal]


def trace(model,rep,family,seed,cap,record):
    rng=np.random.default_rng(np.random.SeedSequence([seed,MODELS.index(model),rep,FAMILIES.index(family)]))
    survey=BubbleSurvey(model,STOP_DIR,cap)
    survey.kernel=LocalKernel(model)
    m=survey.kernel.m
    first=rng.uniform(.015,.5)*TARGETS[0]**2
    inner=rng.dirichlet(np.ones(m-2))*rng.uniform(.008,.065)
    initial=np.r_[first,inner,np.exp(rng.uniform(np.log(.35),np.log(2.)))]
    ratio=rng.choice([-1,1])*np.exp(rng.uniform(np.log(.001),np.log(.06)))
    y=np.r_[rng.uniform(.8,1.5),rng.uniform(-.4,.4),ratio,np.zeros(m),np.zeros(2*m)]
    y[-1]=rng.uniform(.70,.99)
    y[-2]=rng.choice([-1,1])*rng.uniform(.35,1.2)
    lo=np.r_[.45,-10.,-.35,np.full(m,-1.4),np.full(2*m,-28.)]
    hi=np.r_[3.,10.,.35,np.full(m,1.4),np.full(2*m,28.)]
    free=np.r_[0,1,np.arange(3+m,len(y))]
    for h in TARGETS:
        ell=scaled_lengths(initial,h,family)
        y,status=fit(survey,y,free,ell,h,lo,hi)
        record(survey,y,ell,h,rep,family,'continued',status)
        if h not in (.04,.01,.0016,.00025,.00004,.00001):
            continue
        opt,status=fit(survey,y,np.arange(len(y)),ell,h,lo,hi,(.03,.15,.5)[rep%3])
        record(survey,opt,ell,h,rep,family,'joint',status)
        opt,status=fit(survey,opt,free,ell,h,lo,hi)
        record(survey,opt,ell,h,rep,family,'projected',status)
    return survey.stopchecks


def run(args):
    exact_kernels()
    STOP_DIR.mkdir(exist_ok=True,parents=True)
    if (STOP_DIR/'STOP.json').exists():
        raise Discovery('Shared discovery requires verification.')
    result=dict(seed=args.seed, reps=args.reps, cap=args.cap,
                inventory={str(m):counts(m,4) for m in (3,4)},models={})
    for model in MODELS:
        stats, best, target_stats=Counter(),{},{}
        def record(survey,y,ell,h,rep,family,stage,status):
            x=pack(y,ell,h)[0]
            row=survey.describe(x,stage)
            stats['fits']+=1
            stats['capped']+=int(status==0)
            if not row['signed_equations']:
                return
            stats['signed']+=1
            if not row['open_rods']:
                return
            stats['open']+=1
            target_stats[str(h)]=target_stats.get(str(h),0)+1
            m=survey.kernel.m
            data=survey.kernel.evaluate(x)
            end=x[-1]/x[m-1]
            raw=-data['residues'][0].reshape(-1,2)[survey.kernel.corners].sum(axis=1)
            row.update(family=family,rep=rep,target=h,terminal_ratio=float(end),
                       raw=raw.tolist(),target_length=ell.tolist())
            # Record both the best gap and the furthest signed point on each family.
            if min(abs(x[m]),abs(x[m+1]))>1e-10:
                for key in (family,'all'):
                    if key not in best or row['maxgap']<best[key]['maxgap']:
                        best[key]=row
                key='smallest h: '+family
                if key not in best or h<best[key]['target'] or (
                        h==best[key]['target'] and row['maxgap']<best[key]['maxgap']):
                    best[key]=row
                if .5<end<1:
                    stats['inside_terminal_jump_window']+=1
        for f in FAMILIES:
            for rep in range(args.reps):
                stats['evals']+=trace(model,rep,f,args.seed,args.cap,record)
        print(model.name,dict(stats),{tag:(v['maxgap'],v['target']) for tag,v in best.items()},flush=True)
        result['models'][model.name]=dict(stats=dict(stats),best=best,open_by_h=target_stats)
        args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed',type=int,default=28111742)
    parser.add_argument('--reps',type=int,default=4)
    parser.add_argument('--cap',type=int,default=65)
    parser.add_argument('--output',type=type(OUTPUT),default=OUTPUT)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    if args.check:
        exact_kernels()
        result=json.loads(args.output.read_text())
        for model in MODELS:
            best=result['models'][model.name]['best']
            for row in best.values():
                ref=check_rational_point(model,row['parameters'])
                assert np.allclose(ref,row['gaps'],rtol=2e-7,atol=2e-7)
        print('Exact native rod signs and independent raw symmetry/gauge tolerance controls passed.')
    else:
        run(args)
