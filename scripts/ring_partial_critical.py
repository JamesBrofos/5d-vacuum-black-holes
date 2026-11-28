"""Enclose constrained critical points of a remaining conical gap at fixed h."""
import argparse
from itertools import combinations
import json
from fractions import Fraction

from flint import arb, arb_mat, arb_series, ctx

from general_rod_search import Diagram, ROOT
from ring_gauge_continuation import GaugeContinuation, unpack
from ring_implicit_balance_search import observables
from ring_partial_surface_search import OUTPUT
from split_ring_interval_control import positive_on_rods


def certify(key,entry=None,quiet=False):
    row=json.loads(OUTPUT.read_text())['models'][key]
    model=Diagram(key,tuple(map(tuple,row['left'])),tuple(map(tuple,row['right'])))
    job=GaugeContinuation(model)
    pair=row['target_kind']
    last=next(i for i in range(3) if i not in pair)
    if entry is None:
        entry=row['best']['closest']
    x=[arb(v) for v in entry['parameters']]
    h=arb(entry['h'])
    m=3
    y0=[x[m],x[m+3],*x[m+4:]]
    ny=len(y0)
    origin=y0+[*x[:m],x[m+1]/x[m]]
    scale=[max(abs(v),arb('1e-4')).mid() for v in origin]
    n=len(origin)
    unit=[[arb(int(i==j)) for j in range(n)] for i in range(n)]
    zero=[arb(0)]*n
    def physical(z):
        v=[p+t*s for p,t,s in zip(origin,z,scale)]
        return v[:ny],(v[ny:-1],h,v[-1])

    def eval_at(z,direction=None):
        if direction is None:
            y,p=physical(z)
            d=job.evaluate(y,p)[0]
        else:
            y,p=physical([arb_series([v,t]) for v,t in zip(z,direction)])
            d=job.kernel.evaluate(unpack(y,*p))
        g=observables(job.kernel,d)
        return [*d['gauges'][0],*(g[i] for i in pair),g[last]]

    def evaluate(z,dep=None):
        direct=eval_at(z)
        jets=[eval_at(z,e) for e in unit]
        J=arb_mat([[v[1] for v in col] for col in jets]).transpose()
        if dep is None:
            def minor(cols):
                ids=[*range(ny),*cols]
                return abs(arb_mat([[J[i,j] for j in ids] for i in range(n-2)]).det()).mid()
            dep=[*range(ny),*max(combinations(range(ny,n),2),key=minor)]
        free=[i for i in range(n) if i not in dep]
        M=arb_mat([[J[i,j] for j in dep] for i in range(n-2)])
        B=arb_mat([[J[i,j] for j in free] for i in range(n-2)])
        T=-M.solve(B)
        tangent=[[T[dep.index(i),a] if i in dep else arb(int(free[a]==i)) for i in range(n)]
                 for a in range(2)]
        multip=M.transpose().solve(arb_mat([[J[n-2,j]] for j in dep]))
        def quadratic(jet):
            # The coefficient of t^2 is one half of the directional Hessian.
            return jet[-1][2]-sum(multip[i,0]*jet[i][2] for i in range(n-2))
        pure=[quadratic(j) for j in jets]
        def along(v):
            return quadratic(eval_at(z,v))
        # Polarization gives e_i^T (H_g - lambda H_F) v_a.
        mixed=[]
        for v in tangent:
            q=along(v)
            mixed.append([along([a+b for a,b in zip(e,v)])-pure[i]-q
                          for i,e in enumerate(unit)])
        grad=[sum(J[n-2,i]*v[i] for i in range(n)) for v in tangent]
        Hess=arb_mat([[sum(tangent[i][p]*mixed[j][p] for p in range(n))
                       for j in range(2)] for i in range(2)])
        aug=arb_mat([[J[i,j] for j in range(n)] for i in range(n-2)]+mixed)
        return dep,[*direct[:-1],*grad],aug,Hess,direct[-1],multip

    z=zero
    dep=None
    for _ in range(16):
        dep,values,A,Hess,g,_=evaluate(z,dep)
        if max(abs(v) for v in values)<arb('1e-100'):
            break
        step=A.solve(arb_mat([[v] for v in values]))
        z=[(v-step[i,0]).mid() for i,v in enumerate(z)]
    dep,F,J,_,g,_=evaluate(z,dep)
    inv=J.inv().mid()
    radius=arb('1e-72') if h<arb('1e-5') else arb('1e-56')
    box=[v+arb(0,radius) for v in z]
    _,_,allJ,Hess,gb,multip=evaluate(box,dep)
    E=arb_mat(unit)-inv*allJ
    c=inv*arb_mat([[v] for v in F])
    for i in range(n):
        norm=sum(abs(E[i,j]) for j in range(n))
        assert norm<arb(1)/2 and abs(c[i,0])+radius*norm<radius
    assert not inv.det().contains(0)
    y,p=physical(box)
    d,raw,gaps,signed=job.evaluate(y,p)
    assert signed and all(v>0 for v in p[0]) and gb>0
    assert not y[0].contains(0) and not p[-1].contains(0)
    assert all(abs(v)<arb('1e-28') for v in d['skew'][0].flat)
    positive_on_rods(job.kernel,d)
    hjet=arb_series([h,h])
    dd=job.kernel.evaluate(unpack([arb_series([v]) for v in y],p[0],hjet,p[-1]))
    gg=observables(job.kernel,dd)
    part=[*dd['gauges'][0],*(gg[i] for i in pair)]
    drift=gg[last][1]-sum(multip[i,0]*v[1] for i,v in enumerate(part))
    assert not Hess.det().contains(0)
    index=(0 if Hess[0,0]>0 else 2) if Hess.det()>0 else 1
    free=[i-ny for i in range(ny,n) if i not in dep]
    if not quiet:
        print(key,'h',h.str(8),'remaining relative',gb.str(16),'raw',raw[last].str(16),
              'free normalized length/spin coordinates',free,
              'Hessian',[[Hess[i,j].str(12) for j in range(2)] for i in range(2)],
              'index',index,'d gap / d(log h)',drift.str(15),
              'signed all open rods; rank full and contraction verified.')
    mid=lambda t:t.mid().str(90,radius=False)
    yy,pp=physical(z)
    return dict(h=entry['h'],parameters=[mid(v) for v in unpack(yy,*pp)],
                relative=gb.str(17),raw=raw[last].str(17),
                derivative=drift.str(17),index=index,monitored=job.stats['monitored'])


def trace(key,end,cap,resume):
    out=ROOT/('data/ring-critical-path-'+('12' if key.startswith('0-') else '13')+'.json')
    prior=json.loads(out.read_text()) if resume else {}
    states=prior.get('states') or [certify(key,quiet=True)]
    trials=prior.get('trials',0)
    factor=arb('.84')
    while len(states)<cap and Fraction(states[-1]['h'])>Fraction(end):
        last=states[-1]
        h=arb(last['h'])
        aim=max(h*factor,arb(end))
        approx=[arb(v) for v in last['parameters']]
        if len(states)>1:
            before=states[-2]
            alpha=(aim/h).log()/(h/arb(before['h'])).log()
            for i,(v,t) in enumerate(zip(approx,before['parameters'])):
                w=arb(t)
                # The primary spin and angular velocity approach one; their
                # differences, the other jumps and the lengths decay as powers.
                offset=arb(int(i in (3,5)))
                if (v-offset)*(w-offset)>0:
                    approx[i]=offset+(v-offset)*((v-offset)/(w-offset))**alpha
                else:
                    approx[i]=v+(v-w)*alpha
        htxt=end if aim.overlaps(arb(end)) else aim.mid().str(64,radius=False)
        entry=dict(h=htxt,parameters=[v.mid().str(90,radius=False) for v in approx])
        trials+=1
        try:
            current=certify(key,entry,True)
        except (AssertionError,ValueError,ArithmeticError,ZeroDivisionError):
            factor=(1+factor)/2
            if factor>arb('.9995'):
                break
            continue
        states.append(current)
        print(key,htxt,current['relative'],current['raw'],current['index'],flush=True)
        out.write_text(json.dumps(dict(key=key,end=end,trials=trials,states=states),indent=2)+'\n')
        factor=max(arb('.76'),1-(1-factor)*arb('1.15'))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--key',required=True)
    parser.add_argument('--path-end',help='Continue the constrained critical points in positive h.')
    parser.add_argument('--cap',type=int,default=95)
    parser.add_argument('--resume',action='store_true')
    args=parser.parse_args()
    ctx.prec,ctx.cap=640,3
    if args.path_end:
        trace(args.key,args.path_end,args.cap,args.resume)
    else:
        certify(args.key)
