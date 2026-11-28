"""Prescribe the terminal jumps at the rational target geometry, varying split and spin."""
import json
from math import log

from flint import arb,arb_mat,arb_series,ctx

from general_rod_search import Diagram,ROOT
from ring_gauge_continuation import GaugeContinuation,unpack
from split_ring_interval_control import positive_on_rods

SOURCE=ROOT/'data/ring-terminal-scalar.json'
OUTPUT=ROOT/'data/ring-terminal-jump-fit.json'


def path(name,entry):
    row=entry['best']['smallest h']
    x=[arb(t) for t in row['parameters']]
    h,s,S=arb(1)/10**6,arb(1)/9999,arb(1)/2499
    e=S-s
    k=Diagram(name,tuple(map(tuple,entry['left'])),tuple(map(tuple,entry['right'])))
    job=GaugeContinuation(k)
    yf,za=x[-2],x[-1]/x[2]
    spin=x[4]/x[3]
    y=[x[3],x[6],*x[7:-2],(x[0]/(s-x[0])).log(),(spin/arb('.001')).asinh()]
    def upper(t):
        return (yf*(-arb(2)/(125*yf))**t,e*(za+(arb(31)/32-za)*t))

    def evaluate(Y,jumps,jets=False):
        D=s/(1+(-Y[-2]).exp())
        spin=arb('.0005')*(Y[-1].exp()-(-Y[-1]).exp())
        base=[*Y[:-2],*jumps]
        params=([D,s-D,e],h,spin)
        if jets:
            return job.evaluate(base,params,True)
        data,raw,gaps,signs=job.evaluate(base,params)
        return data,raw,gaps,signs,unpack(base,*params)

    def jac(Y,p):
        jets=[[arb_series([v,int(i==j)]) for j,v in enumerate(Y)] for i in range(len(Y))]
        return arb_mat([[f[1] for f in evaluate(jet,p,True)] for jet in jets]).transpose()

    def correct(Y,p):
        for _ in range(16):
            if abs(Y[-1])>18 or abs(Y[-2])>65:
                raise ValueError('Variation left the chart bounds')
            data,raw,gaps,signs,point=evaluate(Y,p)
            g=data['gauges'][0]
            norm=max(abs(v) for v in g)
            if norm<arb('1e-42'):
                if not signs or any(abs(v)>arb('1e-26') for v in data['skew'][0].flat):
                    raise ValueError('Left the signed variety')
                positive_on_rods(job.kernel,data)
                return Y,raw,gaps,point,data
            step=jac(Y,p).solve(arb_mat([[v] for v in g]))
            for stepindex in range(11):
                new=[(v-step[i,0]/2**stepindex).mid() for i,v in enumerate(Y)]
                if abs(new[-1])>18 or abs(new[-2])>65:
                    continue
                d=evaluate(new,p)[0]
                if max(abs(v) for v in d['gauges'][0])<norm:
                    Y=new
                    break
            else:
                break
        raise ArithmeticError('Stalled')
    t=0.
    dt=.04
    y,rr,gg,point,data=correct(y,upper(0))
    steps=0
    while steps<130 and t<1:
        nt=min(1.,t+dt)
        p=upper(t)
        newp=upper(nt)
        jet=[arb_series([a,b-a]) for a,b in zip(p,newp)]
        dg=evaluate([arb_series([v]) for v in y],jet,True)
        dy=jac(y,p).solve(arb_mat([[v[1]] for v in dg]))
        yn=[(v-dy[i,0]).mid() for i,v in enumerate(y)]
        try:
            new=correct(yn,newp)
        except (ValueError,ArithmeticError,ZeroDivisionError) as exc:
            job.stats['backtracks']+=1
            job.stats[type(exc).__name__+': '+str(exc)[:60]]+=1
            dt/=2
            if dt<2e-6:
                break
            continue
        y,rr,gg,point,data=new
        steps+=1
        t=nt
        dt=min(.12,dt*1.24)
    row=dict(parameters=[v.mid().str(85,radius=False) for v in point],h='0.000001',target='0.000001',
             gaps=list(map(float,gg)),raw=list(map(float,rr)))
    return dict(left=k.left,right=k.right,progress=t,stats=dict(job.stats,accepted=steps),
                best={'closest':row},terminal_time=float(point[-2]),z=float(point[-1]/e),
                exterior_time=float(-data['lo'][0,-1,0]))


if __name__=='__main__':
    ctx.prec,ctx.cap=512,2
    entries=json.loads(SOURCE.read_text())['models']
    result=dict(models={})
    for key in ('0-0','0-1','0-2','0-3'):
        d=path(key,entries[key])
        result['models'][key]=d
        OUTPUT.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
        print(key,d['progress'],d['stats'],d['terminal_time'],d['z'],d['exterior_time'],flush=True)
