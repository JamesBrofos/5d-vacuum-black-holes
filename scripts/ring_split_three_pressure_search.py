"""Target the two exterior corners and the second smaller-side corner simultaneously."""

import argparse
import json

import numpy as np
from scipy.optimize import least_squares

from bubble_search import STOP_DIR
from general_rod_search import Discovery, ROOT
from ring_split_count_search import MODELS, SplitSurvey
from ring_survivor_search import chart


class TripleSurvey(SplitSurvey):
    def __init__(self, model, cap):
        super().__init__(model, cap)
        self.triple = None
        self.indices=[0,1,self.kernel.m-1]

    def record(self, x, data, label):
        row=super().record(x,data,label)
        if row is None or not row['signed'] or max(row['gauge'],row['skew'])>=1e-8:
            return row
        if not 0<row['h']<.02 or not -data['residues'][0,0]<data['residues'][0,-1]:
            return row
        selected=max(abs(row['gaps'][i]) for i in self.indices)
        if self.triple and selected>=self.triple['selected']:
            return row
        full=self.kernel.evaluate(x, extra=True)
        if np.max(abs(full['skew']))>=1e-8 or not all(self.kernel.signatures(full)):
            return row
        rr=data['residues'][0]
        pair=rr.reshape(self.kernel.k,2)[self.kernel.corners]
        self.triple=dict(row,selected=selected,raw=(-pair.sum(axis=1)).tolist(),
                         outer=[float(-2*rr[0]),float(2*rr[-1])])
        return row

    def equations(self, q, weight, guard):
        physical=chart(q)
        d=self.kernel.evaluate(physical)
        if not np.iscomplexobj(q):
            self.monitor(physical[0],d)
        r=d['residues'].reshape(len(physical),self.kernel.k,2)
        lower=r[:,:-1,1]
        gauge=d['gauges'].reshape(len(physical),-1,2)/np.sqrt(1+4*lower[:,:,None]**2)
        native=r[:,np.array(self.kernel.corners)[self.indices]]
        denom=np.sqrt(1e-30+(native**2).sum(axis=2))
        conical=native.sum(axis=2)/denom
        target=r.reshape(len(physical),-1)*self.kernel.expected
        negative=np.where(target.real<0,target/np.sqrt(1+target**2),0.)
        P,terminal=-2*r[:,0,0],2*r[:,-1,1]
        def positive_part(v):
            return np.where(v.real>0,v,0)
        guards=[positive_part(P-terminal)/(1+np.sqrt(1+P*P)+np.sqrt(1+terminal*terminal))]
        if guard:
            guards.extend((positive_part(2-P),positive_part(7-terminal)/7))
        return np.column_stack((gauge.reshape(len(physical),-1),weight*conical,negative,*guards))


def trial(model,row,i,cap):
    m=len(model.left)+len(model.right)
    sv=TripleSurvey(model, cap)
    x=np.array(row['parameters'],dtype=float)
    ell=x[:m]
    b=model.left[-1][0]
    q=np.r_[np.log(ell),np.log(x[m]),x[m+1]/x[m],np.log(row['h']),x[m+3],x[m+4:]/ell.repeat(2)]
    side=np.sign(q[m+1]+b)
    spin_range=sorted([-b+side*.0000001,-b+side*.9999999])
    lo=np.r_[np.full(m,np.log(.000002)),np.log(.0002),spin_range[0],np.log(.0002),-100.,np.full(2*m,-3000.)]
    hi=np.r_[np.full(m,np.log(10.)),np.log(3.),spin_range[1],np.log(.019999),100.,np.full(2*m,3000.)]
    q=np.clip(q,lo+1e-9,hi-1e-9)
    geom=np.arange(len(q)) if i%3 else np.delete(np.arange(len(q)),m+2)
    family=np.r_[m,m+3,np.arange(m+4,len(q))]
    def solve(point, variables, weight):
        def fn(values):
            values=np.atleast_2d(values)
            packed=np.broadcast_to(point,(len(values),len(point))).astype(values.dtype,copy=True)
            packed[:,variables]=values
            return sv.equations(packed,weight,i%2==0)
        delta=np.eye(len(variables))*1e-22j
        sol=least_squares(lambda v:fn(v)[0],point[variables],jac=lambda v:fn(v+delta).imag.T/1e-22,
                          bounds=(lo[variables],hi[variables]),max_nfev=cap,x_scale='jac',
                          xtol=3e-13,ftol=3e-13,gtol=3e-13)
        next_point=point.copy()
        next_point[variables]=sol.x
        return next_point
    for w in (.06,.5,2.):
        q=solve(q,geom,w)
        exact_start=solve(q,family,0.)
        sv.monitor(chart(exact_start)[0],sv.kernel.evaluate(chart(exact_start)))
        if sv.triple and sv.triple['selected']<1e-11:
            break
        if w==.06 or i%2:
            q=exact_start
    return dict(closest=sv.closest, triple=sv.triple, monitored=sv.stopchecks)


def run(model, count, cap):
    source=json.loads((ROOT/'data'/f'ring-split-count-{model.name}.json').read_text())
    seeds=sorted(((int(k),r['closest']) for k,r in source['runs'].items() if r['closest']),
                 key=lambda pair:(pair[0]%4,pair[1]['maxgap']))
    output=ROOT/'data'/f'ring-split-three-pressure-{model.name}.json'
    data=json.loads(output.read_text()) if output.exists() else dict(cap=cap,left=model.left,right=model.right,runs={})
    assert data['cap']==cap
    for i,(j,row) in enumerate(seeds[:count]):
        if (STOP_DIR/'STOP.json').exists():
            raise Discovery('Candidate awaits verification')
        if str(j) in data['runs']:
            continue
        fit=trial(model,row,i,cap)
        data['runs'][str(j)]=fit
        tmp=output.with_suffix('.tmp')
        tmp.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
        tmp.replace(output)
        print(model.name,j,fit['monitored'],fit['triple'] and fit['triple']['selected'],flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('model',choices=[m.name for m in MODELS])
    p.add_argument('--count',type=int,default=40)
    p.add_argument('--cap',type=int,default=240)
    a=p.parse_args()
    run(next(m for m in MODELS if m.name==a.model),a.count,a.cap)
