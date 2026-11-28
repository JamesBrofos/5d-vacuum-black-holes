"""Continue the two remaining one-sided seven-rod charts with a positive second spatial jump."""
import argparse
import json
from pathlib import Path

from flint import arb,ctx

from general_rod_search import Diagram,ROOT
from ring_gauge_continuation import GaugeContinuation
from ring_implicit_balance_search import fit,observables


def prefix(k,data):
    h,d,a,b,e=data['lengths'][0]
    x,s,S=d+a,d+a+b,d+a+b+e
    c=-1 if k.diagram.right[1]==(1,0) else 1
    potentials=data['up'][0]
    u=c*potentials[3,1]/a
    t=-1-potentials[4,1]/b
    z=potentials[5,1]/e
    te=(b*t+a*u*(c-t))/(a+b)
    a0=(e-b*(1-z)*t)/(b+e)
    m=((b+e-a*u)*a0-a*c*u*(1-z))/(a+b+e)
    q=-2*data['residues'][0,-2]
    G=a*(1+(1+c)*u)+b*(1+t)
    G+=d*data['mats'][0,2,5,2,2]+x*data['mats'][0,3,5,2,2]
    M=S*m+s*(1-z)*te-e
    gamma=potentials[1,1]*potentials[0,0]
    return u,z,(G+q*M+gamma/32)/S


def seeds():
    selected={}
    for source in ('ring-dual-partial','ring-dual-seeds','ring-dual-multistart','ring-dual-product','ring-dual-spin-search','ring-gauge-continuation'):
        path=ROOT/'data'/(source+'.json')
        if not path.exists():continue
        for name,entry in json.loads(path.read_text())['models'].items():
            directions=entry.get('right',[])
            if len(directions)!=4:continue
            row=entry['best'].get('closest')
            if row is None:continue
            p=list(map(float,row['parameters']))
            if not .0001<=float(row['target'])<=.00854:continue
            c=-1 if directions[1]==[1,0] else 1
            if c==1 and directions[1]!=[1,2]:continue
            u=c*p[11]/p[1]
            sign=1 if p[4]*p[5]>0 else -1
            key=(c,sign)
            cost=(u,-max(map(abs,map(float,row['gaps']))))
            if key not in selected or cost>selected[key][0]:
                selected[key]=(cost,(name,path,'closest'),directions)
    return selected


def run(args):
    ctx.prec,ctx.cap=512,2
    starts=seeds()
    out=dict(settings={k:v for k,v in vars(args).items() if k!='output'},models={})
    if args.output.exists():out=json.loads(args.output.read_text())
    for (c,sign),(_,seed,shape) in sorted(starts.items()):
        band=(.0000001,.3534) if sign>0 else (-.3534,-.0000001)
        for target in (.035,.18,.48):
            chain=seed
            for stage in ('jump','deficit','balance'):
                label=f'{c} {sign} {target} {stage}'
                if label in out['models']:
                    chain=(label,args.output,'closest');continue
                def read(k,data):
                    u,z,p=prefix(k,data)
                    gaps=observables(k,data)
                    if stage=='jump':return [u-target,*[arb('.03')*g for g in gaps]]
                    if stage=='deficit':return [u-target,p+arb('.05'),*[arb('.08')*g for g in gaps]]
                    return [*gaps,arb('.25')*(u-target)]
                ans=fit(chain,'free horizon',args.cap,True,target_kind='positive jump '+stage,
                        extra_readout=read,spin_range=band,horizon_range=(.0001,.00854))
                diag=Diagram(label,(),tuple(map(tuple,shape)))
                survey=GaugeContinuation(diag)
                for row in (ans['best']['closest'],ans['last']):
                    p=[arb(str(v)) for v in row['parameters']]
                    dat,_,_,_=survey.evaluate([p[4],p[7],*p[8:]],(p[:4],arb(row['h']),p[5]/p[4]))
                    u,z,comp=prefix(survey.kernel,dat)
                    row['u'],row['z'],row['compensated_margin_per_length']=float(u),float(z),float(comp)
                ans['stats']['monitored']+=survey.stats['monitored']
                ans['source']=str(chain[1].name)+' / '+chain[0]
                out['models'][label]=ans
                args.output.write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
                row=ans['last']
                print(label,row['u'],row['z'],row['compensated_margin_per_length'],max(map(abs,row['gaps'])),flush=True)
                chain=(label,args.output,'closest')


if __name__=='__main__':
    pp=argparse.ArgumentParser(description=__doc__)
    pp.add_argument('--cap',type=int,default=60)
    pp.add_argument('--output',type=Path,required=True)
    run(pp.parse_args())
