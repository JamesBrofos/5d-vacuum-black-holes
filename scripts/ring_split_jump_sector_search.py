"""Search the signed native sheet in the remaining winding and first spatial-jump sectors."""
import argparse
import json
from pathlib import Path

from flint import arb,ctx

from bubble_search import STOP_DIR
from general_rod_search import Discovery,ROOT
from ring_implicit_balance_search import fit,observables


def starts(kind):
    selected={}
    def offer(label,entry,row):
        left,right=entry['left'],entry['right']
        b=left[-1][0]
        if kind=='six' and b<3 or kind=='two' and b==1:
            return
        m=len(left)+len(right)
        vals=list(map(float,row['parameters']))
        rho=vals[m+1]/vals[m]
        diff=rho+b
        if not .0001<abs(diff)<.999 or not .00009<float(row['h'])<.02:
            return
        turn=0 if kind=='six' else right[-1][0]-b
        key=f'{b},{turn},{1 if diff>0 else -1}'
        score=max(abs(float(v)) for v in row['gaps'])
        if key not in selected or selected[key][0]>score:
            selected[key]=(score,dict(left=left,right=right,source=label,best={'closest':dict(row,target=row['h'])}))
    for key,entry in json.loads((ROOT/'data'/f'ring-split-winding-{kind}.json').read_text())['runs'].items():
        if 'interior' in entry['best']:
            offer('winding '+key,entry,entry['best']['interior'])
    suffix='six' if kind=='six' else 'two-each'
    for key,entry in json.loads((ROOT/'data'/f'ring-split-refined-{suffix}.json').read_text())['models'].items():
        offer('refined '+key,entry,entry['best']['closest'])
    return {k:s[1] for k,s in selected.items()}


def run(kind,cap):
    seeds=starts(kind)
    seedfile=ROOT/'.git'/f'rings-jump-sector-{kind}-seeds.json'
    seedfile.write_text(json.dumps(dict(models=seeds)))
    outfile=ROOT/'data'/f'ring-split-jump-sector-{kind}.json'
    data=json.loads(outfile.read_text()) if outfile.exists() else dict(cap=cap,models={})
    assert data['cap']==cap
    for key,entry in sorted(seeds.items(),key=lambda kv:tuple(map(int,kv[0].split(',')))):
        b,turn,side=map(int,key.split(','))
        targets=([-1.06] if b==2 else [1+(b-2)*.12,1+(b-2)*.64])
        for target in targets:
            chain=(key,seedfile,'closest')
            for weight in (.04,.4,2.5):
                label=f'{key} z={target:.4g} corner weight={weight}'
                if (STOP_DIR/'STOP.json').exists():
                    raise Discovery('Shared candidate awaits verification')
                if label not in data['models']:
                    def read(k,d):
                        jump=d['up'][0,1,1]/d['lengths'][0][0]
                        return [(jump-arb(str(target)))/max(1,abs(target)),*[weight*g for g in observables(k,d)]]
                    initial_h=float(entry['best']['closest']['h'])
                    ans=fit(chain,'free horizon',cap,True,target_kind='positive-length jump sector',
                            extra_readout=read,spin_range=tuple(sorted((-b+side*.00005,-b+side*.9995))),
                            horizon_range=(min(.001,initial_h*.999),.02001))
                    ans['initial_source']=entry['source']
                    ans['jump_target']=target
                    ans['gap_weight']=weight
                    for item in (ans['start'],ans['last'],ans['best']['closest']):
                        p=item['parameters']
                        m=len(ans['left'])+len(ans['right'])
                        item['first_jump']=float(p[m+5])/float(p[0])
                    data['models'][label]=ans
                    outfile.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
                    row=ans['last']
                    print(label,'jump',row['first_jump'],'h',float(row['h']),
                          'gap',max(map(abs,row['gaps'])),ans['stats'],flush=True)
                chain=(label,outfile,'closest')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--kind',choices=('six','two'),required=True)
    p.add_argument('--cap',type=int,default=65)
    args=p.parse_args()
    ctx.prec,ctx.cap=512,2
    run(args.kind,args.cap)
