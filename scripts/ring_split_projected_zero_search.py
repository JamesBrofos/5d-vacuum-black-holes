"""Descend along the signed native seven-rod sheet with exactly zero horizon-direction spin."""
import argparse
import json
from pathlib import Path

from flint import ctx

from bubble_search import STOP_DIR
from general_rod_search import Discovery,ROOT
from ring_implicit_balance_search import fit


def run(kind,cap):
    data=ROOT/'data'
    source=json.loads((data/f'ring-split-winding-{kind}.json').read_text())
    seeds={}
    rejected=[]
    for key,entry in source['runs'].items():
        b,turn,side=map(int,key.split(','))
        if side:
            continue
        best=entry['best'].get('interior')
        if best is None:
            rejected.append(key)
            continue
        best=dict(best,target=best['h'])
        seeds[key]=dict(left=entry['left'],right=entry['right'],best={'closest':best},winding=b,turn=turn)
    seedfile=data/f'ring-split-zero-seeds-{kind}.json'
    seedfile.write_text(json.dumps(dict(models=seeds,unavailable=rejected),indent=2)+'\n')
    outfile=data/f'ring-split-zero-refined-{kind}.json'
    out=json.loads(outfile.read_text()) if outfile.exists() else dict(cap=cap,runs={},unavailable=rejected)
    assert out['cap']==cap
    for key,entry in seeds.items():
        for mode in ('fixed horizon','free horizon'):
            label=key+' '+mode
            if label in out['runs']:
                continue
            if (STOP_DIR/'STOP.json').exists():
                raise Discovery('Shared candidate awaits verification')
            out['runs'][label]=fit((key,seedfile,'closest'),mode,cap,True,
                horizon_range=(.001,.0199),fixed_ratio=-entry['winding'])
            outfile.write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
            result=out['runs'][label]
            print(label,result['stats'],max(map(abs,result['best']['closest']['gaps'])),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--kind',choices=('three','two'),required=True)
    p.add_argument('--cap',type=int,default=100)
    args=p.parse_args()
    ctx.prec,ctx.cap=512,2
    run(args.kind,args.cap)
