"""Refine two-spin split rings on the exact lower-gauge sheet with prescribed spin cancellation."""
import argparse
import json

from flint import ctx

from general_rod_search import ROOT
from ring_implicit_balance_search import fit
from ring_split_cancellation_search import layout


def run(kind, cap):
    data = ROOT/'data'
    source = data/f'ring-split-cancellation-{kind}.json'
    seeds = data/f'ring-split-seeds-{kind}.json'
    output = data/f'ring-split-refined-{kind}.json'
    survey = json.loads(source.read_text())['models']
    selected = {}
    for b in (1,2,3):
        diagram = layout(b,kind)
        for side in (-1,1):
            rows = []
            for key,entry in survey.items():
                r = entry['best'].get('target region')
                if key.startswith(f'{b}-') and r is not None:
                    m = len(diagram.left)+len(diagram.right)
                    ratio = r['parameters'][m+1]/r['parameters'][m]
                    if side*(ratio+b)>0:
                        rows.append((r['maxgap'],key,r))
            if rows:
                _,key,r = min(rows)
                selected[key]=dict(left=diagram.left,right=diagram.right,b=b,side=side,
                                   best={'closest':r})
    seeds.write_text(json.dumps({'models':selected},indent=2)+'\n')
    result=json.loads(output.read_text()) if output.exists() else dict(cap=cap,models={})
    assert result['cap']==cap
    for key,entry in selected.items():
        b,side=entry['b'],entry['side']
        band=sorted([-b+side*.49,-b+side*.0005])
        for mode in ('fixed horizon','free horizon'):
            label=key+' '+mode
            if label in result['models']:
                continue
            out=fit((key,seeds,'closest'),mode,cap,True,spin_range=band,horizon_range=(.0001,.0199))
            result['models'][label]=out
            output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
            print(label,out['stats'],out['best']['closest']['gaps'],flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kind',required=True,choices=('six','three-left','two-each'))
    parser.add_argument('--cap',type=int,default=52)
    args=parser.parse_args()
    ctx.prec,ctx.cap=512,2
    run(args.kind,args.cap)
