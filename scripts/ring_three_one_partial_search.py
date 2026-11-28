"""Look for simultaneous three-corner balances in the remaining split seven-rod diagram."""
import argparse
from itertools import combinations
import json

from flint import ctx

from bubble_search import STOP_DIR
from general_rod_search import Discovery, ROOT
from ring_implicit_balance_search import fit


def run(sheet,cap):
    source=ROOT/'data'/f'ring-three-one-turn-{sheet}.json'
    output=ROOT/'data'/f'ring-three-one-partial-{sheet}.json'
    results=json.loads(output.read_text()) if output.exists() else dict(cap=cap,models={})
    assert results['cap']==cap
    limits=(-2.999,-2.0000001) if sheet=='negative' else (-1.9999999,-1.001)
    for seed in ('.56 .72 fixed horizon .04','.56 .72 free horizon .04','.73 .86 fixed horizon .04'):
        for target in combinations(range(4),3):
            if (STOP_DIR/'STOP.json').exists():
                raise Discovery('Shared candidate awaits verification')
            label=seed+' corners '+''.join(str(i+1) for i in target)
            if label in results['models']:
                continue
            solved=fit((seed,source,'closest'),'fixed horizon',cap,True,target_kind=target,
                       spin_range=limits)
            # Record only the start, last point, and descent statistics; the full
            # signed stopping test remains live at every real native evaluation.
            del solved['history']
            row=solved['last']
            solved['max_selected_gap']=max(abs(row['gaps'][i]) for i in target)
            solved['omitted_gap']=row['gaps'][next(i for i in range(4) if i not in target)]
            results['models'][label]=solved
            output.write_text(json.dumps(results,indent=2,allow_nan=False)+'\n')
            print(label,'selected',solved['max_selected_gap'],'other',solved['omitted_gap'],
                  'h',float(row['h']),solved['stats'],flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sheet',choices=('negative','positive'),required=True)
    parser.add_argument('--cap',type=int,default=110)
    args=parser.parse_args()
    ctx.prec,ctx.cap=512,2
    run(args.sheet,args.cap)
