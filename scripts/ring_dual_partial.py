"""Target all but one corner on the seven-rod returns with nonzero relative spin."""
from itertools import combinations
import json

from flint import ctx
from general_rod_search import ROOT
from ring_dual_spin_search import SEEDS
from ring_implicit_balance_search import fit,OUTPUT as PREVIOUS


OUTPUT=ROOT/'data/ring-dual-partial.json'


def run():
    ctx.prec,ctx.cap=512,2
    result=json.loads(OUTPUT.read_text()) if OUTPUT.exists() else dict(iteration_cap=55,models={})
    starts=[]
    for i,model in ((3,'2-one4-coordinate-free horizon'),(4,'3-one4-winding-free horizon')):
        d=json.loads(PREVIOUS.read_text())['models'][model]
        x=list(map(float,d['best']['closest']['parameters']))
        sign=1 if x[5]/x[4]>0 else -1
        starts.extend([(model,PREVIOUS,'closest',4,sign),(f'{i}-{-sign:+d}',SEEDS,'closest',4,-sign)])
    for model,source,slot,m,sign in starts:
        # The two triples containing the first two corners are tried first.
        for triple in combinations(range(m),m-1):
            name=model+' '+''.join(str(i+1) for i in triple)
            if name in result['models']:
                continue
            band=(1e-10,.3535) if sign>0 else (-.3535,-1e-10)
            d=fit((model,source,slot),'fixed horizon',55,True,target_kind=triple,spin_range=band)
            result['models'][name]=d
            OUTPUT.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
            row=d['best']['closest']
            print(name,sign,d['stats'],row['gaps'],flush=True)


if __name__=='__main__':
    run()
