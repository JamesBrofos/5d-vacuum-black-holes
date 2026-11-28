"""Fit exact projected exterior mass sums while retaining every native gauge."""
import json
from flint import ctx

from ring_dual_spin_search import DATA,SEEDS,dual_values
from ring_implicit_balance_search import fit

OUTPUT=DATA/'ring-dual-moments.json'


def masses(k,data):
    return dual_values(k,data)[:2]


if __name__=='__main__':
    ctx.prec,ctx.cap=512,2
    starts=[('3-0-one3-fixed horizon',DATA/'ring-partial-balances.json','closest',1),
            ('2-one4-coordinate-free horizon',DATA/'ring-implicit-balance-search.json','closest',-1),
            ('3-one4-winding-free horizon',DATA/'ring-implicit-balance-search.json','closest',-1),
            *((f'{i}-{s:+d}',SEEDS,'closest',s) for i in (0,3,4) for s in (-1,1))]
    data=json.loads(OUTPUT.read_text()) if OUTPUT.exists() else dict(models={})
    for j,(name,source,key,sign) in enumerate(starts):
        label=f'{j}-{name}'
        if label in data['models']:
            continue
        original=json.loads(source.read_text())['models'][name]
        row=original['best'][key];m=len(row['gaps']);p=list(map(float,row['parameters']))
        # Keep the original sign even on prior seven-rod seeds.
        sign=1 if p[m+1]/p[m]>0 else -1
        band=(1e-10,.3535) if sign>0 else (-.3535,-1e-10)
        d=fit((name,source,key),'fixed horizon',40,True,target_kind='two projected exterior masses',
              extra_readout=masses,spin_range=band)
        data['models'][label]=d
        OUTPUT.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
        print(label,d['stats'],d['best']['closest']['gaps'],flush=True)
