"""Search for signed native solutions of two projected angular masses and unit total corner ratio."""
import argparse
import json
from math import prod

from flint import ctx

from ring_dual_spin_search import DATA, dual_values
from ring_implicit_balance_search import fit


TARGET='two projected exterior masses and unit product'
BASE=DATA/'ring-dual-moments.json'
OTHER=DATA/'ring-partial-balances.json'


def values(k,data):
    r=data['residues'][0]
    left=prod(-r[2*i] for i in k.corners)
    right=prod(r[2*i+1] for i in k.corners)
    return [*dual_values(k,data)[:2],(left-right)/(left+right)]


def search(cap,free):
    ctx.prec,ctx.cap=512,2
    output=DATA/('ring-dual-product-free.json' if free else 'ring-dual-product.json')
    result=json.loads(output.read_text()) if output.exists() else dict(iterations=cap,models={})
    starts=[(BASE,k) for k in json.loads(BASE.read_text())['models']]
    starts.extend((OTHER,k) for k,d in json.loads(OTHER.read_text())['models'].items()
                  if d['target_kind']=='residue product')
    for idx,(source,label) in enumerate(starts):
        key=f'{idx}-{label}'
        if key in result['models']:
            continue
        entry=json.loads(source.read_text())['models'][label]
        par=list(map(float,entry['best']['closest']['parameters']))
        m=len(entry['right'])
        sign=1 if par[m+1]/par[m]>0 else -1
        band=(1.e-12,.354) if sign>0 else (-.354,-1.e-12)
        out=fit((label,source,'closest'),'free horizon' if free else 'fixed horizon',cap,True,
                target_kind=TARGET,extra_readout=values,spin_range=band)
        result['models'][key]=out
        output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
        print(key,out['stats'],out['best']['closest']['gaps'],flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cap',type=int,default=70)
    parser.add_argument('--free',action='store_true')
    args=parser.parse_args()
    search(args.cap,args.free)
