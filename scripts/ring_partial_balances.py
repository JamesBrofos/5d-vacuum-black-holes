"""Fit two interior balance equations, or the outer product, at fixed h."""
import argparse
import json
from pathlib import Path

from flint import ctx

from general_rod_search import ROOT
from ring_implicit_balance_search import fit, OUTPUT as REDUCED
from ring_multiscale_search import OUTPUT as MULTI
from ring_gauge_continuation import OUTPUT as CONTINUATION
from ring_survivor_search import OUTPUT as FIRST


OUTPUT=ROOT/'data/ring-partial-balances.json'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--iterations',type=int,default=85)
    ap.add_argument('--output',type=Path,default=OUTPUT)
    ap.add_argument('--only',type=int,nargs='*')
    ap.add_argument('--terminal',action='store_true',
                    help='Start the two terminal equations at large terminal angular jumps.')
    ap.add_argument('--more-pairs',action='store_true',
                    help='Explore alternate signed sheets for both partial balance pairs.')
    ap.add_argument('--corner-product',action='store_true',
                    help='Impose one balanced corner and equality of exterior products.')
    args=ap.parse_args()
    ctx.prec,ctx.cap=512,2
    jobs=[(name,file,key,target)
          for name,file,key in [('0-one3-fixed horizon',REDUCED,'closest'),
                                ('one3',MULTI,'smallest h: long terminal')]
          for target in ((0,1),(0,2),(1,2),'residue product')]
    if args.terminal:
        jobs=[('one3',MULTI,'smallest h: all linear',(1,2)),
              ('one3-a1',FIRST,'all',(1,2)),
              ('0-one3',CONTINUATION,'smallest h',(1,2))]
        if args.output==OUTPUT:
            args.output=ROOT/'data/ring-terminal-pair-search.json'
    if args.more_pairs:
        starts=[('one3',MULTI,'smallest h: all linear'),
                ('one3-a1',FIRST,'all'),('0-one3-free horizon',REDUCED,'closest'),
                ('0-one3',CONTINUATION,'smallest h')]
        jobs=[(*start,target) for start in starts for target in ((0,1),(0,2))]
        if args.output==OUTPUT:
            args.output=ROOT/'data/ring-alternate-partial-balances.json'
    if args.corner_product:
        starts=[('3-0-one3-fixed horizon',OUTPUT,'closest'),
                ('0-0-one3-fixed horizon',OUTPUT,'closest'),
                ('one3',MULTI,'smallest h: long terminal')]
        jobs=[(*start,f'corner and product {i}') for start in starts for i in range(3)]
        if args.output==OUTPUT:
            args.output=ROOT/'data/ring-corner-product.json'
    result=dict(iterations=args.iterations,models={})
    for i,(name,file,key,target) in enumerate(jobs):
        if args.only is not None and i not in args.only:
            continue
        d=fit((name,file,key),'fixed horizon',args.iterations,edge=args.terminal or args.more_pairs,
              target_kind=target)
        row=d['best']['closest']
        print(i,name,target,d['stats'],row['gaps'],flush=True)
        result['models'][f'{i}-{name}']=d
        args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
