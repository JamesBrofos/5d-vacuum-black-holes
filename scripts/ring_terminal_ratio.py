"""Try to reverse the conical period comparison on the two last corners."""
import argparse
import json
from math import prod

from flint import ctx

from general_rod_search import ROOT
from ring_gauge_continuation import OUTPUT as PATH
from ring_implicit_balance_search import fit, OUTPUT as DIRECT
from ring_multiscale_search import OUTPUT as MULTI
from ring_partial_balances import OUTPUT as PARTIAL
from ring_survivor_search import OUTPUT as FIRST

OUTPUT=ROOT/'data/ring-terminal-ratio.json'
SOURCES=[('3-0-one3-fixed horizon',PARTIAL,'closest'),
         ('0-one3-free horizon',DIRECT,'closest'),
         ('one3',MULTI,'smallest h: all linear'),
         ('one3-a1',FIRST,'all'),
         ('0-one3',PATH,'smallest h'),
         ('one3',MULTI,'smallest h: long terminal'),
         ('one4-coordinate',MULTI,'all'),('one4-winding',MULTI,'all')]


def ratio(gaps):
    return prod((1+v)/(1-v) for v in gaps[-2:])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--iterations',type=int,default=45)
    args=p.parse_args()
    ctx.prec,ctx.cap=512,2
    result=dict(iterations=args.iterations,models={})
    for mode in ('fixed horizon','free horizon'):
        for i,source in enumerate(SOURCES):
            name=f'{i}-{source[0]}-{mode}'
            d=fit(source,mode,args.iterations,edge=True,target_kind='terminal product below one')
            result['models'][name]=d
            OUTPUT.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
            row=d['best']['closest']
            print(name,d['stats'],float(row['h']),ratio(row['gaps']),row['gaps'],flush=True)


if __name__=='__main__':
    main()
