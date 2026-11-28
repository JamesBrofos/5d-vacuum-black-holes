"""Search the signed variety subject to simultaneous projected terminal conditions."""
import argparse
import json

from flint import arb,ctx

from general_rod_search import Diagram, Kernel, ROOT
from ring_gauge_continuation import OUTPUT as PATH
from ring_implicit_balance_search import fit,terminal_margins,terminal_time_margins
from ring_multiscale_search import OUTPUT as INITIAL
from ring_survivor_search import OUTPUT as FIRST


OUTPUT=ROOT/'data/ring-terminal-guards.json'
STARTS=[('0-one3',PATH,'smallest h'),('one3',INITIAL,'smallest h: all linear'),
        ('one3-a1',FIRST,'all'),('one4-coordinate',INITIAL,'all'),
        ('one4-winding',INITIAL,'all')]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--time',action='store_true',help='Include retained time value and minor.')
    parser.add_argument('--resume',action='store_true',help='Resume from previously completed fits.')
    args=parser.parse_args()
    ctx.prec,ctx.cap=512,2
    output=ROOT/'data/ring-terminal-time-guards.json' if args.time else OUTPUT
    starts=([('0-0',OUTPUT,'closest'),('1-0',OUTPUT,'closest'),
             ('1-1',OUTPUT,'closest'),STARTS[-2],STARTS[-1]] if args.time else STARTS)
    data=json.loads(output.read_text()) if args.resume and output.exists() else dict(models={})
    for index,seed in enumerate(starts):
        for stage,weight in enumerate((.00003,.04)):
            name=f'{index}-{stage}'
            if name in data['models']:
                seed=(name,output,'closest')
                continue
            target=f'terminal guards {"time " if args.time else ""}{weight}'
            d=fit(seed,'free horizon',65,True,target)
            model=Diagram(seed[0],tuple(map(tuple,d['left'])),tuple(map(tuple,d['right'])))
            k=Kernel(model)
            best=d['best']['closest']
            x=[arb(t) for t in best['parameters']]
            readout=terminal_time_margins if args.time else terminal_margins
            m=readout(k,k.evaluate(x))
            d['pressure_margins']=list(map(float,m[k.m:]))
            data['models'][name]=d
            output.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
            print(name,d['stats'],float(best['h']),best['gaps'],d['pressure_margins'],flush=True)
            seed=(name,output,'closest')


if __name__=='__main__':
    main()
