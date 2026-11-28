"""Continue split-ring gauges toward a short horizon, keeping or shrinking the axes."""

import argparse
import json

from flint import arb, ctx

from general_rod_search import Diagram, ROOT
from ring_implicit_balance_search import summary
from ring_split_gap_monitor import GapMonitor
from split_ring_interval_control import positive_on_rods


def track(model, row, mode, end_h, cap):
    m = len(model.left) + len(model.right)
    pt = [arb(str(v)) for v in row['parameters']]
    ell = pt[:m]
    h0 = arb(str(row['h']))
    ratio = pt[m+1]/pt[m]
    winding = model.left[-1][0]
    def geometry(position):
        scale = (end_h/h0)**arb(str(position))
        powers = {'fixed lengths': [0]*m, 'collapse together': [1]*m,
                  'successive scales': [arb('1.3'),*([arb('.8')]*(m-2)),arb('.45')],
                  'outer axes fixed': [0,*([1]*(m-2)),0]}
        local_ratio = (-winding+(ratio+winding)*scale.sqrt()
                       if mode=='successive scales' else ratio)
        return [v*scale**a for v,a in zip(ell,powers[mode])], h0*scale, local_ratio

    job = GapMonitor(model)
    pos, step = 0., .024
    params = geometry(pos)
    y, data, raw, gaps, signed = job.correct([pt[m], pt[m+3], *pt[m+4:]], params)
    trajectory = []
    while True:
        all_open = False
        if signed and all(abs(v)<arb('1e-30') for v in data['skew'][0].flat):
            try:
                positive_on_rods(job.kernel,data)
                all_open = True
            except ValueError:
                pass
        r = data['residues'][0]
        trajectory.append(dict(fraction=pos, h=float(params[1]), largest_axis=float(max(params[0])),
                               all_open=all_open, smaller_left=bool(-r[0]<r[-1]),
                               raw=list(map(float,raw)), relative=list(map(float,gaps))))
        if pos == 1 or len(trajectory) >= cap:
            break
        while step > 1e-6:
            ahead = min(1., pos+step)
            new = geometry(ahead)
            try:
                guess = job.predict(y,params,new)
                corrected = job.correct(guess,new)
                break
            except (ZeroDivisionError,ArithmeticError,ValueError):
                job.stats['rejected'] += 1
                step *= .5
        else:
            break
        pos, params = ahead, new
        y, data, raw, gaps, signed = corrected
        step = min(.1, step*1.22)
    return dict(left=model.left, right=model.right, monitored_best=job.best,
                stats=dict(job.stats), reached=pos==1, trajectory=trajectory,
                last=summary(y,params,raw,gaps))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('model')
    p.add_argument('--end-h', default='1e-7')
    p.add_argument('--cap', default=160, type=int)
    args = p.parse_args()
    ctx.prec, ctx.cap = 576, 2
    out = ROOT/'data'/f'ring-split-edge-{args.model}.json'
    settings = dict(end_h=args.end_h, cap=args.cap)
    data = json.loads(out.read_text()) if out.exists() else dict(settings=settings,models={})
    assert data['settings'] == settings
    for region in ('open', 'first-jump'):
        source = ROOT/'data'/f'ring-split-minimax-{args.model}-{region}.json'
        entry = json.loads(source.read_text())['models']
        key = 'smaller left in jump window' if region == 'first-jump' else 'smaller left'
        rows = [stage['monitored_best'][key] for stage in entry.values()
                if key in stage.get('monitored_best',{})]
        row = min(rows,key=lambda r:max(map(abs,r['gaps'])))
        model = Diagram(args.model,tuple(map(tuple,entry['seed']['left'])),
                        tuple(map(tuple,entry['seed']['right'])))
        for mode in ('fixed lengths','collapse together','successive scales','outer axes fixed'):
            label = f'{region} {mode}'
            if label in data['models']:
                continue
            result = track(model,row,mode,arb(args.end_h),args.cap)
            data['models'][label] = result
            temp = out.with_suffix('.tmp')
            temp.write_text(json.dumps(data, indent=2, allow_nan=False)+'\n')
            temp.replace(out)
            last = result['trajectory'][-1]
            print(label, result['stats'], last, flush=True)
