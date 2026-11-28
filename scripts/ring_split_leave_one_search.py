"""Search every choice of omitted ordinary corner from a signed split-ring start."""

import argparse
import json

from flint import ctx

from bubble_search import STOP_DIR
from general_rod_search import Discovery, ROOT
from ring_split_gap_monitor import GapMonitor
from ring_implicit_balance_search import fit


def run(source, key, tag, cap):
    ctx.prec, ctx.cap = 512, 2
    entry = json.loads(source.read_text())['models'][key]
    count = len(entry['left']) + len(entry['right'])
    b = entry['left'][-1][0]
    output = ROOT/'data'/f'ring-split-leave-one-{tag}.json'
    settings = dict(source=source.name, key=key, cap=cap)
    results = json.loads(output.read_text()) if output.exists() else dict(settings=settings, models={})
    assert results['settings'] == settings
    for omitted in range(count):
        if (STOP_DIR/'STOP.json').exists():
            raise Discovery('Signed candidate awaits verification')
        label = f'omit {omitted+1}'
        if 'monitored_best' in results['models'].get(label, {}):
            continue
        target = [i for i in range(count) if i!=omitted]
        trackers = []
        def monitored(model):
            tracker = GapMonitor(model)
            trackers.append(tracker)
            return tracker
        stage = fit((key,source,'closest'), 'fixed horizon', cap, True,
                    target_kind=target, spin_range=(-b-.999,-b+.999),job_factory=monitored)
        stage['monitored_best'] = trackers[0].best
        del stage['history']
        results['models'][label] = stage
        temp = output.with_suffix('.tmp')
        temp.write_text(json.dumps(results,indent=2,allow_nan=False)+'\n')
        temp.replace(output)
        last = stage['last']
        print(label, 'selected', max(abs(last['gaps'][i]) for i in target),
              'omitted', last['gaps'][omitted], 'raw', last['raw'],
              'stats', stage['stats'], flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source')
    p.add_argument('key')
    p.add_argument('tag')
    p.add_argument('--cap', type=int, default=130)
    args=p.parse_args()
    run(ROOT/'data'/args.source, args.key, args.tag, args.cap)
