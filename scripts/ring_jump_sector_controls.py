"""Replay completed jump-target stages, with native certificates for the nearest actual sectors."""
import json

from bubble_search import check_rational_point
from general_rod_search import Diagram, ROOT
from ring_gauge_interval import certify


def verify(kind):
    stages = json.loads((ROOT/'data'/f'ring-split-jump-sector-{kind}.json').read_text())['models']
    sector = []
    for key,stage in stages.items():
        b = stage['left'][-1][0]
        row = stage['last']
        z = row['first_jump']
        if b == 2 and z < -1 or b >= 3 and 1 < z < b-1:
            sector.append((key,stage))
        assert stage['iterations'] == 65
    score = lambda pair: max(map(abs,pair[1]['last']['gaps']))
    best = min(stages.items(), key=score)
    actual = min(sector, key=score)
    print(kind,'stages',len(stages),'monitored',sum(s['stats']['monitored'] for s in stages.values()),
          'actual sector',len(sector),'overall and actual minima',score(best),score(actual))
    for key,stage in dict([best,actual]).items():
        row = stage['last']
        model = Diagram(kind+' jump '+key,tuple(map(tuple,stage['left'])),tuple(map(tuple,stage['right'])))
        native_gaps = check_rational_point(model,row['parameters'])
        assert max(abs(a-b) for a,b in zip(native_gaps,row['gaps'])) < 1e-10
        data, _ = certify(model,row)
        jump = data['up'][0,1,1]/data['lengths'][0,0]
        assert abs(float(jump)-row['first_jump']) < 1e-12
        print(key,'jump',jump.str(10),'max relative gap',max(map(abs,native_gaps)))


if __name__=='__main__':
    for layout in ('six','two'):
        verify(layout)
