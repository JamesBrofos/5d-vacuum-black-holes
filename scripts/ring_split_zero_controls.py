"""Verify the best exact-cancellation seven-rod points against the original signed equations."""
import json
from decimal import Decimal, localcontext

from bubble_search import check_rational_point
from general_rod_search import Diagram, ROOT
from ring_gauge_interval import certify


def check(kind):
    data=json.loads((ROOT/'data'/f'ring-split-zero-refined-{kind}.json').read_text())['runs']
    name,fit=min(data.items(),key=lambda item:max(map(abs,item[1]['best']['closest']['gaps'])))
    row=dict(fit['best']['closest'])
    b=int(name.split(',')[0])
    model=Diagram('refined projected-zero '+kind,tuple(map(tuple,fit['left'])),tuple(map(tuple,fit['right'])))
    m=len(model.left)+len(model.right)
    raw=list(row['parameters'])
    with localcontext() as c:
        c.prec=200
        raw[m+1]=str(-b*Decimal(raw[m]))
        assert Decimal(raw[m+1])+b*Decimal(raw[m])==0
    row['parameters']=raw
    gaps=check_rational_point(model,raw)
    assert max(abs(a-float(g)) for a,g in zip(gaps,row['gaps']))<1e-12
    certify(model,row)
    print(kind,name,'rational gaps',gaps)


if __name__=='__main__':
    for label in ('three','two'):
        check(label)
