"""Record the smallest signed split-ring conical gap in each measured pivot/jump sector."""

from flint import arb

from ring_gauge_continuation import GaugeContinuation
from ring_implicit_balance_search import summary
from split_ring_interval_control import positive_on_rods


class GapMonitor(GaugeContinuation):
    def __init__(self, model):
        super().__init__(model)
        self.best = {}
        self.best_values = {}

    def evaluate(self, y, params, jet=False):
        result = super().evaluate(y, params, jet)
        if jet:
            return result
        data,raw,gaps,signed = result
        lengths, h, ratio = params
        if not signed or not 0 < h < arb('.02') or not all(v>0 for v in lengths):
            return result
        if not all(abs(v)<arb('1e-35') for v in data['gauges'][0]):
            return result
        if not all(abs(v)<arb('1e-35') for v in data['skew'][0].flat):
            return result
        r=data['residues'][0]
        if not -r[0] < r[-1]:
            return result
        z=data['up'][0,1,1]/lengths[0]
        tau=data['up'][0,1,0]-z*data['up'][0,0,0]
        score=max(map(abs,gaps))
        categories=['smaller left']
        if arb(1)/2 < abs(z) < abs(tau) < 1:
            categories.append('smaller left in jump window')
        better=[key for key in categories if key not in self.best_values or score < self.best_values[key]]
        if better:
            try:
                positive_on_rods(self.kernel,data)
            except ValueError:
                return result
            row=summary(y,params,raw,gaps)
            row.update(outer=[float(-2*r[0]),float(2*r[-1])],z=float(z),tau=float(tau))
            for key in better:
                self.best[key]=row
                self.best_values[key]=score
        return result
