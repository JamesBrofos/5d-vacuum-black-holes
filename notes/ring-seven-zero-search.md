# Seven-rod search on the exact projected-zero sheet

The common horizon generator is \((b,1)\), and the spin ratio is held at exactly \(-b\). The refinement takes the signed interior points from the [previous winding survey](ring-split-winding-survey.md) at \(b=1,2,4,8,16\), with both admissible turns, on the three-plus-one and two-plus-two layouts. Eight and four winding/turn pairs respectively had usable signed interior seeds. Each seed was continued twice with a fixed or a variable horizon, retaining its exact spin ratio at every corrected point. The square lower-gauge system is solved in the original raw chart, with the discovery guard at each real native evaluation and open-rod checks on accepted steps. The variable-horizon target range was 0.001 to 0.0199; decimal-to-binary conversion of a limiting bound changes the printed endpoint by less than \(10^{-16}\). [Continuation code](../scripts/ring_split_projected_zero_search.py)

| Layout | Fits | At 100-iteration cap | Native evaluations | Backtracks | Best maximum relative gap |
| --- | ---: | ---: | ---: | ---: | ---: |
| Three left, one right | 16 | 15 | 79,110 | 7,051 | 0.419444681 |
| Two on each side | 8 | 8 | 42,479 | 3,375 | 0.381130760 |

Both winners had winding two and two nonzero spins. The three-plus-one point had \(h=0.00100759632\) and gaps \((-0.41944468,-0.12064917,0.01171786,0.05543546)\); the two-plus-two point had \(h\simeq0.001\) and gaps \((-0.38113076,-0.28779285,-0.01136150,0.35073941)\). Exact rational-decimal evaluation checked symmetry tolerance, endpoint signs, and polynomial root counts throughout every open rod. Separately, fixing the exact ratio in the interval corrector enclosed a true root of the ten native lower gauges in each radius-\(10^{-70}\) box; all conical gaps were separated from zero. No discovery trigger occurred. [Original-matrix and interval replay](../scripts/ring_split_zero_controls.py) · [Three-plus-one data](../data/ring-split-zero-refined-three.json) · [Two-plus-two data](../data/ring-split-zero-refined-two.json) · [Balanced ring Lean control](../lean/BlackLens/TwoSpinRingWitness.lean)

An independent replay checked the statistics and both certificates. The exported spin coordinates are rounded separately to 78 decimal digits. The replay sets the second coordinate to exactly minus the winding times the first before interval correction.
