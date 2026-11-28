# Two-spin search for simultaneous balance of rings and spheres

The search tested 1,024 five-rod starts with \(h=\lambda_H\ge0.08\) and 96 additional five-rod split-ring starts reaching \(h=0.015\), and 96 seven-rod ring starts with \(h\ge0.08\). No evaluation triggered the discovery rule. All reported minima are sample statistics of this computation. The primary comparison is the largest absolute relative mismatch over all ordinary corners of the diagram. For each corner joining \(I,J\), its signed mismatch is \(b_{IJ}=-(r_I^++r_J^-)/(|r_I^+|+|r_J^-|)\). A fully balanced diagram requires every corner numerator to vanish. [Main results](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/bubble-search.json) · [Small positive horizon results](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/bubble-search-split-ring.json)

## Eight diagrams with \(h\ge0.08\)

Lengths are in doubled mass units. In the same-side rows the diagram is \(L,H,D,E,R\), where \(E\) lifts to a closed two-sphere. In the split rows it is \(L,D,H,E,R\), with finite-axis discs meeting opposite ends of the horizon. In every row the exterior axes are \((0,1)\) and \((1,0)\). The index \(p\) is calculated from the two horizon neighbors. In the first two rows \(v_D=(n,1)\) and \(v_E=(n-1,1)\). In the split rows \(p=|1-ab|\) for \(v_D=(1,a),\,v_E=(b,1)\). [Rod conventions](five-rod-structures.md)

| Diagram | \(v_D,v_E\) | \(p\) | Trials with signed two-spin data / 128 | Signed two-spin stages passing all open-rod tests | Smallest sampled \(\max \lvert b_i\rvert\) | \(h\) there |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Same side, \(n=0\) | \((0,1),(-1,1)\) | 0 | 106 | 149 | 0.513519 | 0.105221 |
| Same side, \(n=1\) | \((1,1),(0,1)\) | 1 | 66 | 89 | 0.429820 | 0.081613 |
| Same side | \((1,0),(0,1)\) | 1 | 110 | 158 | 0.311870 | 0.080014 |
| Same side | \((1,2),(0,1)\) | 1 | 102 | 147 | 0.415225 | 0.140652 |
| Split | \((1,0),(0,1)\) | 1 | 79 | 99 | 0.620399 | 0.517629 |
| Split | \((1,0),(1,1)\) | 1 | 91 | 120 | 0.614223 | 0.097091 |
| Split | \((1,1),(1,1)\) | 0 | 97 | 123 | 0.472025 | 0.093510 |
| Split | \((1,1),(2,1)\) | 1 | 80 | 90 | 0.756250 | 0.081660 |

Each start first solves the static equations at two randomly chosen positive lengths. It then fits the unbalanced spectral equations for prescribed lengths and nonzero angular momentum, searches for both balance conditions while varying all coordinates, and projects the result back to the spectral equations. Writing \(j=r(\cos\theta,\sin\theta)\), the component of \(\omega\) along \(j\) is \((1-h)/r\), and its perpendicular component is free. The rotating fits allow \(0.045\le d,e\le4.5\), \(0.08\le h\le1.6\), \(0.055\le r\le2.5\), either sign for each angular momentum, perpendicular velocity of absolute value at most 2.2 and individual jumps of absolute value at most 10. The search uses the existing general transfer kernel and its four-stage bounded solver. [Main driver](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/bubble_search.py) · [Transfer and optimizer](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/general_rod_search.py)

The 1,024 starts made 124,806 real optimizer evaluations. Of 4,096 fits, 1,012 reached their evaluation cap. After excluding static stages, 975 stage records from 731 distinct starts passed the full numerical conditions with \(\min(|j_1|,|j_2|)>10^{-8}\). A qualifying record requires all eight endpoint signs, maximum absolute skew at the four poles and two regular test parameters below \(10^{-8}\), and all six lower gauges below \(10^{-8}\). Each of the 975 also passed floating-point Bernstein sign tests throughout all five open rods, including the exterior half-lines. Stage records can repeat the same solution.

## Split ring below the analytic horizon bound

For \(a=b=1\), the necessary equilibrium condition \(h<9-4\sqrt5\simeq0.0557281\) makes a second search essential. At 96 independent starts, a fixed spin direction and two positive, unequal lengths were continued through \(h=0.86,0.62,0.42,0.26,0.15,0.09,0.05,0.032,0.015\). The free variables on this continuation are the spin magnitude, the perpendicular velocity and the four jumps. Starting finite lengths range from 0.0125 to 0.275. Half of the starts pair a short rod drawn from \([0.0125,0.022]\) with a longer rod from \([0.21,0.275]\), with both length orderings represented. Two final fits search for joint balance with \(0.015\le h\le0.05\), \(0.012\le d,e\le0.35\), \(0.05\le r\le3\), perpendicular velocity of absolute value at most four and individual jumps of absolute value at most five, then return to the spectral equations. [Search driver](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/bubble_split_ring_search.py) · [Necessary length conditions](bubble-split-ring.md)

| Fixed \(h\) | Starts | Signed two-spin stages passing all five open rods |
| ---: | ---: | ---: |
| 0.050 | 96 | 96 |
| 0.032 | 96 | 96 |
| 0.015 | 96 | 94 |

Including the joint and projection stages in this window gives 346 signed two-spin records with the required open-rod signs, 176 with \(d<e\) and 170 with \(d>e\). Every start contributed at least one. The smallest sampled maximum gap was 0.255803 at \((d,h,e)\simeq(0.0843134,0.0150000,0.0886160)\). The necessary asymmetric length inequality already rules out equilibrium at those lengths. Of the 346 records, 54 satisfy the three length tests \(h<9-4\sqrt5,\ h+3(2h+d+e)\le1,\ 2(h+d)(h+e)<(1-h)(h+d+e)\sqrt{de}\). Among these, 22 have \(d<e\), 32 have \(d>e\). Their best sampled maximum gap was 0.449847 at \((d,h,e)\simeq(0.0148980,0.0150000,0.2353085)\) and \((j_1,j_2)\simeq(-0.503287,0.510241)\). The 96 starts used 17,702 real optimizer evaluations and 93 of 1,152 fits reached the evaluation cap. The window stays a positive distance from all three zero-length boundaries.

## Two seven-rod ring diagrams

Each diagram has four finite axes. The two primitive horizon neighbors coincide, giving \(p=0\), and all four ordinary junction determinants have absolute value one. The main four-stage optimizer was run with the same physical bounds including \(h\ge0.08\) and all four finite lengths at least \(0.045\). All four relative mismatches entered the joint objective. Signs were tested on all twelve incident ends and on the seven open rods. The two-spin test reads the two momenta after the four finite lengths in the parameter vector. [Seven-rod results](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/bubble-search-seven.json)

| Finite axes left of \(H\) | Finite axes right of \(H\) | Signed two-spin starts / 48 | Signed two-spin stages passing all seven rods | Smallest sampled maximum mismatch | \(h\) there |
| --- | --- | ---: | ---: | ---: | ---: |
| \((1,0),(1,1)\) | \((1,1),(0,1)\) | 19 | 21 | 0.639089 | 0.113825 |
| \((1,0)\) | \((1,0),(1,1),(0,1)\) | 24 | 28 | 0.670025 | 0.080252 |

Across 12,081 real optimizer evaluations the discovery rule did not trigger. Of the 384 fits, 97 reached their evaluation limits. Imposing \(\min(|j_1|,|j_2|)\ge0.05\) still leaves 17 signed open-rod stage records in the 2+2 diagram and 22 in the 1+3 diagram. At the 2+2 minimizing point the spins are \((-0.632817,0.631207)\) and the four signed gaps in physical order are \((-0.634808,-0.056742,0.054661,0.639089)\). At the 1+3 minimizing point the first spin is small, \(j_1=0.0002332\), and \(j_2=-0.6264793\). At each reported point exact rational root counts verified the complete seven-rod determinant signs, including the exterior half-lines, at its saved decimal coordinates.

## Discovery and replay

Every real optimizer evaluation tests the lengths, every endpoint sign and all pole skews. With positive lengths and strict signs, pole skew within \(10^{-8}\) and either the maximum absolute raw balance or the maximum absolute relative balance within \(10^{-8}\) stop the search for interval verification. Complete-rod tests are applied after the stop test. Such a trigger requires interval verification of an actual root and the full determinant signs before a positive report. The known four-rod ring is run separately as an exact positive control. The winding-zero static and winding-one rotating five-rod rational examples independently check all eight residues against the specialized five-rod system, both gaps against the detection threshold, and the signs on all open rods.

Reproduce the three surveys from the repository root with the default seeds and settings:

    uv run python scripts/bubble_search.py
    uv run python scripts/bubble_split_ring_search.py
    uv run python scripts/bubble_search.py --seven

For just the exact controls and the recorded representative points, run:

    uv run python scripts/bubble_search.py --check
    uv run python scripts/bubble_split_ring_search.py --check
    uv run python scripts/bubble_search.py --seven --check

The replay treats each stored decimal coordinate as an exact rational number and rebuilds its matrices independently. It checks the residue signs, the gauge and symmetry residuals to the stated tolerance, and the determinant signs across all open rods by exact polynomial root counts and an interior sign evaluation on each interval. This verifies the sign tests at the reported coordinates. The approximate symmetry and gauge residuals give numerical evidence for nearby signed points.
