# Two-spin split rings at small positive horizon length

For the split diagram \((0,1),(1,1),H,(1,1),(1,0)\), the search found 508 numerical stages that satisfy the previous necessary length inequalities, the LT equations to the specified tolerance, and the endpoint and open-rod sign tests. The smallest sampled maximum relative corner gap among these stages was **0.28603570**. At the smallest horizon length \(h=1/256000\), twelve stages passed the same tests. No point activated the discovery rule. The survey gives numerical coverage of the unequal-length regime. Its finite sample supplies no uniform lower bound.

## Parameter paths and results

Write \(d,e\) for the two positive axis lengths and \(h=1-j_1\omega_1-j_2\omega_2>0\). Set \(t=h/0.015\). For each row below the code runs both length orderings as independent continuations. All counts are solver stages. Continuation means a single branch can contribute at more than one horizon length.

| Shorter length | Longer length | Signed, open stages | Also length-eligible |
|---|---|---:|---:|
| \(0.065\) | \(0.145\) | 141 | 118 |
| \(0.0149\) | \(0.235\) | 115 | 115 |
| \(0.038\sqrt t\) | \(0.17\) | 93 | 83 |
| \(0.036\sqrt t\) | \(0.145t^{1/4}\) | 68 | 46 |
| \(0.066t\) | \(0.19\) | 105 | 94 |
| \(0.084\) | \(0.084+1.9\sqrt h\) | 76 | 52 |

Length eligibility requires \(h<9-4\sqrt 5\), \(h+3(2h+d+e)\le1\) and \(2(h+d)(h+e)<(1-h)(h+d+e)\sqrt{de}\). The chart sets \(j_2=rj_1\) and \(\omega_1=(1-h)/j_1-r\omega_2\). We used the six nonzero ratios \(r=-1.02,-0.91,-0.72,-1.22,0.48,1.15\). Two additional fits on each length path varied the spin ratio and penalized the sum or difference of normalized corner gaps. The starts came from the previous survey. Each track first continued the lengths and ratio at \(h=0.015\), then used \(h=0.008\) followed by eleven halvings. This covers counter-rotation and co-rotation. Of the 508 retained stages, 115 have co-rotating spins. [Previous controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/bubble-search-split-ring.json)

Of 1,248 terminal stages, 1,120 had eligible lengths, 598 passed all eight strict endpoint signs and had pole skew, regular-point skew and lower-gauge residuals below \(10^{-8}\). All 598 also passed the open-rod Bernstein sign test, including both exterior half-lines. The discovery monitor ran on 61,922 real optimizer evaluations before any length-eligibility or open-rod selection. It also ran at every terminal stage. With positive lengths, eight signed residues and pole skew at most \(10^{-8}\), either both raw gaps or both relative gaps at most \(10^{-8}\) in absolute value stops the search. At \(h=1/256000\) only twelve of 96 terminal stages passed the residual and sign tests. Failures at small positive \(h\) cannot exclude branches.

## Two interval controls

At each control we fix the printed lengths, target \(h\) and spin ratio as exact rationals. Six variables remain, \(j_1,\omega_2,f^D_0,f^D_1,f^E_0,f^E_1\). A 384-bit Arb calculation proves existence and uniqueness of a zero of all six lower-gauge equations in a cube of radius \(10^{-60}\) about the refined center. Concretely, for the gauge vector \(G\) the code encloses its derivative throughout the cube by first-order power series, takes a constant approximate inverse \(A\) of the midpoint Jacobian, and proves that \(y\mapsto y-AG(y)\) maps the cube strictly into itself with derivative row sums less than \(1/2\). It verifies that \(A\) is nonsingular. All twelve pole-skew residuals and the regular-point skew residuals are enclosed in \((-10^{-40},10^{-40})\) on the cube. This bound leaves exact skew vanishing undecided.

Both corner gaps are enclosed on the entire cube. The sign convention is \(-(u+v)/(|u|+|v|)\) for the ordered incident residues \(u,v\). The eight endpoint signs hold, and the signed compactified numerator of each of the five rod diagonals has strictly positive Bernstein coefficients. The two half-line compactifications extend the sign checks to infinity.

| \(h\) | \(d,e\) | \(j_2/j_1\) | Left relative gap | Right relative gap |
|---|---|---:|---:|---:|
| \(0.0005\) | \(0.084,0.126485291572496\) | \(-1.02\) | \(-0.107596133609019\) | \(0.286035699148316\) |
| \(1/256000\) | \(0.145,0.065\) | \(-1.02\) | \(-0.317056211359921\) | \(0.0252781222615164\) |

Each printed gap has error less than \(3\times10^{-16}\) at the enclosed gauge root. The nonzero gaps exclude simultaneous balance in these two local boxes. Independently, exact rational arithmetic on the *original printed numerical points* verifies the residual tolerances, strict endpoint signs and absence of roots of the scalar numerator on every open rod. [Search data](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/split-ring-near-extremal.json) · [Survey](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/split_ring_near_extremal.py) · [Interval control](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/split_ring_interval_control.py)

From the repository root, the survey and the two verification methods run with

```sh
uv run python scripts/split_ring_near_extremal.py
uv run python scripts/split_ring_near_extremal.py --check
uv run python scripts/split_ring_interval_control.py
uv run python scripts/split_ring_interval_control.py --key h=3.90625e-06
```
