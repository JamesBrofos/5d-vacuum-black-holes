# Targeting the last two corners of a returning ring

The product ratio of the last two ordinary corners is \(R_{\rm term}=pq/(ru)\), with positive doubled residues \((p,r)\) and \((q,u)\). On the signed region it exceeds one exactly when the sum of the last two relative gaps is positive. The full chain product can equal one on the primitive six-rod layout \(L,H,L,(1,1),L,R\), even in conjunction with an individual smooth corner. To test the different terminal comparison, the optimizer targets \(\log R_{\rm term}=-\log 2\) on the corrected native lower-gauge system. It varies the spin ratio within \(|\operatorname{arsinh}((j_2/j_1)/0.05)|\le6\) and uses the full raw-or-relative discovery monitor. [Full-product controls](ring-partial-balances.md) · [Terminal-product search](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_terminal_ratio.py)

For actual two-terminal balance set \(r_*=\sqrt{P(s)},\;u_*=\sqrt{P(S)}\). These starred values are the projected balanced magnitudes at the current lengths and \(\gamma=j_2f^L_0\). Write
\[
 \mu=(h+s)/(h+S),\quad\theta=s/S,\quad z=f^E_1/e,\quad
 B=1-z^2,\quad T=1-(1-z)^2,\quad K=(u_*-1)/r_*.
\]
Here the orientation of the penultimate vector is \((1,1)\). The exact necessary conditions used in a separate search are the nonnegativity, with strictness where available, of the following five margins:
\[
  1-(1+\mu r_*)/u_*,\quad z-1/2,\quad1-z,\quad K-B,\quad
  (1-\theta)(1-\mu)B/u_*+\theta\mu r_*T/u_*-B .
\]
The last expression is the normalized \(\Phi(0,h)\) comparison. These are projected tests. The actual endpoint residues can have large defects at data passing every test. [Terminal slope and angular forms](ring-interior-one-side.md) · [Native terminal pressure](six-rod-terminal-zero.md)

For example there is an interval-certified signed native six-rod solution near \(h=1.00033684233\times10^{-7}\) with margins \((0.638872430,0.499975735,0.0000242652,0.0382158994,0.000157284938)\). Both spins are nonzero. All six rods have the required determinant signs on their full interiors. Its three actual relative gaps are \((-0.9637185544,0.9999999918,-0.8315980943)\). Thus the five simultaneous projected tests have a feasible open set on genuine signed data. Combined with the [raw-gap estimate](ring-terminal-raw-bound.md), this explains the need to include configurations outside the shrinking-interval paths selected by unconstrained minimization.

The targeted search penalizes negative margins and also minimizes the three or four relative corner gaps. It first uses gap weight 0.00003 during feasibility fitting and then 0.04 in the joint fit; the positive margin target is \(10^{-5}\). A second pass includes the retained time value, the pre-elimination time minor, the three-row determinant, \(1-u_*(1-a^2)\), and the horizon bound \(h_*<1/117\), using the projected balanced magnitudes in these tests. [Retained-time inequalities](ring-terminal-time-value.md) · [Projected fit and seeds](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_terminal_guards.py)

Run `uv run python scripts/ring_terminal_ratio.py` for the terminal product, `uv run python scripts/ring_terminal_guards.py` for the first five margins, and rerun the latter with `--time` for the additional tests. Replay the five strict margins and open signatures by `uv run python scripts/ring_gauge_interval.py --source data/ring-terminal-guards.json --diagram 0-0 --key closest --terminal-guards`. The full discovery criterion is checked on each real search trial, including rejected trials. [Ratio data](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-terminal-ratio.json) · [Projected fit data](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-terminal-guards.json)

All 16 direct attempts to move the terminal product below one finished, with 68,206 monitored evaluations. Among the terminal outputs the smallest value was 1.08071042, on the variable-horizon six-rod seed at \(h=0.000317411887\). This tests several sheets and directions while leaving the sign question open outside the analytic subregions.

## A rational target for the projected inequalities

There is an exact interior point for all ten scalar tests, including the retained terminal time jump. Take
\[
 h=10^{-6},\quad \gamma=0,\quad s=1/9999,\quad S=1/2499,\quad
 r_*=100,\quad u_*=50,\quad z=31/32,\quad a=497/500,\quad f=-2/125 .
\]
The three time margins \(V-Z(1-1/P(S))-(Y/e)r_*f^2\), \((u_*-1)(V+r_*f^2)-r_*V\), and the right-hand side of the completed-square determinant inequality minus its left-hand side are, respectively, \(4605921453/1562500000000\), \(161059/250000\) and \(35876673/256000000\). Here \(V=1-a^2,Y=h+s,Z=h+S,e=S-s\). The other seven margins are strictly positive as well. Strictness and continuity give examples for sufficiently small positive \(\gamma\) in this scalar relaxation. This is independent of whether the full native data attain the target time and angular jumps. [Exact rational target](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_terminal_scalar.py)

Twelve continuation paths used the prescribed \(h,s,S\), first finite length \(d=h^2\) or \(d=s/8\), and \(j_2/j_1=-10^{-6}\) or \(-10^{-3}\). From each of three initial states all four target specifications were reached and retained every open-rod sign. Interval contraction with the rational geometry and spin ratios fixed proves exact, unbalanced native solutions at the four target specifications. For the first-length choice \(d=h^2\), the terminal relative gap is approximately \(-0.9985665\) at the smaller spin and \(-0.9945928\) at the larger. Run `uv run python scripts/ring_terminal_scalar.py`, then the interval checker with `--source data/ring-terminal-scalar.json --diagram 0-0 --key 'smallest h' --terminal-scalar`. The other three keys are `0-1`, `0-2` and `0-3`. [Target-length paths](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-terminal-scalar.json)

At the same rational lengths a second continuation tried to prescribe the terminal time and angular jumps simultaneously, with the interior split \(d/(d+b)\) and spin ratio free. Four signed starts and 12,317 monitored evaluations achieved at most 1.48% of the path toward \(f=-2/125,z=31/32\). The smallest first-length cases were highly ill-conditioned in this chart. Thus the search realizes the exact target lengths while its attempts to reach both target jumps remain incomplete. [Jump continuation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_terminal_jump_fit.py) · [Outcomes](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-terminal-jump-fit.json)

The two guard surveys each completed ten fits. The five-margin survey monitored 64,579 search trials; four terminal outputs passed all five projections. The ten-margin survey monitored 40,411 search trials. None of its terminal outputs met all ten projected inequalities, with largest minimum normalized margin −0.00343680. Neither survey triggered the full discovery rule. [Five-margin outcomes](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-terminal-guards.json) · [Ten-margin outcomes](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-terminal-time-guards.json)
