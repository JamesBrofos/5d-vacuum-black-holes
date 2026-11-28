# Three smooth ordinary corners and the exterior mass tests

Let \(L=(0,1)\) and \(R=(1,0)\). In the seven-rod returning layout \(L,H,L,R,(1,1),L,R\), it is possible to balance any one of the following two triples of ordinary corners, labeled from the horizon towards infinity. The examples have nonzero spins of both relative signs. They satisfy exact native matrix symmetry and strict determinant signature on all seven open rods, including the exterior half-lines. Each displayed gap is \(g_i=(q_i-l_{i+1})/(q_i+l_{i+1})\) for the outgoing and incoming doubled magnitudes.

| Normalized \(h\) | Exact balanced corners | \(j_2/j_1\) | Remaining relative gap |
|---:|---|---:|---:|
| 0.000689763382620 | 1,2,3 | −0.0000228842604 | \(g_4=0.110568194341484\) |
| 0.000689763382620 | 1,2,4 | −0.0000226143050 | \(g_3=0.108291552927553\) |
| 0.0025 | 1,2,3 | 0.351602906 | \(g_4=0.701628166\) |
| 0.0025 | 1,2,4 | 0.205917847 | \(g_3=0.983809473\) |

The small horizon length in the first two rows is rounded. The exact fixed horizon is the decimal string in the corresponding data row. The final two rows fix \(h=1/400\). Thus imposing just those three corner equalities cannot yield a contradiction on this diagram, even with the signed native system imposed. The last two corners are absent as a simultaneous pair from both triples.

## The projected exterior moments

At each ordinary corner let \(R_i\) and \(V_i\) be the lower amplitudes of the right exterior generator and \(V=R+\omega_1t_R\), respectively. Then \(\sum_i R_iV_i=1\) and \(\sum_i V_i^2=1-\omega_1^2\). The first identity follows from the left mixed first-axis mass and the pointwise exterior duality. The second follows by summing the native \(V\) residues, since the lower horizon and first-axis contributions vanish. Define \(\kappa_i=\sqrt{P(s_i)}/l_{i+1}\). At balance each \(\kappa_i=1\). Consequently full balance requires the projected equations
\[
      \sum_i\kappa_i R_iV_i=1,\qquad
      \sum_i\kappa_i V_i^2=1-\omega_1^2 .
\]
Dropping the individual equalities \(\kappa_i=1\) leaves two conditions on the whole chain. [Pointwise duality](ring-exterior-duality.md) · [Native norm and support](ring-interior-one-side.md)

Both projected equalities can hold exactly, with all corners unbalanced, on each of three primitive one-sided layouts. Here are examples, with rounded relative gaps.

| Finite directions | \(h\) | \((g_1,g_2,g_3[,g_4])\) |
|---|---:|---|
| \(L,(1,1),L\) | 1/25 | \((-0.0125270,0.473273,-0.0314561)\) |
| \(L,R,(1,1),L\) | 0.000689763383 | \((-0.00122964,0.0394372,0.124063,-0.0318451)\) |
| \(L,(1,2),(1,1),L\) | 0.000196717144 | \((-0.000289493,0.0227406,0.0612142,-0.0271440)\) |

Six additional exact examples cover both relative spin signs on every layout. Their signed ratios \(j_2/j_1\), pairing the examples in data order, are about \((-0.0611,0.1923)\), \((-0.2931,0.2745)\) and \((-0.2972,0.2269)\). The projected sums permit cancellations between positive and negative residuals. The numerical search also checks the unprojected identities on corrected starts. [Projected moment data](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-dual-moments.json) · [Moment search](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_dual_moments.py)

## Checking the existence statements

At fixed \(h\) the usual square chart uses \(j_1,\omega_2\) and two upper jumps per finite axis. The three-balance enclosures add three unnormalized raw gaps to the ten lower-gauge equations and vary three further coordinates among the four lengths and spin ratio. The projected-moment enclosures add two exterior equations and vary two coordinates. The second projected equation is divided by \(1-\omega_1^2\), which is positive on all the certification boxes. The square root uses the positive pressure. The implementation obtains \(R_iV_i\) and \(V_i^2\) from the right exterior native residue matrix at the ordinary node; it does not solve for arbitrary square-root signs.

For each reported point, 640-bit Arb arithmetic verifies that a fixed inverse-Jacobian Newton map is a contraction on its radius-\(10^{-70}\) cube. The center and interval Jacobians include the added equations. The checked sup-norm error per row is less than \(1/2\) and the map sends the cube strictly to its interior. The interval checker verifies nonzero spins, positive lengths, endpoint signs, strict open-rod signs and the nonzero residuals of the remaining corners on the same cube. For the two smaller-horizon triples the varying coordinates are the second and third finite lengths and spin ratio. [Contraction checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_partial_interval.py) · [Native symmetry from the lower gauges](inverse-symmetry-lower-gauges.md)

For the table of triples run `uv run python scripts/ring_partial_interval.py --source data/ring-dual-partial.json --key '2-one4-coordinate-free horizon 123'`. Replace `123` by `124` for the second row. Use `3-+1 123` and `3-+1 124` for the last two rows. For the three projected examples use the same checker with `--source data/ring-dual-moments.json` and respectively `--key '0-3-0-one3-fixed horizon'`, `'1-2-one4-coordinate-free horizon'` or `'2-3-one4-winding-free horizon'`. Any of the remaining six keys in that file replays the additional controls. [Three-corner search](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_dual_partial.py) · [Three-corner fit data](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-dual-partial.json)

## Numerical coverage available for review

The continuation starts use both signs of a prescribed relative spin in the same five positive-length charts. The charts span the six-rod example, the two seven-rod layouts, and \(h=0.0032,0.0002,0.006,0.0025,0.00012\), respectively. The corresponding initial spin magnitudes in the first survey are 0.012, 0.0008, 0.12, 0.038 and 0.006. The joint fit permits \(10^{-8}\le |j_2/j_1|\le0.32\), keeps each chosen sign, and caps at 42 iterations. A separate survey starts at magnitudes 0.075, 0.045, 0.22, 0.105 and 0.055, keeping \(0.025\le |j_2/j_1|\le0.32\) and capping at 30 iterations. The \(h=0.0032,0.006,0.0025\) starts keep \(0.001\le h\le0.0084\); the remaining two admit \(10^{-8}\le h\le0.0084\). Each objective contains all individual corner gaps, the mixed and norm projections, and, on six rods, the two local exterior identities with the balanced pivots substituted. [Charts, constraints and exact definitions](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_dual_spin_search.py)

As an independent sheet check, at each of the ten signed parameter tuples the double-precision search used 12 deterministic starts (seed 281118), capped at 95 function evaluations per least-squares solve. It monitored 10,464 real search trials plus 220 high-precision correction trials. Sixteen fits converged to signed solutions passing the open-rod tests, yielding one numerical cluster in each chart. A total of 107 fits reached the cap. These counts cannot establish branch uniqueness. Run `uv run python scripts/ring_dual_spin_search.py --round seeds` before `uv run python scripts/ring_dual_multistart.py`. The two-spin fit uses `--round fits`. Repeat both continuation commands with `--strong` and pass `--iterations 30` for the stronger-spin fits. [Independent multistarts](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-dual-multistart.json) · [Multistart solver](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_dual_multistart.py)

## Adding the unit conical product

On both seven-rod layouts all three aggregate conditions can hold at once: the mixed projected moment, the projected norm and the product of all four outgoing/incoming magnitudes equal to one. Four new interval-certified roots cover both spin signs on both layouts. In the layout with finite directions \(L,R,(1,1),L\) at \(h=1/400\), one root has gaps approximately \((-0.63225,0.47582,0.24500,-0.02251)\). In the layout \(L,(1,2),(1,1),L\) at \(h=0.00012\), one has \((-0.99880,-0.01969,0.99880,0.01928)\). Every individual gap in all four boxes has magnitude greater than 0.019. Thus coupling the product to both exterior projections still permits nonzero conical defects. Replay with the checker above and the keys `5-5-3--1`, `6-6-3-+1`, `7-7-4--1`, `8-8-4-+1` in the [fixed-horizon data](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-dual-product.json). The 11 fixed-horizon and 11 variable-horizon fits used 20,703 and 22,218 monitored evaluations; in the six-rod cases they did not certify a root. [Search](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_dual_product.py) · [Variable-horizon data](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-dual-product-free.json)

The winding layout \(L,(1,2),(1,1),L\) also permits three individually balanced corners. Two signed roots at \(h\simeq0.000196717144211\) balance corners 1,2,3 and 1,2,4, with remaining gaps 0.0631269326190 and 0.0644208012090. Another at \(h=0.00012\) balances 1,2,4, with gap 0.965323643849. The same interval checker replays the keys `3-one4-winding-free horizon 123`, `3-one4-winding-free horizon 124`, `4-+1 124` in the [three-corner data](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-dual-partial.json). An independent check reconstructed all seven new roots using the original native matrices and signed open-rod tests.
