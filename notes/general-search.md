# Six- and seven-rod counterexample search

The search uses one connected horizon, three or four finite axis rods, and asymptotic axes (0,1) and (1,0). A finite axis is an arbitrary primitive integer pair. Every axis–axis junction must have determinant of absolute value one. The horizon index is the absolute determinant of its two neighbours. The target diagrams have index at least two. Both angular momenta and both velocity components vary.

For an axis with rod vector (a,b), choose a primitive complement (u,v) such that ub−va is a unit. The lower two rows of its inverse basis are (0,u,v) and (0,a,b). The horizon uses the usual velocity-dependent frame. In the doubled spectral coordinate the horizon length is h=1−ω₁j₁−ω₂j₂. On each finite rod the lower potential is zero. Its upper pair is the finite axis jump or the horizon angular momentum. For each finite rod of length ℓ with basis L and upper pair f form L(−f₀,−f₁,ℓ)ᵀ times the last row of L⁻¹. If A is their sum, equations (207), (212) and (214) give the exterior pairs (A₀₂,A₁₂) and (−A₀₁,−A₂₁). The normalized mass and two angular momenta give (A₀₀,−A₁₀,−A₂₀)=(1,j₁,j₂).

The original common-endpoint transfers from (106) and (119) give all three spectral skew entries at every pole, both lower gauge entries of each finite rod and the two incident residues at each pole. Every axis–axis corner enters the joint balance test. The axis lower and upper signs are respectively positive and negative, with both signs reversed on the horizon. The discovery test uses positive lengths, all endpoint signs, spectral symmetry within 10⁻⁸ and absolute relative gap below 10⁻⁸ at every axis–axis corner. A candidate halts the search for independent interval verification of the original equations and the determinant signs on all complete open rods.

The signed and balanced four-rod ring at index zero and the signed six-rod static lens with vectors (2,1),(1,1),(0,1) serve as controls.  [General vacuum solution, equations (106), (119), (143)–(147), (207), (212), (214)](https://arxiv.org/abs/2008.12761)

## Exact controls and numerical protocol

`uv run python scripts/general_rod_search.py --check` compares all nine entries of every adapted matrix against `GeneralRodSystem`, in rational arithmetic, at every spectral pole and at two regular points. It also checks the three charge entries, every lower gauge, the endpoint pairs determined by rank one, and all three independent spectral skew residues. The controls are the balanced ring, the six-rod index-two signed lens, signed six- and seven-rod Weyl data, and off-equation six- and seven-rod double-spin data of index five and thirteen. The latter two have nonzero gauge and symmetry defects. A deliberately inadmissible axis–axis corner is rejected. For the four signed controls, Bernstein subdivision on the compactified semi-infinite rods and bounded rods verifies the exact open-rod signs. For the ring, all gaps vanish exactly. The signed six-rod lens has raw gaps 3/2, 3651/2356 and 271/228.

`--list` displays the 18 target diagrams. There are nine six-rod and nine seven-rod lists. In both groups every possible horizon placement occurs. The ordered primitive vectors include negative components and vectors whose two components both have magnitude greater than one. The lens indices sampled are 2, 3, 4, 5, 7, 8 and 13. These are labelled diagrams in the fixed exterior frame. The count is not a classification up to equivalence.

For each deterministic trial the solver first varies the spatial jumps at zero spin, then varies all jumps and both velocity components at fixed angular momentum and lengths. It searches the full system with every relative corner gap, then fixes the lengths and angular momentum of that trial point and solves again for the unbalanced equations. Writing j=r(cos θ,sin θ), ω=(1−h)j/r²+τ(−sin θ,cos θ) guarantees positive horizon length throughout the rotating optimization. The bounds are 0.045≤ℓ≤4.5, 0.08≤h≤1.6, 0.055≤r≤2.5, |τ|≤2.2 and |f|≤10. The search rotates through three gap weights. All complex-step Jacobian columns use the original transfer products. Each real function evaluation is subject to the discovery test, and every recorded final point is also tested for spectral symmetry at two regular points. The upper endpoint data and normalization are built into the parametrization. A row labelled signed has positive lengths, the strictly correct signs, and absolute gauge, pole and regular-point skew residuals each below 10⁻⁸. The complete-rod numerical Bernstein check is recorded separately at these points.

The first survey uses seed 20261128, `--repetitions 12 --nfev 100`. It is split between `--diagrams 6a,6c,6e,6g,6i,7b,7d,7f,7h --tag first-a` and `--diagrams 6b,6d,6f,6h,7a,7c,7e,7g,7i --tag first-b`. Add `--survey` to both commands. The output is one JSON record per trial under `.git/general-rod-search/`, including every gap, parameters, residuals, endpoint-sign success and open-rod test at each of the four stages. A shared `STOP.json` stops every worker if the discovery threshold is met.

The first 216 numerical trials completed. Fourteen labelled diagrams produced at least one signed rotating stage point, with 57 such stage records across all trials. Stages of the same trial can coincide. The smallest maximum absolute relative gap among these rotating records was 0.5657308164 on diagram 6a. No first-cycle evaluation met the discovery test. A second survey uses the same two groups with `--first 12 --repetitions 192 --nfev 210` and tags `extended-a` and `extended-b`.

## Completed survey

All 3,672 distinct diagram–seed pairs completed, with 204 trials per diagram. The two original extended workers stopped after partial output. The director resumed the missing deterministic keys at repetitions 31 and 32. `uv run python scripts/general_rod_search.py --summary --repetitions 204` reads the original and resumed logs, checks coverage and any duplicate keys, checks the full-rod numerical signs of every signed rotating stage, and reevaluates the original equations, residue signs and gap vector at each diagram’s best saved rotating point. The Bernstein subdivision test checks every internal split point for strict positivity. Its failure control has a double zero at the midpoint.

Across 1,071,910 real optimizer evaluations, no point triggered the discovery test. Of the 14,688 recorded stages, 1,915 met all signed unbalanced equations within the stated tolerance. These include 981 rotating stage points in 846 distinct trials, on all 18 diagrams. Both angular momenta have absolute value greater than 10⁻¹⁰ at every such rotating point. All 981 passed the numerical Bernstein test on every full open rod. The solver reached its iteration limit in 3,812 of the 14,688 fits. Many other points failed spectral symmetry, the lower gauges or strict signs. The minima below range over the signed rotating stages only and carry no claim of global optimality.

| Diagram | Horizon index | Signed rotating stages | Smallest sampled maximum mismatch |
| --- | ---: | ---: | ---: |
| 6a | 2 | 96 | 0.5247341820 |
| 6b | 5 | 48 | 0.6958042758 |
| 6c | 5 | 64 | 0.7270580171 |
| 6d | 5 | 58 | 0.7235867941 |
| 6e | 2 | 126 | 0.7007768015 |
| 6f | 3 | 147 | 0.6871701466 |
| 6g | 5 | 28 | 0.7834432768 |
| 6h | 5 | 49 | 0.6753828128 |
| 6i | 7 | 49 | 0.8118457836 |
| 7a | 5 | 22 | 0.6817985217 |
| 7b | 2 | 96 | 0.5875897933 |
| 7c | 7 | 8 | 0.7582777197 |
| 7d | 5 | 17 | 0.7545276323 |
| 7e | 13 | 12 | 0.7525503362 |
| 7f | 4 | 53 | 0.7361638862 |
| 7g | 2 | 70 | 0.7512803524 |
| 7h | 8 | 26 | 0.7515831022 |
| 7i | 8 | 12 | 0.6809610520 |

The best six-rod point came from projected stage of trial 64 on diagram 6a, with h=0.08497491 and relative gaps (0.35368457, 0.47991309, 0.52473418). The best seven-rod point came from projected stage of trial 19 on diagram 7b, with h=0.12707823 and gaps (0.55352881, 0.22863965, 0.07020703, 0.58758979). Both horizons have positive length away from zero under the imposed h≥0.08 cut. The remaining parameter space, other primitive lists and the extremal region were outside this finite survey.


A separate reconstruction replayed five complete four-stage searches and reproduced their saved parameters exactly. For the best signed rotating point on each of the 18 diagrams, it rationalized the reported coordinates, checked the three equation tolerances and all signs, and counted roots of the open-rod diagonal numerators using Sturm's theorem. Every tested finite rod and both half-lines passed. These remain numerical solutions to within the stated residual tolerances. As a positive test, the balanced ring triggered the discovery rule on real evaluations and at all four stages.
