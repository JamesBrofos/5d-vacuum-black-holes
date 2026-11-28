# Single-horizon classification at the ring boundary

**If either asymptotic angular momentum vanishes, a regular black hole in the published analytic, stationary, biaxially symmetric five-dimensional vacuum class, with one connected nondegenerate horizon, is Myers–Perry or the singly spinning black ring.** Lean verifies that a fully balanced primitive ring with either zero momentum has exactly one finite axis. The proof propagates the two time equations along the chain, then compares the last jump with the two terminal balance conditions. The spherical case uses exterior uniqueness; the four-rod case uses Lucietti–Tomlinson §5.6 and angular reversals. Literal Target R lacks lattice primitivity and admits a rational nongeometric counterexample. [Native Lean theorem](lean/BlackLens/RingEitherMomentumClassification.lean) · [Geometric inputs](notes/trust-boundary.md) · [Four-rod family](notes/one-axis-ring.md) · [Raw witness](notes/ring-target-lattice.md)

**Two nonzero momenta remain open.** A ring with extra axes requires at least three finite axes and normalized horizon length \(0<h<1/50\). With all finite axes on one side, \(h<1/117\) and total finite-axis length is less than 32 (16 at six rods). The penultimate cumulative length and second spin have positive lower bounds independent of rod count. In a split chain the spin along the common primitive horizon generator is strictly smaller in magnitude than either exterior momentum, excluding both exterior directions. At six split rods this projected momentum must also be nonzero. These are independently reviewed hand proofs with exact controls. Lean covers the five-rod exclusions and the split horizon cutoff. [One-sided proof](notes/ring-one-sided-size-spin.md) · [Split proof](notes/ring-split-spin-cancellation.md) · [Zero projected spin](notes/ring-split-projected-zero.md) · [Detailed results](RESULTS.md)

**What the searches resolve.** Seven-rod signed solutions with both spin signs can balance three specified corners while the fourth remains unbalanced. Two projected exterior mass conditions can hold with every corner unbalanced on three primitive layouts. Interval contraction certifies the roots and all open-rod signatures. On six rods two near-extremal partial-balance minima retain a raw defect above 3.74. No search has triggered the discovery rule. The next tests use the full two-spin equations in the seven-parameter returning chart and the two spatial endpoint energies on split chains. [Partial balances](notes/ring-seven-partial-duality.md) · [Local minima](notes/ring-partial-critical.md) · [Reconstruction](notes/ring-returning-reconstruction.md)

**Reproduction.** Local branch `rings-2026-11-28` starts at `10544b0`, with the brief at `5583d03`, the either-momentum Lean theorem at `3abc24e`, and the all-count size bounds at `9e2eb8a`. New Lean results are **provisional: awaiting user review**. Full build passed 3,687 jobs; both independent reduction checks passed.

| Task | UTC activity window, 28 Nov | Uncached input | Output | Total incl. cached |
| --- | --- | ---: | ---: | ---: |
| A, split and family proofs | 17:10–18:50 | 307,266 | 218,427 | 37,242,749 |
| B, one-sided limits | 17:10–18:50 | 180,247 | 149,894 | 23,438,493 |
| C, search and local merge | 17:10–18:35 | 336,383 | 125,521 | 44,199,248 |
| D, native Lean | 17:16–18:44 | 457,310 | 164,019 | 54,451,345 |
| Independent review | 17:14–18:50 | 1,283,790 | 149,856 | 25,858,222 |
| Director and shared checks | 17:10–18:50 | 690,683 | 257,192 | 87,543,075 |

Overlapping wall-clock windows and repository token counts through 18:50 UTC. The ten-hour run continues through 03:10:30 UTC on 29 November.
