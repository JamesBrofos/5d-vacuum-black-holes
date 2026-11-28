# Single-horizon classification at the ring boundary

**If either asymptotic angular momentum vanishes, a regular black hole in the published analytic, stationary, biaxially symmetric five-dimensional vacuum class, with one connected nondegenerate horizon, is Myers–Perry or the singly spinning black ring.** Lean verifies both the one-axis conclusion for ring diagrams and the conditional geometric classification with the physical Komar momenta. The proof propagates the two time equations along the chain, then compares the last jump with the two terminal balance conditions. The spherical case uses exterior uniqueness; the four-rod case uses Lucietti–Tomlinson §5.6 and angular reversals. Literal Target R lacks lattice primitivity and admits a rational nongeometric counterexample. [Geometric Lean theorem](lean/BlackLens/RingOneSpinExteriorClassification.lean) · [Geometric inputs](notes/trust-boundary.md) · [Four-rod family](notes/one-axis-ring.md) · [Raw witness](notes/ring-target-lattice.md)

**Two-spin six-rod result.** No primitive ring with three finite axes all on one side can balance every ordinary corner, at any positive horizon length. The two residues in the middle angular frame force a particular mixed term above \(3\gamma/4\), while the norm of the shifted horizon row bounds it strictly below \(3\gamma/4\). This is an independently reviewed hand proof with exact regular-ring and rotating multi-axis controls. A six-rod diagram with axes on both sides survives only if the common horizon direction has nonzero projected momentum strictly smaller than either asymptotic momentum. At higher count the same strict upper bound applies to splits. Extra-axis rings require \(h<1/50\); one-sided survivors require at least four finite axes and \(h<1/117\). [One-sided six-rod theorem](notes/ring-six-one-sided-exclusion.md) · [Split obstruction](notes/ring-split-spin-cancellation.md) · [Arbitrary one-sided bounds](notes/ring-one-sided-size-spin.md)

**What the searches resolve.** Seven-rod signed solutions with both spin signs can balance three specified corners while the fourth remains unbalanced. Two projected exterior mass conditions can hold with every corner unbalanced on three primitive layouts. Interval contraction certifies the roots and all open-rod signatures. On six rods two near-extremal partial-balance minima retain a raw defect above 3.74. No search has triggered the discovery rule. Testing all admissible windings of the reconstructed split data and extending the middle-frame proof past one intervening axis are the next steps. [Partial balances](notes/ring-seven-partial-duality.md) · [Local minima](notes/ring-partial-critical.md) · [Reconstruction](notes/ring-returning-reconstruction.md)

**Reproduction.** Local branch `rings-2026-11-28` starts at `10544b0`, with the brief at `5583d03`, the conditional one-spin exterior theorem at `74e26ff`, and the one-sided six-rod proof at `1d18121`. New Lean results are **provisional: awaiting user review**. Full build passed 3,689 jobs; both independent reduction checks passed.

| Task | UTC activity window, 28 Nov | Uncached input | Output | Total incl. cached |
| --- | --- | ---: | ---: | ---: |
| A, split and family proofs | 17:10–19:04 | 368,999 | 267,707 | 47,431,202 |
| B, one-sided limits | 17:10–19:04 | 250,197 | 201,233 | 31,502,054 |
| C, search and local merge | 17:10–18:34 | 336,383 | 125,521 | 44,199,248 |
| D, native Lean | 17:16–19:00 | 492,987 | 173,318 | 57,365,441 |
| Independent review | 17:13–19:04 | 1,632,856 | 182,867 | 33,141,547 |
| Director and shared checks | 17:10–19:04 | 800,077 | 307,647 | 100,373,388 |

Overlapping wall-clock windows and repository token counts through 19:04 UTC. The ten-hour run continues through 03:10:30 UTC on 29 November.
