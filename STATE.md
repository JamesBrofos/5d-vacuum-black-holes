# Study state

**Active.** The [dedicated brief](briefs/2026-11-28-ring-classification.md) runs from 17:10:30 UTC on 28 November through 03:10:30 UTC on 29 November 2026. The research branch is `rings-2026-11-28`, based on `10544b0`. At the user's separate request a specialist fast-forwarded local main to bubbles at that commit. [One-page report](REPORT-2026-11-28-rings.md) · [Ledger](RESULTS.md) · [Published geometric inputs](notes/trust-boundary.md)

| Assignment | Work at 20:29 UTC |
| --- | --- |
| A | Resolve the nonzero-projection three-plus-one winding-two minus turn. |
| B | Resolve arbitrary opposite chains facing one finite axis, starting on the zero-projected-spin sheet. |
| C / Director | Search the exceptional seven-rod winding-two minus turn on and off exact cancellation, and derive the signed three-axis moment bounds. |
| D | The native split projected-spin theorem and scalar six-rod contradiction build. The remaining formalization concerns the weighted return of repeated native axes. |

## Established classification

Within the published regular analytic class of five-dimensional vacuum black holes with one nondegenerate horizon, indices at least two are excluded, spherical horizons have the Myers–Perry exterior, and the four-rod ring is Pomeransky–Sen’kov up to coordinate reversals. The literal signed system omits the primitive angular lattice and admits an [exact nongeometric counterexample](notes/ring-target-lattice.md). The remaining geometric question includes primitive axes and smooth ordinary lattice corners.

**Every fully balanced one-sided ring has exactly one finite axis**, for either spin, every positive horizon length and arbitrarily many axes and windings. The theorem now follows in Lean from the raw signed system, for either spin and arbitrary primitive rod representatives, including both coordinate orderings. The geometric input interface implies the four-rod diagram, and both balanced ring controls instantiate the native theorem. [Lean classification](lean/BlackLens/RingOneSidedAllSpins.lean) · [Short hand proof](notes/ring-one-sided-terminal-mass.md)

**When either asymptotic momentum vanishes, all placements are classified in Lean.** The native theorem and the conditional physical corollary cover Myers–Perry and the singly spinning ring, including the both-zero Tangherlini case. New Lean results are provisional pending user review. The latest full build passed 3,749 jobs, and both independent Python checks passed. [Native result](lean/BlackLens/RingEitherMomentumClassification.lean) · [Exterior corollary](lean/BlackLens/RingOneSpinExteriorClassification.lean)

## Remaining split rings

Every primitive six-rod ring is excluded for both spins and arbitrary positive lengths, by the independently reviewed [six-rod hand proof](notes/ring-split-six-classification.md) and the one-sided Lean theorem. Any remaining diagram has at least seven rods, two nonzero spins, finite axes on both sides and normalized horizon length below 1/50. Its projected momentum has magnitude strictly smaller than either exterior spin. Already the two smooth balanced exterior corners force [strict spin ordering](notes/ring-split-spin-order.md).

Two finite axes on the side with the smaller pivot are excluded at every rod count and both spins. At seven rods, **the only remaining layout** is the three-plus-one winding-two minus turn, with nonzero projected spin, smaller outer pivot greater than two, and first jump strictly between one half and one. A proof using the signed mixed moments on the first two finite axes and an exact subdivision closes this last layout at zero projected spin. The native two-sided strict spin estimate is now in Lean. A targeted signed search continues in the remaining chart, with no discovery-rule trigger. [Arbitrary-opposite-list proof](notes/ring-smaller-doubleton-classification.md) · [Singleton reduction](notes/ring-singleton-first-time.md) · [Seven-rod zero-projection exclusion](notes/ring-seven-zero-classification.md) · [Native spin theorem](lean/BlackLens/RingSplitSpinCancellation.lean)
