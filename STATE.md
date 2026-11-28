# Study state

**Active.** The [dedicated brief](briefs/2026-11-28-ring-classification.md) runs from 17:10:30 UTC on 28 November through 03:10:30 UTC on 29 November 2026. The research branch is `rings-2026-11-28`, based on `10544b0`. At the user's separate request a specialist fast-forwarded local main to bubbles at that commit. [One-page report](REPORT-2026-11-28-rings.md) · [Ledger](RESULTS.md) · [Published geometric inputs](notes/trust-boundary.md)

| Assignment | Work at 20:18 UTC |
| --- | --- |
| A | Extend the all-winding six-rod proof to every split ring with two finite axes on the smaller-pivot side. |
| B | Resolve arbitrary opposite chains facing one finite axis, starting on the zero-projected-spin sheet. |
| C / Director | Search the exceptional seven-rod winding-two minus turn on and off exact cancellation, and derive the signed three-axis moment bounds. |
| D | Check the arbitrary-count native split projected-spin theorem, its reflection and finite-axis spin estimates in Lean. |

## Established classification

Within the published regular analytic class of five-dimensional vacuum black holes with one nondegenerate horizon, indices at least two are excluded, spherical horizons have the Myers–Perry exterior, and the four-rod ring is Pomeransky–Sen’kov up to coordinate reversals. The literal signed system omits the primitive angular lattice and admits an [exact nongeometric counterexample](notes/ring-target-lattice.md). The remaining geometric question includes primitive axes and smooth ordinary lattice corners.

**Every fully balanced one-sided ring has exactly one finite axis**, for either spin, every positive horizon length and arbitrarily many axes and windings. The theorem now follows in Lean from the raw signed system, for either spin and arbitrary primitive rod representatives, including both coordinate orderings. The geometric input interface implies the four-rod diagram, and both balanced ring controls instantiate the native theorem. [Lean classification](lean/BlackLens/RingOneSidedAllSpins.lean) · [Short hand proof](notes/ring-one-sided-terminal-mass.md)

**When either asymptotic momentum vanishes, all placements are classified in Lean.** The native theorem and the conditional physical corollary cover Myers–Perry and the singly spinning ring, including the both-zero Tangherlini case. New Lean results are provisional pending user review. The latest full build passed 3,730 jobs, and both independent Python checks passed. [Native result](lean/BlackLens/RingEitherMomentumClassification.lean) · [Exterior corollary](lean/BlackLens/RingOneSpinExteriorClassification.lean)

## Remaining split rings

Every primitive six-rod ring is excluded for both spins and arbitrary positive lengths, by the independently reviewed [six-rod hand proof](notes/ring-split-six-classification.md) and the one-sided Lean theorem. Any remaining diagram has at least seven rods, two nonzero spins, finite axes on both sides and normalized horizon length below 1/50. Its projected momentum has magnitude strictly smaller than either exterior spin. Already the two smooth balanced exterior corners force [strict spin ordering](notes/ring-split-spin-order.md).

At zero projected momentum the two-plus-two seven-rod layout is excluded at every winding. The three-plus-one layout reduces to the winding-two minus turn with smaller outer pivot greater than two and a first spatial jump strictly between one half and one. A native targeted search is running; both stationary seven-rod layouts have interval-certified signed controls. No discovery-rule candidate has appeared. [Two-plus-two proof](notes/ring-seven-projected-zero.md) · [Three-plus-one reduction](notes/ring-three-one-projected-zero.md) · [Exact-ratio search](notes/ring-seven-zero-search.md)
