# Study state

**Active.** The [dedicated brief](briefs/2026-11-28-ring-classification.md) runs from 17:10:30 UTC on 28 November through 03:10:30 UTC on 29 November 2026. The research branch is `rings-2026-11-28`, based on `10544b0`. At the user's separate request a specialist fast-forwarded local main to bubbles at that commit. [One-page report](REPORT-2026-11-28-rings.md) · [Ledger](RESULTS.md) · [Published geometric inputs](notes/trust-boundary.md)

| Assignment | Work at 20:00 UTC |
| --- | --- |
| A | Resolve the finite positive-length higher-winding six-rod split. Couple the affine spin costs to the two pressures. |
| B | Use the reviewed native time cofactors and signed partition to reconstruct horizon angular readings for unequal nonzero projected spins. |
| C | Exercise exact and near cancellation, both winding extensions and larger winding in six- and seven-rod split charts. Certify the best signed controls and check the shared discovery guard. |
| Director / D | Work on split-spin Lean estimates, exact-cancellation restrictions at both inner junctions, and verification of the discoveries and searches. |

## Established classification

Within the published regular analytic class of five-dimensional vacuum black holes with one nondegenerate horizon, indices at least two are excluded, spherical horizons have the Myers–Perry exterior, and the four-rod ring is Pomeransky–Sen’kov up to coordinate reversals. The literal signed system omits the primitive angular lattice and admits an [exact nongeometric counterexample](notes/ring-target-lattice.md). The remaining geometric question includes primitive axes and smooth ordinary lattice corners.

**Every fully balanced one-sided ring has exactly one finite axis**, for either spin, every positive horizon length and arbitrarily many axes and windings. The theorem now follows in Lean from the raw signed system, for either spin and arbitrary primitive rod representatives, including both coordinate orderings. The geometric input interface implies the four-rod diagram, and both balanced ring controls instantiate the native theorem. [Lean classification](lean/BlackLens/RingOneSidedAllSpins.lean) · [Short hand proof](notes/ring-one-sided-terminal-mass.md)

**When either asymptotic momentum vanishes, all placements are classified in Lean.** The native theorem and the conditional physical corollary cover Myers–Perry and the singly spinning ring, including the both-zero Tangherlini case. New Lean results are provisional pending user review. The latest full build passed 3,730 jobs, and both independent Python checks passed. [Native result](lean/BlackLens/RingEitherMomentumClassification.lean) · [Exterior corollary](lean/BlackLens/RingOneSpinExteriorClassification.lean)

## Remaining split rings

Any remaining diagram needs two nonzero spins, a populated finite axis list on **both** sides, at least three finite axes, a nonparallel horizon generator and normalized horizon length below 1/50. Its projected momentum is strictly smaller in magnitude than either exterior spin. At six rods the projected momentum must be nonzero. Both five-rod arrangements and the six-rod diagonal winding have been excluded. A fully collapsing sequence with all relative gaps tending to zero is excluded at every fixed nonzero six-rod winding, and at every fixed diagonal winding with more axes. Higher six-rod windings and split chains with four or more finite axes remain open at positive lengths. [Six-rod collapse](notes/ring-split-positive-collapse.md) · [Any-count diagonal collapse](notes/ring-finite-axis-spin.md) There has been no discovery-rule trigger. [Split spin cancellation](notes/ring-split-spin-cancellation.md) · [Six-rod diagonal exclusion](notes/ring-split-diagonal-exclusion.md) · [Split search](notes/ring-split-cancellation-search.md)
