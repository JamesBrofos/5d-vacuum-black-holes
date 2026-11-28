# Study state

**Active.** The [dedicated brief](briefs/2026-11-28-ring-classification.md) runs from 17:10:30 UTC on 28 November through 03:10:30 UTC on 29 November 2026. Working branch `rings-2026-11-28` begins at `10544b0`. Main was separately fast-forwarded to bubbles at that commit. [Current report](REPORT-2026-11-28-rings.md) · [Result ledger](RESULTS.md) · [Geometric hypotheses](notes/trust-boundary.md)

| Assignment | Current work |
| --- | --- |
| A | Use horizon-direction angular energies at both ends of split chains, especially a six-rod split with nonzero projected spin. |
| B | Analyze positive finite outer lengths at small horizon length on arbitrary one-sided chains. |
| C | Search the surviving primitive six- and seven-rod charts and certify partial-balance controls. |
| Director / D | Test the full native two-spin equations, prove further ring exclusions and maintain native Lean bridges, controls and independent reviews. |

## Established classification

In the published regular analytic class, indices at least two are excluded, spherical horizons have the Myers–Perry exterior, and a ring with exactly one finite axis belongs to the Pomeransky–Sen’kov family, including singly spinning rings and reversals. The literal signed system without a primitive angular lattice admits an [exact nongeometric six-rod counterexample](notes/ring-target-lattice.md). The remaining target includes the primitive lattice and unit ordinary determinants inherited from regular geometry.

If either asymptotic momentum vanishes, an index-zero diagram has exactly one finite axis, at arbitrary rod count. The [native Lean theorem](lean/BlackLens/RingEitherMomentumClassification.lean) uses [time-jump induction](notes/ring-one-spin-terminal-jump.md) and [full chart reversal](notes/ring-native-reversal.md). The [conditional physical exterior corollary](lean/BlackLens/RingOneSpinExteriorClassification.lean) also builds and handles both-zero momenta separately as Tangherlini. Full Lean build passed 3,702 jobs, with prior passes of both independent scripts. New Lean results are provisional pending user review. Both five-rod placements are also excluded for two nonzero spins.

## Two-spin boundary

Any additional ring axes require at least three finite axes and normalized horizon length below 1/50. With all axes on one side the terminal bounds give h<1/117, a returning outer axis and penultimate direction (1,±1). At any count exact full balance excludes complete collapse, forces total finite-axis length below 1/2, separates the penultimate cumulative length from zero, and gives a uniform positive floor on the second momentum. A [complete middle-frame proof](notes/ring-six-one-sided-exclusion.md) excludes all one-sided six-rod rings, including both nonzero spins. [Size and spin](notes/ring-one-sided-size-spin.md) · [Terminal estimate](notes/ring-terminal-time-value.md) · [Seven-coordinate six-rod reduction](notes/ring-returning-reconstruction.md)

For split chains, the normalized spin along the common primitive horizon generator must be strictly smaller in magnitude than either exterior momentum. This excludes both exterior directions for the horizon generator. At six split rods the common projected momentum must also be nonzero, and the two effective spin readings and their signs are constrained. A six-rod diagonal split cannot become relatively balanced while every length collapses. Its positive-jump branch requires a larger second spin. [Finite inverse and time nodes](notes/ring-exterior-time-nodes.md) · [Diagonal sign sector](notes/ring-split-far-cross.md) [All-count bound](notes/ring-split-spin-cancellation.md) · [Projected-zero exclusion](notes/ring-split-projected-zero.md) · [Diagonal limit](notes/ring-split-six-no-diagonal-collapse.md)

## Open question and tests

Full balance is open on two-spin nonparallel split diagrams with at least three finite axes, and on two-spin one-sided diagrams with four or more finite axes, at small positive h. Native signed controls at six and seven rods can balance all but one ordinary corner or satisfy multiple projected moment tests exactly. The six- and seven-rod searches have not triggered the discovery rule. The next finite cases are nonparallel six-rod splits and the two primitive seven-rod one-sided patterns. Both one-sided seven-rod windings require a positive second angular jump, and every length including the horizon stays uniformly away from zero at exact balance. The winding-two case also requires terminal magnitude above three. [Compactness](notes/ring-collapsing-interior-axis.md) · [Jump obstruction](notes/ring-prefix-sign-obstruction.md) [Certified partial balances](notes/ring-seven-partial-duality.md) · [First pole and outer limit](notes/ring-one-sided-collapse.md)
