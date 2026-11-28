# Study state

**Updated 16:38 UTC on 28 November 2026.** Completed the first bubble investigation on the local branch bubbles from main at e85e771. [Results and remaining cases](REPORT-2026-11-28-bubbles.md). The notation, signed spectral system, smooth-corner conditions and discovery rule are those of the [general study](REPORT-2026-11-28-general.md). The existing [manuscript](black-lens-summary.pdf) and [geometric trust boundary](notes/trust-boundary.md) are the starting point.

| Assignment | Scope |
| --- | --- |
| Five-rod same-side equations | Windings zero and one, both spins, separate and simultaneous balance, positive-length extremal approach. |
| General obstruction | Examine equality and strictness of the exterior principal Gram estimates on arbitrary rod lists. |
| Independent numerical search | Seek simultaneous balance away from degeneracy with positive finite lengths on both five-rod layouts. Stop immediately on a new signed all-balanced candidate and verify using intervals and complete open-rod checks. |
| Director | Investigate the remaining split ring, coordinate independent proof review and assemble the results. |

The ordinary four-rod balanced ring is the index-zero control. The three-rod Myers–Perry family is the index-one control. A finite rod incident to the horizon can lift to a disc; an axis between ordinary corners can lift to a closed two-sphere. Vanishing of a single corner mismatch can coexist with another nonzero mismatch. The target for a regular spacetime is balance at every ordinary corner.


## Findings and open case

The [sphere classification](notes/sphere-classification.md) matches the physical horizon length and both momenta to Myers–Perry. Hollands–Yazadjiev Theorem 5 supplies rotating exterior uniqueness, and static vacuum uniqueness supplies Tangherlini. The new conditional Lean corollary is [here](lean/BlackLens/SphereClassification.lean). The general proof is complete for spherical rod diagrams. In a diagram with a smooth exterior corner the omitted angular column forces a strict exterior determinant bound. Full balance implies index zero, and a spherical section with the published inputs has no finite axes. The full Lean build passed, and each new result uses only the standard three axioms. [Native proof](lean/BlackLens/BubbleExteriorRigidity.lean) · [Geometric corollary](lean/BlackLens/BubbleRodDiagram.lean)

All five-rod same-side rings fail outer balance. On an outer near-balance sequence, \(h,d,e,|j_2|=O(b^2)\). At winding one both individual corners can balance, on different two-spin families. In the split ring, joint balance requires \(h<9-4\sqrt5\) and asymmetric lengths obeying a strict inequality. Five- and seven-rod two-spin searches triggered no candidate in 1,216 starts, including samples in the surviving split-ring length region. [Five rods and extremality](notes/bubble-five-rod.md) · [Split ring](notes/bubble-split-ring.md) · [Numerical survey](notes/bubble-search.md)

The remaining target is a ring with additional cycles. For the split five-rod case, the horizon neighbors coincide up to sign, so the horizon angular determinant has rank-one endpoint directions. The unresolved regime has unequal finite lengths and two nonzero momenta. The general terminal constraints for longer one-sided rings still allow a chain that returns to the left exterior's shrinking circle with \(h<1/16\). The extremal endpoint itself is outside this spectral system.
