# Study state

**Updated 16:52 UTC on 28 November 2026.** Working branch `bubbles`, based on local main at `e85e771`. The sphere write-up was delivered separately. [Study report](REPORT-2026-11-28-bubbles.md) · [Signed rod system](notes/general-conjecture.md) · [Geometric inputs](notes/trust-boundary.md)

| Assignment | Completed in this step |
| --- | --- |
| Sphere | Reviewed strictness, equality and controls. Identified the physical comparison data and separated rotating and static uniqueness. |
| Five-rod ring | Closed the remaining unequal-length split case with arbitrary spins, at every positive horizon length. |
| General ring | Derived exterior-corner restrictions for arbitrary split lists, the horizon-length exclusion for every placement with two or more axes, and the remote angular residue identity. |
| Numerical search | Continued unequal two-spin split rings down to \(h=1/256000\), monitoring both absolute and relative balance. Two saved controls have interval enclosures. |
| Director | Independent proof reviews complete. Full Lean build passed in 3,627 jobs. |

## Results

A spherical horizon has only the two exterior axes, and its exterior in the published uniqueness class is Myers–Perry. The conditional Lean corollary matches the physical horizon interval and both signed momenta. Its axiom report contains only `propext`, `Classical.choice` and `Quot.sound`. [Sphere classification](notes/sphere-classification.md) · [Lean statement](lean/BlackLens/SphereClassification.lean)

All five-rod rings fail simultaneous balance. For a split diagram the two nonzero outer slopes give incompatible bounds for the product of the balanced residues. The four-rod balanced ring at \(h=3/7\) remains the control. [Five-rod split proof](notes/split-ring-closure.md) · [Same-side estimate](notes/bubble-five-rod.md)

For an arbitrary ring with two or more finite axes, full balance requires \(h<1-\sqrt3/2\). For a split chain the exterior residues differ by more than one. The smaller residue must occur on the side with zero outer slope and total finite length exceeding the other side's total by more than \(h\). For a one-sided chain terminal balance forces zero slope and full balance requires \(h<1/16\) and a length-dependent spin bound. These are reviewed hand proofs with exact checks. [Outer corners](notes/split-ring-outer-corners.md) · [All placements, spin and angular bounds](notes/ring-horizon-residues.md)

The 61,922-evaluation near-extremal survey produced no discovery. Of 1,248 continuation stages, 508 were signed, length-eligible and passed the open-rod tests. Interval controls certify isolated six-gauge roots, nonzero corner gaps and all open-rod signs, with the full symmetry residual enclosed below \(10^{-40}\). [Search and limitations](notes/split-ring-near-extremal.md)

## Open case

Three or more finite axes at small positive \(h\). For the surviving split ordering the outer scalar constraints admit a rational point. The interior corners and transported residues must still be imposed. One-sided chains returning to the opposite exterior generator also remain open. The exactly extremal horizon lies outside the positive-length system.
