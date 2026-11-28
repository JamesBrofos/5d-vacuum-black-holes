# Study state

**Active 17:10:30 UTC on 28 November 2026.** Working branch `rings-2026-11-28`, from `10544b0`. Literal raw Target R is false. [Exact witness](notes/ring-target-lattice.md). We continue the primitive-lattice, smooth-corner classification from the published inputs. The [current brief](briefs/2026-11-28-ring-classification.md) runs through 03:10:30 UTC on 29 November. [Current report](REPORT-2026-11-28-rings.md). [Study report](REPORT-2026-11-28-bubbles.md) · [Signed rod system](notes/general-conjecture.md) · [Geometric inputs](notes/trust-boundary.md)

| Assignment | Current work |
| --- | --- |
| A | Exact balanced ring family, quantities it saturates and the first interior corner of a split chain. |
| B | Small-positive-horizon limits, especially one-sided returning chains. |
| C | Enumerate and search surviving six- and seven-rod diagrams, with the shared discovery rule. |
| Director / D | Family controls, independent checks, raw-system Lean exclusions, combinatorics and review. |

## Results

A spherical horizon has only the two exterior axes, and its exterior in the published uniqueness class is Myers–Perry. The conditional Lean corollary matches the physical horizon interval and both signed momenta. Its axiom report contains only `propext`, `Classical.choice` and `Quot.sound`. [Sphere classification](notes/sphere-classification.md) · [Lean statement](lean/BlackLens/SphereClassification.lean)

All five-rod rings fail simultaneous balance. For a split diagram the two nonzero outer slopes give incompatible bounds for the product of the balanced residues. The four-rod balanced ring at \(h=3/7\) remains the control. [Five-rod split proof](notes/split-ring-closure.md) · [Same-side estimate](notes/bubble-five-rod.md)

For an arbitrary ring with two or more finite axes, full balance requires \(h<1/50\). One-sided terminal balances require \(h<1/117\) by the [retained time-value proof](notes/ring-terminal-time-value.md). At any index two balanced exterior corners on opposite sides force \(h<1/50\) and bound the total finite length. [Sharper pressure bound](notes/ring-split-pressure-budget.md). [Time budget](notes/ring-time-budget.md) For a split chain the exterior residues differ by more than one. The smaller residue must occur on the side with zero outer slope and total finite length exceeding the other side's total by more than \(h\). For a one-sided chain terminal balance forces zero slope and full balance requires \(h<1/16\) and a length-dependent spin bound. These are reviewed hand proofs with exact checks. [Outer corners](notes/split-ring-outer-corners.md) · [All placements, spin and angular bounds](notes/ring-horizon-residues.md)

The 61,922-evaluation near-extremal survey produced no discovery. Of 1,248 continuation stages, 508 were signed, length-eligible and passed the open-rod tests. Interval controls certify isolated six-gauge roots, nonzero corner gaps and all open-rod signs, with the full symmetry residual enclosed below \(10^{-40}\). [Search and limitations](notes/split-ring-near-extremal.md)

## Open case

Two nonzero asymptotic angular momenta and three or more finite axes at small positive \(h\). For the surviving split ordering the outer scalar constraints admit a rational point. The interior corners and transported residues must still be imposed. One-sided chains returning to the opposite exterior generator also remain open. The exactly extremal horizon lies outside the positive-length system.

The primitive search has 174 eligible final fits among 528 on eight layouts; another 76,084 native evaluations gave four interval-certified signed roots. No discovery trigger. On the six-rod survivor either of two corner pairs can balance exactly, and the product of all three ratios can be one with all gaps nonzero. [Coverage](notes/ring-survivor-search.md) · [Contraction on partial-balance surfaces](notes/ring-partial-balances.md)

A vanishing asymptotic angular momentum excludes extra ring axes at any count, in any placement, by the independently reviewed [native time-jump induction](notes/ring-one-spin-terminal-jump.md). The remaining six-rod one-sided two-spin case reduces to a single pattern, \(L,H,L,(1,1),L,R\), up to reflections. See [penultimate lattice proof and collapse estimates](notes/ring-interior-one-side.md).

Every fully balanced split ring needs |v·j|<min(|j₁|,|j₂|), excluding both exterior directions for the common horizon cycle v at any count. [All-count proof](notes/ring-split-spin-cancellation.md). In the solitary parallel class, relatively balanced collapse is also excluded. [Reviewed proof](notes/ring-split-solitary-parallel.md)
