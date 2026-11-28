# Active split-ring study · 2026-11-28 21:56 UTC

Started at 20:36:16 UTC, deadline 2026-11-29 04:36:16 UTC. Local branch `split-rings-2026-11-28` from `b7010bc`. [Active brief](briefs/2026-11-28-split-rings.md) · [Live report](REPORT-2026-11-28-split.md) · [Earlier report](REPORT-2026-11-28-rings.md) · [Result ledger](RESULTS.md)

## Current theorem

An independently reviewed hand proof of Theorem S excludes fully balanced signed primitive split rings with at least three finite axes on the smaller exterior-pivot side against any nonempty opposite list. Both spins are nonzero and the open range is strictly between zero and 1/50 in horizon length. Orient the smaller side left. Its first finite generator is the opposite exterior and the next is diagonal. The first jump satisfies 1/2 < |z| < |τ| < 1. At seven rods only the winding-two minus turn at nonzero projected spin remains. [Three-corner theorem](notes/ring-split-first-time.md) · [Seven-rod reduction](notes/ring-singleton-first-time.md)

## Established inputs

The native Lean results exclude lenses, spheres with extra axes, all one-sided index-zero diagrams with extra axes, and every extra-axis diagram with either spin zero. All five-rod ring placements now have one native theorem with controls. The projected spin magnitude on a balanced primitive split ring lies below both exterior spin magnitudes. The six-rod split, arbitrary-opposite smaller-pivot doubleton and seven-rod zero-projection exclusions have independently reviewed hand proofs. The nonprimitive 22/91 control shows why the lattice hypothesis matters. [Prior handoff](REPORT-2026-11-28-rings.md) · [Five-rod theorem](lean/BlackLens/RingFiveRodClassification.lean) · [Doubleton](notes/ring-smaller-doubleton-classification.md)

## Assignments and handoff

- **A · Theorem S.** The independently reviewed proof is complete, including the arbitrary-opposite doubleton. Both pressure ranges, the alternate left-spin contradiction and the sharp native repeated-generator cost pass Lean. [All-count proof](notes/ring-split-all-pressure.md)
- **B · Lean.** The first-time reduction, sharp exterior estimates and reflection now build. The native interior cofactor and its finite shifted cost have been checked. Derive the final local spin inequality, then remove the time restriction. [First interior time](notes/ring-split-first-time.md)
- **C · Reviews and search, complete.** Independent checks passed for the seven-rod projected-spin gap and both three-corner enclosures. In 24 direct minimax paths, the smallest certified worst-corner gap fell from 0.324961 at seven rods to 0.259990 at eight. Inside the necessary first-jump window it rose from 0.328842 to 0.347012. No candidate appeared. [Search and certificates](notes/ring-split-count-comparison.md)
- **Director and D.** The complete short-time exclusion now passes on the original diagram in both pressure ranges with only the hypothesis τ² ≤ 1. The rod and geometric assembly arguments have passed fresh review. Connect the universal time bound when available, then publish the rod and physical classifications. [Short-time theorem](lean/BlackLens/RingSplitSmallTimeExclusion.lean) · [Classification review](notes/ring-full-classification-review.md)
