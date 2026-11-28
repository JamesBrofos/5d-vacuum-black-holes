# Active split-ring study · 2026-11-28 21:46 UTC

Started at 20:36:16 UTC, deadline 2026-11-29 04:36:16 UTC. Local branch `split-rings-2026-11-28` from `b7010bc`. [Active brief](briefs/2026-11-28-split-rings.md) · [Live report](REPORT-2026-11-28-split.md) · [Earlier report](REPORT-2026-11-28-rings.md) · [Result ledger](RESULTS.md)

## Current theorem

An independently reviewed hand proof of Theorem S excludes fully balanced signed primitive split rings with at least three finite axes on the smaller exterior-pivot side against any nonempty opposite list. Both spins are nonzero and the open range is strictly between zero and 1/50 in horizon length. Orient the smaller side left. Its first finite generator is the opposite exterior and the next is diagonal. The first jump satisfies 1/2 < |z| < |τ| < 1. At seven rods only the winding-two minus turn at nonzero projected spin remains. [Three-corner theorem](notes/ring-split-first-time.md) · [Seven-rod reduction](notes/ring-singleton-first-time.md)

## Established inputs

The native Lean results exclude lenses, spheres with extra axes, all one-sided index-zero diagrams with extra axes, and every extra-axis diagram with either spin zero. All five-rod ring placements now have one native theorem with controls. The projected spin magnitude on a balanced primitive split ring lies below both exterior spin magnitudes. The six-rod split, arbitrary-opposite smaller-pivot doubleton and seven-rod zero-projection exclusions have independently reviewed hand proofs. The nonprimitive 22/91 control shows why the lattice hypothesis matters. [Prior handoff](REPORT-2026-11-28-rings.md) · [Five-rod theorem](lean/BlackLens/RingFiveRodClassification.lean) · [Doubleton](notes/ring-smaller-doubleton-classification.md)

## Assignments and handoff

- **A · Theorem S.** Independently reviewed hand proof complete, including the arbitrary-opposite doubleton. Both scalar ranges build. Finish the alternate left-spin bound and the sharp native repeated-generator cost. [All-count proof](notes/ring-split-all-pressure.md)
- **B · Lean.** All five-rod placements and three inherited drafts build. Both measured spin inequalities, the reflected time measure and exact 2+3 and 4+1 controls build. The two-corner Schur estimate and alignment build. Connect sharp exterior shifts and the smaller-side length ordering. A separate specialist owns the first interior shifted cofactor, norm and universal time bound.
- **C · Reviews and search.** The seven-rod projection-gap proof passed independent review. Independent interval checks verified both three-corner enclosures and found their smaller pivot on the singleton right. Direct minimax refinement lowered the eight-rod sample to 0.259990 against 0.324961 at seven, with large raw gaps. Continue minimizing directly on the signed lower-gauge system. [Previous controls](notes/ring-three-one-search-pause.md)
- **Director.** The native three-row contraction, diagonal integrality and both finite-generator Gram bounds build. Connect them to the scalar measurement record, then assemble the native classification and published geometric corollary. Keep the report and ledger current. Assemble the classification only after S is proved and formalized.
