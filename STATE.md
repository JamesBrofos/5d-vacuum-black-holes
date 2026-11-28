# Active split-ring study · 2026-11-28 22:13 UTC

Started at 20:36:16 UTC, deadline 2026-11-29 04:36:16 UTC. Local branch `split-rings-2026-11-28` from `b7010bc`. [Active brief](briefs/2026-11-28-split-rings.md) · [Live report](REPORT-2026-11-28-split.md) · [Earlier report](REPORT-2026-11-28-rings.md) · [Result ledger](RESULTS.md)

## Current theorem

Theorem S passed Lean in stronger form, with two or more smaller-side axes and any nonempty opposite list. Both spins and every positive horizon length are included. The native index-zero reflection theorem excludes all split rings. All three declarations have only the standard axioms. [Native theorem](lean/BlackLens/RingTheoremS.lean) · [Independently reviewed hand proof](notes/ring-split-all-pressure.md)

## Established inputs

The native Lean results exclude lenses, spheres with extra axes, all one-sided index-zero diagrams with extra axes, and every extra-axis diagram with either spin zero. All five-rod ring placements now have one native theorem with controls. The projected spin magnitude on a balanced primitive split ring lies below both exterior spin magnitudes. The six-rod split, arbitrary-opposite smaller-pivot doubleton and seven-rod zero-projection exclusions have independently reviewed hand proofs. The nonprimitive 22/91 control shows why the lattice hypothesis matters. [Prior handoff](REPORT-2026-11-28-rings.md) · [Five-rod theorem](lean/BlackLens/RingFiveRodClassification.lean) · [Doubleton](notes/ring-smaller-doubleton-classification.md)

## Assignments and handoff

- **A · Theorem S.** The independently reviewed proof is complete, including the arbitrary-opposite doubleton. Both pressure ranges, the alternate left-spin contradiction and the sharp native repeated-generator cost pass Lean. [All-count proof](notes/ring-split-all-pressure.md)
- **B · Lean.** Complete. The universal interior time is strictly short, and the native two-range contradiction eliminates every smaller-side doubleton or longer list. All three inherited drafts build. [First interior time](lean/BlackLens/RingUniversalFirstTime.lean)
- **C · Reviews and search, complete.** Independent checks passed for the seven-rod projected-spin gap and both three-corner enclosures. In 24 direct minimax paths, the smallest certified worst-corner gap fell from 0.324961 at seven rods to 0.259990 at eight. Inside the necessary first-jump window it rose from 0.328842 to 0.347012. No candidate appeared. [Search and certificates](notes/ring-split-count-comparison.md)
- **Director and D.** Assemble the complete native classification and physical comparison corollary against the unconditional split theorem. Both dry runs passed independently, and the full library passed before integration. [Classification review](notes/ring-full-classification-review.md)
