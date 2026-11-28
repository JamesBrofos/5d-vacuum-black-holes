# Split-ring study complete · 2026-11-28 22:16 UTC

Local branch `split-rings-2026-11-28` started at `b7010bc` at 20:36:16 UTC. The brief's completion condition was satisfied after D. [Brief](briefs/2026-11-28-split-rings.md) · [Report](REPORT-2026-11-28-split.md) · [Ledger](RESULTS.md)

## Results

- **A · Theorem S.** The native signed system with an admissible lattice cannot balance at any smaller-side count of at least two against any opposite count of at least one. Reflection and the projected-spin bound exclude the possible singleton smaller side of an index-zero split. Both spins can be arbitrary. [Lean theorem](lean/BlackLens/RingTheoremS.lean) · [Reviewed proof](notes/ring-split-all-pressure.md)
- **B · Lean.** Both native pressure ranges, the universal interior time bound, all five- and six-rod cases, the seven-rod zero-projection case, the arbitrary-opposite doubleton and the three inherited drafts are verified. [First interior time](lean/BlackLens/RingUniversalFirstTime.lean) · [Short-time contradiction](lean/BlackLens/RingSplitSmallTimeExclusion.lean) · [Six-rod exact control](lean/BlackLens/RingSixRodSplitWitness.lean)
- **C · Reviews and search.** Independent review validated the seven-rod projected-spin gap and both inherited three-corner enclosures. Both enclosures balance on the larger-pivot side. The unrestricted sampled minimax gap fell from 0.324961 to 0.259990 at seven and eight rods; the first-jump-restricted samples rose from 0.328842 to 0.347012. No candidate appeared. [Numerics](notes/ring-split-count-comparison.md)
- **D · Classification.** The two native shapes are the three-rod spherical diagram and the four-rod ring in either Weyl order. Under the published geometric, realization and uniqueness assumptions the exteriors are Myers–Perry and Pomeransky–Sen'kov, including the singly spinning ring. [Diagram classification](lean/BlackLens/RingFullClassification.lean) · [Physical isometry](lean/BlackLens/RingFullExteriorClassification.lean) · [Independent review of the bridge](notes/ring-full-classification-review.md)

## Geometric review and known solutions

The source review traced the necessary orbit, spectral and smooth-corner inputs, the staticity step, the common marking and the uniqueness theorem. The current exterior comparison still assumes membership of the full doubly spinning Pomeransky–Sen'kov family in the globally hyperbolic uniqueness class. The cited causal analysis proves stable causality. Exact metric comparisons recover Tangherlini, one- and two-spin Myers–Perry, Emparan–Reall, two-spin rings and the thin/fat nonuniqueness at fixed charges. [Source review and exact cases](notes/ring-full-classification.md#review-of-the-geometric-hypotheses) · [Technical summary](classification-summary.pdf)

## Handoff

All new Lean results are provisional, awaiting user review. Start with the native all-count exclusion and the physical comparison hypotheses, including common marking, physical mass normalization and membership in the uniqueness class. The complete library and both independent reduction scripts pass. The one-sided, singly spinning and real-frame controls remain available in the ledger. The seven-rod zero-projection exclusion is formal. Its separate degree-six algebraic control has an existing exact checker; the optional new Lean version of that individual witness was left outside the library. [Exact seven-rod control](notes/ring-interior-split.md)
