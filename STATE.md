# Active split-ring study · 2026-11-28 21:22 UTC

Started at 20:36:16 UTC, deadline 2026-11-29 04:36:16 UTC. Local branch `split-rings-2026-11-28` from `b7010bc`. [Active brief](briefs/2026-11-28-split-rings.md) · [Live report](REPORT-2026-11-28-split.md) · [Earlier report](REPORT-2026-11-28-rings.md) · [Result ledger](RESULTS.md)

## Open theorem

Theorem S would exclude fully balanced signed primitive split rings with at least three finite axes on the smaller exterior-pivot side against any nonempty opposite list. Both spins are nonzero and the open range is strictly between zero and 1/50 in horizon length. Orient the smaller side left. Its first finite generator is the opposite exterior and the next is diagonal. The first jump satisfies 1/2 < |z| < |τ| < 1. At seven rods only the winding-two minus turn at nonzero projected spin remains. [Three-corner theorem](notes/ring-split-first-time.md) · [Seven-rod reduction](notes/ring-singleton-first-time.md)

## Established inputs

The native Lean results exclude lenses, spheres with extra axes, all one-sided index-zero diagrams with extra axes, and every extra-axis diagram with either spin zero. All five-rod ring placements now have one native theorem with controls. The projected spin magnitude on a balanced primitive split ring lies below both exterior spin magnitudes. The six-rod split, arbitrary-opposite smaller-pivot doubleton and seven-rod zero-projection exclusions have independently reviewed hand proofs. The nonprimitive 22/91 control shows why the lattice hypothesis matters. [Prior handoff](REPORT-2026-11-28-rings.md) · [Five-rod theorem](lean/BlackLens/RingFiveRodClassification.lean) · [Doubleton](notes/ring-smaller-doubleton-classification.md)

## Assignments and handoff

- **A · Theorem S.** The doubleton identifies the diagonal with the horizon neighbor. On longer lists its spin discrepancy has ordinary contributions between the second corner and the horizon. Independent review verified the replacement bound on their signed sum. Control the remaining j₂+zj₁ and the amount of mass that can lie before the next balanced node. Independent review verified E_R > 10⁻⁹ and a uniform positive lower bound on the total span. A proposed complete hand proof, using the first and second finite generators in complementary pressure ranges, is with a fresh skeptic. [Proposed all-count proof](notes/ring-split-all-pressure.md) [Proposed mixed cost](notes/ring-split-first-mixed-cost.md)
- **B · Lean.** Five rods and all three inherited drafts are complete. Native weighted angular periods and arbitrary opposite-list pressures now build. Assemble the two signed spin costs and the small-diagonal branch for the arbitrary-opposite doubleton, then the remaining native exclusions. No existing module in lean/BlackLens/ may be edited.
- **C · Reviews and search.** The seven-rod projection-gap proof passed independent review. Independent interval checks verified both three-corner enclosures and found their smaller pivot on the singleton right. Matched searches and 24 edge paths gave worst-corner relative gaps 0.367600 at seven rods and 0.377336 at eight, with large raw gaps. Continue minimizing directly on the signed lower-gauge system. [Previous controls](notes/ring-three-one-search-pause.md)
- **Director.** Keep report and ledger current, commit each verified result and run all three independent checks at the final tip. Assemble the classification only after S is proved and formalized.
