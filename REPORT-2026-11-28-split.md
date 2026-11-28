# Split-ring study · in progress

Started 2026-11-28 at 20:36:16 UTC. Deadline 2026-11-29 at 04:36:16 UTC. Local branch `split-rings-2026-11-28` begins at `b7010bc`. Its first commit, `25d2974`, records the [brief](briefs/2026-11-28-split-rings.md).

**Theorem S remains open.** The task is to exclude full balance for an arbitrary smaller-pivot list of at least three axes against any nonempty opposite list. The proof track starts with the first-axis spin error for ordinary time masses between the first corner and the horizon. The Lean track starts with the reviewed smaller-pivot doubleton exclusion.

**Lean, provisional: awaiting user review.** One theorem now excludes all three five-rod ring placements. It combines the reviewed split and one-sided exclusions, exhibits a signed five-rod witness, and retains both balanced four-rod controls. The full build passed 3,751 jobs. All three new statements use the standard axioms. Both independent reduction scripts passed. [Theorem and controls](lean/BlackLens/RingFiveRodClassification.lean)

**Numerical.** The two previously enclosed seven-rod three-corner balances and the proposed projection estimate await separate independent reviews. A comparison of smallest observed worst-corner gaps at seven and eight rods is in progress.
