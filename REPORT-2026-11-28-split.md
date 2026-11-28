# Split-ring study · in progress

Started 2026-11-28 at 20:36:16 UTC. Deadline 2026-11-29 at 04:36:16 UTC. Local branch `split-rings-2026-11-28` begins at `b7010bc`. Its first commit, `25d2974`, records the [brief](briefs/2026-11-28-split-rings.md).

**Theorem S remains open.** The task is to exclude full balance for an arbitrary smaller-pivot list of at least three axes against any nonempty opposite list. The proof track starts with the first-axis spin error for ordinary time masses between the first corner and the horizon. The Lean track starts with the reviewed smaller-pivot doubleton exclusion.

**Lean, provisional: awaiting user review.** One theorem now excludes all three five-rod ring placements. It combines the reviewed split and one-sided exclusions, exhibits a signed five-rod witness, and retains both balanced four-rod controls. The full build passed 3,751 jobs. All three new statements use the standard axioms. Both independent reduction scripts passed. An arbitrary-list two-pressure theorem now retains every opposite ordinary time mass and both horizon time masses. The doubleton large-time scalar contradiction now covers both spin orderings. The native small-jump assembly remains open. [Five-rod theorem](lean/BlackLens/RingFiveRodClassification.lean) · [Two pressures](lean/BlackLens/RingOppositeListPressures.lean) · [Large-time theorem](lean/BlackLens/RingDoubletonLargeTime.lean)

**Lean, provisional: awaiting user review.** All three inherited drafts now build. Two establish the native zeroth and first angular period moments. Their signed square form retains every intervening axis, with a nonzero relation on the balanced two-spin ring. The third proves the eight-box first-time polynomial, with an exact negative control outside its range. [Period moments](lean/BlackLens/RingSpatialPeriodReturns.lean) · [Polynomial](lean/BlackLens/RingFirstTimePolynomial.lean)

**Reviewed hand proof with exact computation.** On the remaining seven-rod turn, full balance requires \(\lvert2j_1+j_2\rvert/\sqrt{T}\ge\max(X,B)>j_1^2/1024\). An independent calculation covered 11,558 rational boxes and recovered the signed horizon corrections on both spin sheets. The result controls the normalized projection even as the horizon length shrinks. [Review and controls](notes/ring-seven-projection-gap-review.md)

**Exact interval computation.** The two inherited roots balance all three corners on the **larger-pivot side**. Independent enclosures certify both spin-projection signs and all seven open rods. The fourth relative gaps are 0.732747 and 0.771290, with raw gaps 10.289566 and 2.530577. [Enclosures](notes/ring-three-corner-enclosure-review.md)

**Numerical.** In 192 starts per count the smallest worst-corner relative gaps were 0.462412 at seven rods and 0.578826 at eight. Six fixed-horizon refinements reached 0.442980 and 0.443741 respectively. These samples show no decrease toward zero. Further searches and interval replays are in progress.
