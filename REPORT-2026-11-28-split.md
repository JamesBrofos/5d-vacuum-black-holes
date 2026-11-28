# Split-ring study · 28 November 2026 · in progress

**Theorem S has an independently reviewed hand proof.** Balance at two outer corners and the next corner on the smaller-pivot side excludes two or more axes on that side against every nonempty opposite list. For large first pressure, the repeated first generator bounds the same physical spin in conflicting directions. For small first pressure, the second generator requires more spin than the exterior time budget supplies. Two independent derivations cover the latter range. The native Lean theorem and the assembled geometric classification remain in progress. [Proof](notes/ring-split-all-pressure.md) · [Independent spectral check](notes/ring-split-all-pressure-review.md) · [Second small-pressure proof](notes/ring-split-left-spin-surplus-review.md)

**Lean, provisional: awaiting user review.** Both scalar pressure ranges, the native three-row angular contraction, the two finite-generator spin bounds, the exact pressure difference and diagonal quantization now build. Lean also checks all five-rod placements, all three inherited drafts, the arbitrary-list time partitions, the repeated-generator costs, the two-corner Schur form and the stronger scalar pivot floor P > 29/10. Signed 2+3 and 4+1 witnesses exercise distinct internal poles. The full build passed 3,785 jobs and both independent reduction scripts passed. Work continues on the universal first-interior time bound and on connecting all measured scalar inputs to one native datum. [First-turn contraction](lean/BlackLens/RingFirstTurnMoment.lean) · [Finite spin bounds](lean/BlackLens/RingFirstTurnSpin.lean) · [Scalar contradiction](lean/BlackLens/RingSplitPressureSectors.lean) · [Result ledger](RESULTS.md)

**Reviewed hand proofs and exact controls.** The proposed seven-rod projected-spin gap passed 11,558 rational boxes. Both inherited three-corner interval roots balance the larger-pivot side, with remaining relative gaps 0.732747 and 0.771290. The longer-list mixed identity retains all intervening ordinary masses. Their cumulative cost gives a uniform opposite mass floor and excludes complete collapse under the three selected balances. The original doubleton argument lost these masses once the second axis ceased to border the horizon. [Projection gap](notes/ring-seven-projection-gap-review.md) · [Enclosures](notes/ring-three-corner-enclosure-review.md) · [Mixed cost](notes/ring-split-first-mixed-cost-review.md) · [Span](notes/ring-split-uniform-span-review.md)

**Numerical gap decreases across the two sampled counts.** The smallest certified worst-corner relative gaps are 0.324961 at seven rods and 0.259990 at eight. Both occur near simultaneous shrinkage, with worst raw gaps 729,181 and 133,384. Inside the necessary first-jump window the respective minima are 0.328842 and 0.347012. The native interval checks include both unbounded axes. No discovery-rule candidate appeared. Two counts leave the large-count trend unresolved. [Search and certificates](notes/ring-split-count-comparison.md)

**Local run.** Started 20:36:16 UTC from `b7010bc` on `split-rings-2026-11-28`. The eight-hour deadline is 04:36:16 UTC. The brief is `25d2974`, the hand proof is `7a04abc`, the alternate is `8f84ae0`, and the native angular contraction is `d0be2d6`. [Brief](briefs/2026-11-28-split-rings.md) · [Current assignments](STATE.md)

| First-hour activity | Uncached input | Output | Total incl. cached |
| --- | ---: | ---: | ---: |
| A · proof and scalar Lean | 283,400 | 149,200 | 24,160,344 |
| B · native Lean, including interior-shift review | 518,527 | 152,846 | 39,671,181 |
| C · independent reviews | 580,944 | 127,152 | 17,153,792 |
| Director, C search and native assembly | 504,655 | 128,368 | 44,261,951 |

Overlapping session usage through 21:36:16 UTC, one elapsed hour. [Accounting](scripts/token_usage.py)
