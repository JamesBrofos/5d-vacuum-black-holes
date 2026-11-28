# Split-ring study · 28 November 2026 · in progress

**Theorem S is proved in Lean, provisional: awaiting user review.** Two or more finite axes on the smaller-pivot side cannot balance against any nonempty opposite list, irrespective of the spin signs, horizon winding and positive horizon length. Reflection and the primitive horizon direction exclude every fully balanced split ring. The target passed all 3,686 jobs and the three native theorems print only the standard axioms. [Native theorem](lean/BlackLens/RingTheoremS.lean) · [Hand proof](notes/ring-split-all-pressure.md) · [Independent spectral review](notes/ring-split-all-pressure-review.md)

**Classification in progress.** The native all-count exclusion removes the final split case. The hand assembly of the rod and geometric classifications passed fresh review. Its physical conclusion uses the published four-rod realization, marking and exterior uniqueness assumptions. The complete pre-assembly library passed 3,802 jobs and both independent reduction scripts passed. [Universal first time](lean/BlackLens/RingUniversalFirstTime.lean) · [Classification review](notes/ring-full-classification-review.md) · [Result ledger](RESULTS.md)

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
