# Single-horizon classification at the ring boundary

**A fully balanced one-sided ring has exactly one finite axis.** The theorem covers any number of primitive rods with smooth lattice junctions, both spins, and all positive horizon lengths. In the published analytic, stationary, biaxially symmetric vacuum class, this leaves the four-rod Pomeransky–Sen’kov family whenever all finite axes lie on one side. Lean proves the result from the native signed system, including both orientations and both balanced control examples. In the hand proof, the distance-weighted mixed angular moment and the mandatory last ordinary pole give incompatible bounds on the same spin. [Native theorem and geometric diagram](lean/BlackLens/RingOneSidedAllSpins.lean) · [Hand proof](notes/ring-one-sided-terminal-mass.md) · [Four-rod identification](notes/one-axis-ring.md)

**If either physical angular momentum is zero, the classification holds at all placements in Lean.** In this sector the published geometric hypotheses imply Myers–Perry or the singly spinning black ring. The general index bound excludes lens horizons; the strict bound and exterior uniqueness settle spheres. The nongeometric signed system alone admits a rational balanced counterexample with a nonprimitive lattice frame, making lattice admissibility essential. [Native one-spin proof](lean/BlackLens/RingEitherMomentumClassification.lean) · [Conditional geometric corollary](lean/BlackLens/RingOneSpinExteriorClassification.lean) · [Rational counterexample](notes/ring-target-lattice.md)

**Every primitive six-rod ring is excluded.** The independently reviewed split proof combines two corner pressures and the spin on a finite axis parallel to the opposite exterior. It covers arbitrary positive lengths and windings. The first open diagrams have seven rods, finite axes on both sides, two nonzero angular momenta of unequal magnitude, and normalized horizon length below 1/50. At zero projected momentum, the two-plus-two layout is excluded, and the three-plus-one layout reduces to a single winding-two turn. The positive-length discovery search has found signed, partially balanced points. On the exact cancellation sheet the best maximum relative gaps in the two layouts were 0.3811 and 0.4194, respectively. The remaining tests concern nonzero projection and additional interior axes, where the two measured spin terms acquire an extra residue. [Six-rod proof](notes/ring-split-six-classification.md) · [Ordered spins](notes/ring-split-spin-order.md) · [Seven-rod cancellation](notes/ring-three-one-projected-zero.md) · [Certified search](notes/ring-seven-zero-search.md)

**Reproduction.** On local branch `rings-2026-11-28` from `10544b0`, the one-sided Lean result is `3f4d64d`, the one-spin exterior theorem `74e26ff`, the six-rod proof `fba9d58`, and the seven-rod zero-projection results `6da0bbf` and `2228a2b`. The last complete Lean build passed 3,730 jobs; both independent reduction scripts passed. New Lean results are **provisional: awaiting user review**.

| Task | UTC activity window, 28 Nov | Uncached input | Output | Total incl. cached |
| --- | --- | ---: | ---: | ---: |
| A, split and family proofs | 17:10–20:15 | 555,596 | 490,789 | 81,914,609 |
| B, one-sided and inverse arguments | 17:10–20:07 | 462,971 | 387,238 | 63,584,161 |
| C, search and local merge | 17:10–18:34 | 336,383 | 125,521 | 44,199,248 |
| D, native Lean | 17:16–20:15 | 1,199,240 | 363,351 | 120,652,383 |
| Independent review | 17:13–20:15 | 2,618,527 | 300,648 | 55,712,903 |
| Director and shared checks | 17:10–20:15 | 1,369,964 | 543,953 | 169,433,277 |

Overlapping activity windows and repository token counts through 20:15 UTC. The ten-hour run continues through 03:10:30 UTC on 29 November.
