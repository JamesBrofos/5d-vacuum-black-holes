# Single-horizon classification at the ring boundary

**A fully balanced one-sided ring has exactly one finite axis.** The theorem covers any number of primitive rods with smooth lattice junctions, both spins, and all positive horizon lengths. In the published analytic, stationary, biaxially symmetric vacuum class, this leaves the four-rod Pomeransky–Sen’kov family whenever all finite axes lie on one side. Lean proves the result from the native signed system, including both orientations and both balanced control examples. In the hand proof, the distance-weighted mixed angular moment and the mandatory last ordinary pole give incompatible bounds on the same spin. [Native theorem and geometric diagram](lean/BlackLens/RingOneSidedAllSpins.lean) · [Hand proof](notes/ring-one-sided-terminal-mass.md) · [Four-rod identification](notes/one-axis-ring.md)

**If either physical angular momentum is zero, the classification holds at all placements in Lean.** In this sector the published geometric hypotheses imply Myers–Perry or the singly spinning black ring. The general index bound excludes lens horizons; the strict bound and exterior uniqueness settle spheres. The nongeometric signed system alone admits a rational balanced counterexample with a nonprimitive lattice frame, making lattice admissibility essential. [Native one-spin proof](lean/BlackLens/RingEitherMomentumClassification.lean) · [Conditional geometric corollary](lean/BlackLens/RingOneSpinExteriorClassification.lean) · [Rational counterexample](notes/ring-target-lattice.md)

**Six rods are excluded, and only one seven-rod diagram remains.** The six-rod hand proof covers both spins, every winding and all positive lengths. More generally, two finite axes on the side with smaller exterior residue preclude balance at any rod count. At seven rods the only surviving order, up to reflection and signs, is \(L,R,(1,1),(2,1),H,(2,1),R\). Its projected spin must be nonzero. The other sectors fail through a pressure contradiction or the signed angular moments at the two successive finite axes. At larger counts, any survivor requires both exterior spins nonzero and unequal, normalized horizon length below 1/50, and finite axes on both sides. The projected spin must be smaller in magnitude than either exterior spin, now verified in Lean. The counterexample search has found signed controls, including points in the surviving jump window. All certified examples have nonzero conical gaps. The next tests couple the remaining three-plus-one horizon angular readings and study larger two-sided lists. [Six-rod proof](notes/ring-split-six-classification.md) · [Arbitrary opposite list](notes/ring-smaller-doubleton-classification.md) · [Seven-rod reduction](notes/ring-singleton-first-time.md) · [Exact cancellation exclusion](notes/ring-seven-zero-classification.md)

**Reproduction.** On local branch `rings-2026-11-28` from `10544b0`, the one-sided and one-spin Lean results are `3f4d64d` and `74e26ff`, the native projected-spin estimate is `9cb4a5b`, the six-rod proof is `fba9d58`, and the seven-rod restrictions are `192b044`, `8a92781` and `d5a09e9`. The full build passed 3,749 jobs and both independent reduction scripts passed. New Lean results are **provisional: awaiting user review**.

| Task | UTC activity window, 28 Nov | Uncached input | Output | Total incl. cached |
| --- | --- | ---: | ---: | ---: |
| A, split and family proofs | 17:10–20:25 | 613,978 | 513,711 | 87,020,937 |
| B, one-sided and inverse arguments | 17:10–20:26 | 529,042 | 417,754 | 66,518,508 |
| C, search and local merge | 17:10–18:34 | 336,383 | 125,521 | 44,199,248 |
| D, native Lean | 17:16–20:23 | 1,286,227 | 385,025 | 127,222,228 |
| Independent review | 17:13–20:26 | 2,833,245 | 322,990 | 59,620,619 |
| Director and shared checks | 17:10–20:26 | 4,670,768 | 1,732,785 | 557,401,313 |

Overlapping activity windows and repository token counts through 20:26 UTC. The ten-hour run continues through 03:10:30 UTC on 29 November.
