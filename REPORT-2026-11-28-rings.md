# Single-horizon classification at the ring boundary

**A fully balanced one-sided ring has exactly one finite axis.** The theorem covers any number of primitive rods with smooth lattice junctions, both spins, and all positive horizon lengths. In the published analytic, stationary, biaxially symmetric vacuum class, this leaves the four-rod Pomeransky–Sen’kov family whenever all finite axes lie on one side. Lean proves the result from the native signed system, including both orientations and both balanced control examples. In the hand proof, the distance-weighted mixed angular moment and the mandatory last ordinary pole give incompatible bounds on the same spin. [Native theorem and geometric diagram](lean/BlackLens/RingOneSidedAllSpins.lean) · [Hand proof](notes/ring-one-sided-terminal-mass.md) · [Four-rod identification](notes/one-axis-ring.md)

**If either physical angular momentum is zero, the classification holds at all placements in Lean.** In this sector the published geometric hypotheses imply Myers–Perry or the singly spinning black ring. The general index bound excludes lens horizons; the strict bound and exterior uniqueness settle spheres. The nongeometric signed system alone admits a rational balanced counterexample with a nonprimitive lattice frame, making lattice admissibility essential. [Native one-spin proof](lean/BlackLens/RingEitherMomentumClassification.lean) · [Conditional geometric corollary](lean/BlackLens/RingOneSpinExteriorClassification.lean) · [Rational counterexample](notes/ring-target-lattice.md)

**Open cases have finite axes on both sides and two nonzero spins.** The common horizon generator must be nonparallel to either exterior and its projected momentum strictly smaller in magnitude than both asymptotic spins; extra axes require normalized horizon length below 1/50. Both five-rod layouts and the diagonal six-rod split are excluded. No sequence on a fixed six-rod winding can have all lengths and all relative mismatches tend to zero. The same holds for diagonal horizon directions at any fixed count with extra rods. The finite-length positive-jump sector at higher winding and longer split chains remain open. Partial corner balances occur on signed seven-rod controls. The search has found no fully balanced example. The immediate analytic test is the positive-jump higher-winding six-rod split. [Six-rod collapse](notes/ring-split-positive-collapse.md) · [Diagonal collapse](notes/ring-finite-axis-spin.md) · [Certified search](notes/ring-split-winding-survey.md)

**Reproduction.** Local research branch `rings-2026-11-28` begins at `10544b0`, with the brief at `5583d03`, the one-spin exterior theorem at `74e26ff`, the diagonal exclusion at `6f1fa2f` and the one-sided native theorem at `3f4d64d`, and the two general collapse results at `397f8f0` and `751967f`. The full build passed 3,730 jobs and both independent reduction scripts passed. New Lean results are **provisional: awaiting user review**.

| Task | UTC activity window, 28 Nov | Uncached input | Output | Total incl. cached |
| --- | --- | ---: | ---: | ---: |
| A, split and family proofs | 17:10–19:57 | 524,276 | 442,822 | 71,127,738 |
| B, one-sided limits and proof | 17:10–19:56 | 428,838 | 354,116 | 57,718,122 |
| C, search and local merge | 17:10–18:34 | 336,383 | 125,521 | 44,199,248 |
| D, native Lean | 17:16–19:56 | 980,904 | 314,043 | 103,900,771 |
| Independent review | 17:13–19:57 | 2,260,588 | 251,012 | 47,584,240 |
| Director and shared checks | 17:10–19:56 | 1,233,712 | 481,203 | 148,687,715 |

Overlapping activity windows and repository token counts through 19:57 UTC. The ten-hour run continues through 03:10:30 UTC on 29 November.
