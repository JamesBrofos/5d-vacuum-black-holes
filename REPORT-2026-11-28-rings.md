# Single-horizon classification at the ring boundary

**A fully balanced one-sided ring has exactly one finite axis.** The theorem covers any number of primitive rods with smooth lattice junctions, both spins, and all positive horizon lengths. In the published analytic, stationary, biaxially symmetric vacuum class, this leaves the four-rod Pomeransky–Sen’kov family whenever all finite axes lie on one side. The proof weights the mixed angular residues by their distance to the penultimate junction. The resulting Cauchy inequality conflicts with the norm of the same two components on the horizon. A fresh skeptic rederived the signs, checked the frame choice and reproduced the polynomial contradiction. Two independent exact computations and eight native signed controls support the hand proof. The balanced four-rod controls have a single ordinary node and exactly unit mixed mass. [One-sided theorem](notes/ring-one-sided-classification.md) · [Four-rod identification](notes/one-axis-ring.md)

**If either physical angular momentum is zero, the classification holds at all placements in Lean.** In this sector the published geometric hypotheses imply Myers–Perry or the singly spinning black ring. The general index bound excludes lens horizons; the strict bound and exterior uniqueness settle spheres. The nongeometric signed system alone admits a rational balanced counterexample with a nonprimitive lattice frame, making lattice admissibility essential. [Native one-spin proof](lean/BlackLens/RingEitherMomentumClassification.lean) · [Conditional geometric corollary](lean/BlackLens/RingOneSpinExteriorClassification.lean) · [Rational counterexample](notes/ring-target-lattice.md)

**Open cases have finite axes on both sides and two nonzero spins.** The common horizon generator must be nonparallel to either exterior and its projected momentum strictly smaller in magnitude than both asymptotic spins; extra axes require normalized horizon length below 1/50. Both five-rod layouts and the diagonal six-rod split are excluded. Higher six-rod windings and longer split chains remain open. Partial corner balances occur on signed seven-rod controls. The search has found no fully balanced example. The immediate analytic test is the positive-jump higher-winding six-rod split. [Diagonal argument](notes/ring-split-diagonal-exclusion.md) · [Split spin restriction](notes/ring-split-spin-cancellation.md) · [Certified partial-balance searches](notes/ring-split-cancellation-search.md)

**Reproduction.** Local research branch `rings-2026-11-28` begins at `10544b0`, with the brief at `5583d03`, the one-spin exterior theorem at `74e26ff`, the diagonal exclusion at `6f1fa2f` and the one-sided hand proof at `ccb0d03`. The native interpolation, pressure and angular lemmas through `321f395` passed the full 3,717-job build. Both independent reduction scripts passed. New Lean results are **provisional: awaiting user review**; the full two-spin one-sided bridge is in progress.

| Task | UTC activity window, 28 Nov | Uncached input | Output | Total incl. cached |
| --- | --- | ---: | ---: | ---: |
| A, split and family proofs | 17:10–19:40 | 492,487 | 390,783 | 64,596,934 |
| B, one-sided limits and proof | 17:10–19:37 | 332,788 | 310,414 | 52,391,426 |
| C, search and local merge | 17:10–18:34 | 336,383 | 125,521 | 44,199,248 |
| D, native Lean | 17:16–19:40 | 865,818 | 264,325 | 85,354,143 |
| Independent review | 17:13–19:40 | 2,052,608 | 231,079 | 44,197,927 |
| Director and shared checks | 17:10–19:40 | 1,123,849 | 428,956 | 131,548,837 |

Overlapping activity windows and repository token counts through 19:40 UTC. The ten-hour run continues through 03:10:30 UTC on 29 November.
