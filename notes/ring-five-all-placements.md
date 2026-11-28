# Five-rod primitive rings at every horizon placement

**Lean, provisional: awaiting user review.** Let the native data be signed and satisfy the primitive angular lattice and unimodular ordinary-corner conditions. If the horizon index is zero and there are two finite axes, full balance is impossible.

There are three horizon placements. If the axes lie on the same side, the one-sided theorem forces their number to be one under full balance. If each side is populated, the total count forces one axis on each side. Smoothness in the exterior lattice and parallel horizon neighbors give the integral relation used by the split five-rod theorem. The two exterior pressure and shifted-time inequalities in its reviewed proof contradict simultaneous balance. The combination uses no additional spin or length restriction. [One-sided theorem](../lean/BlackLens/RingOneSidedAllSpins.lean) · [Split proof](split-ring-closure.md)

The new module exhibits a signed primitive five-rod split witness with both finite lengths positive and a conical defect. It also checks that the balanced singly spinning ring and the Pomeransky–Sen’kov control each have one finite axis. The signed, balanced six-rod example with generator scale 22/91 violates the primitive lattice hypothesis. [Lean statement and controls](../lean/BlackLens/RingFiveRodClassification.lean) · [Lattice control](ring-target-lattice.md)
