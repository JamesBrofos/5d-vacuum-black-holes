# Single-horizon classification at the ring boundary

**If either asymptotic angular momentum vanishes, the only regular solutions in the published analytic, stationary, biaxisymmetric five-dimensional vacuum class are Myers–Perry and the singly spinning black ring.** This covers a connected nondegenerate horizon and any number of finite axes. The determinant bound excludes lens index at least two. A spherical horizon permits only the Myers–Perry diagram. On a ring diagram, the two native time equations determine successive finite-axis jumps. At one spin the last jump is too small to balance two ordinary corners. With one finite axis, the classified family is Pomeransky–Sen’kov, including its singly spinning limit and both signs of each momentum. The all-count one-spin proof passed independent review. Its native Lean induction and scalar contradiction build. [Proof and controls](notes/ring-one-spin-terminal-jump.md) · [Geometric hypotheses](notes/trust-boundary.md) · [Ring family](notes/one-axis-ring.md)

**Two nonzero momenta.** A ring with extra axes needs at least three finite axes and normalized horizon length \(0<h<1/50\). If all finite axes lie on one side, two terminal balances force \(h<1/117\), a terminal axis parallel to the opposite exterior, and a penultimate direction \((1,\pm1)\) in the canonical chart. At any split placement, the spin along the primitive horizon generator must be strictly smaller in magnitude than either asymptotic momentum. This excludes every split whose horizon generator is parallel to an exterior generator. Other split diagrams and one-sided returning chains at small positive \(h\) remain open. Both five-rod placements and the split \(1/50\) bound have native Lean proofs. The sharper one-sided and split-spin results are independently reviewed hand proofs with exact controls. [Split cutoff](notes/ring-native-time-moment.md) · [One-sided cutoff](notes/ring-terminal-time-value.md) · [All-count split spin bound](notes/ring-split-spin-cancellation.md)

**What failed.** Literal Target R omits the primitive angular lattice. A rational static six-rod example satisfies every raw balance and open-rod sign after rescaling its three generators by \(22/91\). The published geometric input supplies primitivity. On primitive two-spin data the product of the conical ratios can equal one with every corner unbalanced. Either of two distinct corner pairs can balance exactly. At \(h=10^{-6}\) certified minima on two such slices retain a raw defect above 3.74. The six- and seven-rod search has found no discovery. We continue the native two-spin searches and couple the interior and exterior angular residues pointwise. [Raw witness](notes/ring-target-lattice.md) · [Certified partial balances](notes/ring-partial-balances.md) · [Local minima](notes/ring-partial-critical.md) · [Exterior duality](notes/ring-exterior-duality.md)

**Reproduction.** Local branch `rings-2026-11-28` starts at `10544b0`, with the brief in `5583d03` and the solitary-axis proof in `4f151dd`. New Lean results are **provisional: awaiting user review**. The last full checkpoint passed 3,659 build jobs and both independent reduction scripts. Main was separately fast-forwarded to bubbles at `10544b0`. [Detailed results](RESULTS.md)

| Task | UTC window, 28 Nov | Uncached input | Output | Total incl. cached |
| --- | --- | ---: | ---: | ---: |
| A, split proofs and ring family | 17:10–18:29 | 263,619 | 152,844 | 28,711,247 |
| B, one-sided proofs | 17:10–18:19 | 141,476 | 102,620 | 15,643,520 |
| C, search and merge | 17:10–18:29 | 313,870 | 105,503 | 35,228,717 |
| D, native Lean | 17:16–18:29 | 380,170 | 125,948 | 44,734,214 |
| Independent review | 17:14–18:29 | 945,722 | 109,769 | 18,368,643 |
| Director and shared checks | 17:10–18:29 | 521,079 | 189,988 | 65,624,475 |

Overlapping activity windows from the repository token counter through 18:28:44 UTC. Scheduled run from 17:10:30 UTC on 28 November to 03:10:30 UTC on 29 November.
