# Can a regular vacuum ring carry additional finite axes?

**The geometric classification remains open for rings with three or more finite axes at small positive horizon length.** The literal Target R in the brief is false. Its real-valued matrix frames let one scale all three finite generators of a static six-rod control by 22/91. All corner balances and open-rod signs then hold. The generators violate the primitive angular lattice of a smooth spacetime. Lean proves that every published geometric input supplies this lattice. Throughout this report, “admissible” includes it. [Raw counterexample](notes/ring-target-lattice.md) · [Geometric interface](notes/ring-admissible-data.md)

| Result and scope | Verification |
| --- | --- |
| Index at least two is excluded. Index one has only the Myers–Perry diagram. At index zero one finite axis gives the four-rod Pomeransky–Sen’kov diagram up to reflection. Both signs of each spin are covered. | Native Lean theorems and published uniqueness and family inputs. [Sphere](notes/sphere-classification.md) · [Ring family and controls](notes/one-axis-ring.md) |
| Both five-rod placements are excluded for either spin. At any count, a balanced one-sided end must return to the opposite exterior generator. Two terminal balances there force the penultimate direction to be (1,±1) and the squared primary spin above 1/2. One one-sided six-rod winding survives. | Native Lean in the right-sided and split charts. The penultimate and spin restrictions are independently reviewed hand proofs. [Split](notes/split-native-bridge.md) · [One-sided](notes/ring-one-sided-bridge.md) · [Penultimate](notes/ring-interior-one-side.md) |
| Any fully balanced ring with extra axes requires normalized horizon length \(h<1/16\). If both sides have finite axes, balancing just the exterior corners forces \(h<1/50\) and the larger doubled residue above seven. A distance-weighted identity controls both time measures. The four-rod ring saturates an exterior angular bound that every split strictly undersaturates. | Native Lean in both charts, including the combined time moment and total split-length bound. [Native split theorem and controls](notes/ring-native-time-moment.md) [One-sided horizon](notes/ring-one-sided-horizon-bridge.md) · [Split estimate](notes/ring-split-pressure-budget.md) · [Angular bound](notes/ring-interior-split.md) |
| Neither singleton placement on the specified six-rod path realizes the proposed split exterior residues at the target lengths. Signed, unbalanced data realize those lengths with different residues. | Reviewed common-horizon momentum estimates and interval-certified solves. [Proof](notes/ring-split-repeated-axis.md) · [Continuation](notes/ring-gauge-continuation.md) |
| The genuine six-rod survivor can balance corners 1 and 2 or corners 1 and 3 exactly with two spins. Its three conical ratios can have product one with every gap nonzero. A proof for arbitrary chains must control more than that product. | Interval-certified roots on specified slices, complete spectral symmetry and every open-rod sign. [Examples](notes/ring-partial-balances.md) · [Symmetry proof at arbitrary count](notes/inverse-symmetry-lower-gauges.md) |

**Search.** Eight primitive six- and seven-rod layouts produced 174 eligible signed fits in 13,903 evaluations. A further multiscale survey monitored 76,084 evaluations. Four representative gauge roots were isolated by intervals. No physical candidate met the discovery rule. The closest small-horizon branches have appreciable raw gaps even when relative gaps are small. Arbitrary winding, the whole positive-length region and all solution branches have yet to be covered. [Inventory and ranges](notes/ring-survivor-search.md) · [Multiscale samples](notes/ring-multiscale-search.md) · [Gap optimization](notes/ring-implicit-balance-search.md)

**Next work.** Test the two terminal angular residues simultaneously on the one-sided six-rod survivor, extend the argument across additional axes, and continue looking for balanced two-spin points on independent branches. The horizon length is strictly positive throughout.

**Run.** Working locally on `rings-2026-11-28`, from `10544b0`. The brief is `5583d03`; the verified research sequence through this checkpoint ends at `299f9b4` (see `git log 10544b0..299f9b4`). New Lean results are **provisional: awaiting user review**. The last full checkpoint passed 3,645 build jobs and both independent reduction scripts passed. Tip checks are repeated as modules enter the branch. The user-authorized local fast-forward of main to bubbles at `10544b0` was performed separately.

| Task | UTC activity window on 28 Nov | Uncached input | Output | Total incl. cached |
| --- | --- | ---: | ---: | ---: |
| A, ring and split estimates | 17:10–17:55 | 173,100 | 87,549 | 20,144,297 |
| B, one-sided and small-horizon estimates | 17:10–18:05 | 116,253 | 68,056 | 10,864,245 |
| C, counterexample searches and merge | 17:10–18:06 | 279,082 | 86,525 | 26,974,503 |
| D, native Lean | 17:16–18:06 | 256,971 | 78,058 | 22,870,069 |
| Independent review | 17:13–18:06 | 575,936 | 61,201 | 10,267,345 |
| Director and shared checks | 17:10–18:05 | 312,826 | 121,377 | 44,492,571 |

Counts use the repository’s token-usage script through 18:06 UTC. Activity windows overlap. The run started at 17:10:30 UTC and is scheduled through 03:10:30 UTC on 29 November.
