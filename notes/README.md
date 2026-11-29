# Guide to the notes

Lean checks the classification from its stated inputs. The notes also contain hand arguments connecting those inputs to spacetime geometry, and exact calculations for known metrics. The reviewer entry point gives the formal statements and explains their hypotheses. [Main.lean](../lean/VacuumBlackHoles/Main.lean) Where a note relies on a supporting lemma or a control computation, its link points to the full set of working notes at the tag [`research-record`](https://github.com/JamesBrofos/5d-vacuum-black-holes/tree/research-record/notes). That set also contains the independent reviews and the exploratory calculations.

## The problem and its inputs

| Note | Contents |
| --- | --- |
| [problem.md](problem.md) | The original question, whether a regular vacuum black lens exists, and what was already known |
| [trust-boundary.md](trust-boundary.md) | The published geometric inputs and how they enter the Lean statements |
| [citation-audit.md](citation-audit.md) | Each cited result checked against its source, including the Pomeransky–Sen'kov sign conventions of Lucietti–Tomlinson §5.6 |
| [general-conjecture.md](general-conjecture.md) | The signed rod system for one horizon and any number of finite axes |
| [ring-target-lattice.md](ring-target-lattice.md) | Why integer rod vectors are essential: a balanced datum with rescaled real frames |
| [ring-admissible-data.md](ring-admissible-data.md) | The primitive lattice condition in native variables, derived from the published inputs |

## From the spacetime metric to the rod matrices

| Question | Where to look |
| --- | --- |
| What does the alternative Lean record require? | [Field guide](real-transport-headlines.md), [same-metric construction and rational continuation](real-transport-matrix-form.md) and [canonical orientation of finite generators](canonical-generator-signs.md). |
| Where do the required metric expansions come from? | Hand proofs of the [open-rod form](open-rod-regularity.md), the [joint expansion at an ordinary corner or a horizon pole](weyl-corner-regularity.md), the [future-horizon chart](future-horizon-polar-chart.md) and the [elliptic regularity upgrade](elliptic-rod-regularity.md). |
| How do two real solutions fix the boundary matrices? | [Ordered rod argument](direct-rod-identities.md), [flat characteristic equations](real-flat-transport-construction.md), [pairing conservation](bz-real-conservation.md), [normalization at infinity](real-transport-infinity.md), [short-segment estimates](real-rod-short-segments.md) and [limit of the scaled pairing](real-rod-pairing-limit.md). The notes identify each Lean implication and each geometric premise. |
| Which regularity does the published route use? | [Review of LT Theorem 4](theorem4-analytic-step.md), [required limits](bz-regularity.md), [global normalization](bz-global-transport.md), [matching at a node](bz-bounded-node-transport.md) and [spatial infinity](bz-complex-spatial-infinity.md). [Literature and scope](analytic-literature.md). |
| Which checks come from specific metrics? | [Tangherlini in Lean](tangherlini-real-transport-instance.md), [all four Myers–Perry cut sides](mp-real-transport-inputs.md), [all six ring cut sides](ring-real-transport-inputs.md), [comparison intervals and charges](comparison-invariants-lean.md), [rotating frames](bz-canonical-rotating.md), [physical ring Gram](ring-dressing-physical-gram.md), [direct three-rod check](no-frame-rotating-rods.md) and [static conical control](static-rod-identities.md). |

## The four-rod black lens

| Note | Contents |
| --- | --- |
| [statement.md](statement.md) | Lucietti and Tomlinson's four-rod conjecture: positivity of the balance polynomial from three endpoint signs |
| [all-rods.md](all-rods.md) | The same positivity for every nonzero winding |

## Lenses and spheres with any number of rods

| Note | Contents |
| --- | --- |
| [general-index-form.md](general-index-form.md) | Gram decompositions of the exterior residues and a common positive form |
| [general-horizon-form.md](general-horizon-form.md) | The angular quadratic form on the horizon interval |
| [general-index-theorem.md](general-index-theorem.md) | The bound \(p^2\le\rho_R/\rho_L\): a balanced horizon has index at most one, so there are no lenses |
| [bubble-rigidity.md](bubble-rigidity.md) | With any finite axis the bound is strict, so a spherical horizon has no finite axes |
| [sphere-classification.md](sphere-classification.md) | A spherical horizon has the Myers–Perry exterior |

## Rings

| Note | Contents |
| --- | --- |
| [one-axis-ring.md](one-axis-ring.md) | The only ring diagram with one finite axis, identified through Lucietti–Tomlinson §5.6 |
| [ring-one-spin-terminal-jump.md](ring-one-spin-terminal-jump.md) | If either angular momentum vanishes, a balanced ring has exactly one finite axis |
| [ring-one-sided-classification.md](ring-one-sided-classification.md) | A balanced ring with all finite axes on one side has exactly one |
| [ring-one-sided-terminal-mass.md](ring-one-sided-terminal-mass.md) | The shorter one-sided argument formalized in Lean |
| [ring-split-first-time.md](ring-split-first-time.md) | Split rings: the three-corner reduction fixes the first two directions on the smaller-pivot side |
| [ring-split-all-pressure.md](ring-split-all-pressure.md) | Theorem S: no balanced split ring has two or more finite axes on its smaller-pivot side |

## Assembly and the exterior

| Note | Contents |
| --- | --- |
| [ring-full-classification.md](ring-full-classification.md) | The case analysis and the comparison with Myers–Perry and Pomeransky–Sen'kov |
| [ring-four-rod-chart-inverse.md](ring-four-rod-chart-inverse.md) | Recovering the lengths and signed spins of the balanced four-rod ring |
| [ps-exterior-cauchy.md](ps-exterior-cauchy.md) | Global hyperbolicity of the Pomeransky–Sen'kov comparison exterior. This argument is outside Lean. |
