# Classification of stationary, biaxially symmetric vacuum black holes with a single nondegenerate horizon in five dimensions

**Under the stated geometric hypotheses, every regular, asymptotically flat, stationary and biaxially symmetric vacuum black hole in five dimensions with a single connected nondegenerate horizon has a domain of outer communication isometric to that of a Myers–Perry black hole or a Pomeransky–Sen'kov black ring.** This includes the static Tangherlini black hole and the singly spinning Emparan–Reall ring. In terms of rod structures, only two balanced diagrams survive: the three-rod spherical diagram and the four-rod ring. Lean excludes every lens horizon of order two or greater and every diagram with extra finite axes, for arbitrary angular momenta, and recovers the lengths and signed spins of the surviving ring from its rod data. [Diagram classification](lean/VacuumBlackHoles/RingFullClassification.lean) · [Four-rod data and exterior theorem](lean/VacuumBlackHoles/RingFourRodPhysicalData.lean)

![Horizon portraits above their rod sequences. Myers–Perry has (0,1) — H — (1,0). Pomeransky–Sen'kov has (0,1) — H — (0,1) — (1,0).](assets/horizon-rod-diagrams.png)

*The copper interval H represents the horizon in the orbit space. The labels tell you which circle of rotation shrinks to zero on each adjoining axis. For Myers–Perry, the second circle (0,1) shrinks at one end and the first (1,0) at the other, giving a horizon section S³. For Pomeransky–Sen'kov, the same circle shrinks at both ends to form S². The other circle runs around the ring, giving S¹ × S².*

This strengthens uniqueness at a fixed rod diagram by determining which diagrams are possible in the first place. [One-page proof sketch](classification-summary.pdf) · [Guide to the notes](notes/README.md)

<details>
<summary><b>Background for non-specialists</b></summary>

In ordinary four-dimensional general relativity, a famous set of uniqueness theorems shows that every stationary black hole in vacuum is a Kerr black hole, fixed entirely by its mass and spin. Add a fifth dimension, as string theory and many models of quantum gravity do, and that simplicity breaks down. In 2002 physicists found a "black ring," whose horizon is shaped like a doughnut rather than a sphere, and the equations seemed to allow many more exotic shapes: horizons that are twisted three-dimensional "lens spaces," and black holes surrounded by extra topological "bubbles." Whether any of these can exist as smooth, physically sensible solutions was an open question. This repository answers it for the standard symmetric setting: black holes that don't change in time, rotate in two independent planes, and have a single non-extremal horizon. In that setting, the only possibilities are the known spherical Myers–Perry black hole and the Pomeransky–Sen'kov black ring. Every other shape is ruled out, because it would require a conical singularity somewhere along its rotation axes. The proof reduces Einstein's equations to a finite set of boundary data along those axes and shows that the smoothness conditions can be met only in those two cases. Every step from the published equations onward is machine-checked in the Lean proof assistant, while the reduction from a full spacetime to that boundary data rests on cited theorems from the literature.

</details>

## What the classification covers

The intended spacetime is five-dimensional, analytic, stationary, asymptotically flat and vacuum, with positive mass, two commuting rotational symmetries and one connected nonextremal horizon. Its domain of outer communication satisfies the global hypotheses of Hollands–Yazadjiev §2, including global hyperbolicity. A *rod* is an interval on the boundary of the space obtained by quotienting out the symmetries. It records where a particular circle of rotation shrinks, or where the horizon lies. Smoothness requires primitive integer rotation generators, smooth axis junctions and balance without a conical defect. [Geometric hypotheses](notes/trust-boundary.md)

The problem began with a proposed black hole with a lens-space horizon. The final obstacle involved rings with extra axis segments on both sides of the horizon. Their number and winding are unbounded. Theorem S accounts for every additional segment in inequalities for the physical angular momenta. Those inequalities exclude balance for the entire class at once. [Original black-lens question](https://arxiv.org/abs/2012.00381) · [Theorem S](lean/VacuumBlackHoles/RingTheoremS.lean) · [Proof on arbitrary rod lists](notes/ring-split-all-pressure.md)

## Main theorems

Start with `rod_diagrams` for the classification of the rod data and `exteriors` for the geometric isometry statement. Both are in one Lean file, with a plain-language explanation of each hypothesis and a direct reference to each proof. [Reviewer entry point](lean/VacuumBlackHoles/Main.lean)

All statements are in Lean, in the library `VacuumBlackHoles`. The native system is the Lucietti–Tomlinson boundary data, written `Signed`; balance at every ordinary axis corner is `Balanced`; and `AdmissibleLattice` requires primitive integer rod vectors with unimodular corners.

| Statement | Lean | File |
| --- | --- | --- |
| Every balanced admissible datum is the three-rod diagram of index one or a four-rod ring | `admissible_balanced_diagram` | [RingFullClassification.lean](lean/VacuumBlackHoles/RingFullClassification.lean) |
| The horizon index obeys \(p^2\le\rho_R/\rho_L\); at balance \(p\le1\), so there are no lens horizons | `index_product_bound`, `balanced_horizon_index` | [GeneralSingleHorizon.lean](lean/VacuumBlackHoles/GeneralSingleHorizon.lean) |
| With any finite axis the bound is strict, so a spherical horizon has no finite axes | `balanced_horizon_index_strict`, `published_spherical_section_no_finite_axes` | [BubbleExteriorRigidity.lean](lean/VacuumBlackHoles/BubbleExteriorRigidity.lean), [BubbleRodDiagram.lean](lean/VacuumBlackHoles/BubbleRodDiagram.lean) |
| Theorem S: no balanced split ring has two or more finite axes on its smaller-pivot side | `smaller_side_split_unbalanced`, `admissible_split_ring_unbalanced` | [RingTheoremS.lean](lean/VacuumBlackHoles/RingTheoremS.lean) |
| The surviving four-rod ring has the lengths and signed spins of a Pomeransky–Sen'kov ring | `published_four_rod_physical_data` | [RingFourRodPhysicalData.lean](lean/VacuumBlackHoles/RingFourRodPhysicalData.lean) |
| Under the published inputs the exterior is Myers–Perry or Pomeransky–Sen'kov | `published_single_horizon_exterior_of_member_data` | [RingFourRodPhysicalData.lean](lean/VacuumBlackHoles/RingFourRodPhysicalData.lean) |
| Lucietti–Tomlinson's four-rod conjecture: the balance polynomial is positive for every winding \(n\ne0\) | `positiveBalance_all`, with corollary `noRegularBlackLens` | [Nonexistence.lean](lean/VacuumBlackHoles/Nonexistence.lean) |

Witness modules (files ending in `Witness.lean`) show that the hypotheses are satisfiable, including signed admissible data with many finite axes, and that both balanced four-rod rings and the three-rod sphere pass. A balanced datum with real-rescaled, nonprimitive frames shows that `AdmissibleLattice` cannot be dropped.

## What Lean checks and what is assumed

The theorems take these published results as explicit hypotheses rather than proving them:

- `PublishedGeometricInputs`: the Hollands–Yazadjiev orbit space and rod structure, the Lucietti–Tomlinson necessary matrix form, smooth corners, and the horizon-topology dictionary. [Statement](lean/VacuumBlackHoles/PublishedGeometricInputs.lean) · [Sources](notes/trust-boundary.md)
- `PublishedExteriorUniqueness`: Hollands–Yazadjiev exterior uniqueness (arXiv:0812.3036, Theorem 5), static uniqueness, and the invariants of the Myers–Perry family. [Statement](lean/VacuumBlackHoles/SphereClassification.lean)
- The invariants of the explicit Pomeransky–Sen'kov metrics (`memberData`). Lean itself derives that a balanced four-rod datum matches one of them.

The orbit-space and spectral reduction relate a regular metric to ordered rods, their endpoint signs and the primitive angular lattice. Smoothness makes the residues cancel at each ordinary axis junction. From these inputs Lean classifies the diagrams and derives the family parameters of an arbitrary balanced four-rod ring. The derivation covers both Weyl orders, independent spin signs and the zero second-spin boundary. [Geometric inputs](lean/VacuumBlackHoles/PublishedGeometricInputs.lean) · [Four-rod derivation](notes/ring-four-rod-chart-inverse.md) · [Citation and sign audit](notes/citation-audit.md#pomeranskysenkov-comparison-in-lt-56)

For the physical conclusion, the measured exterior and the explicit comparison metrics must share a mass normalization and angular frame and satisfy the hypotheses of exterior uniqueness. For the standard nondegenerate doubly spinning ring, the geometric note proves that every inextendible causal curve crosses each level of stationary time. This establishes global hyperbolicity of the comparison exterior throughout the open two-spin family. The proof uses published stable causality and separate estimates at the horizon and infinity. This argument, the passage from a spacetime to rod data, the physical metric realization and the uniqueness theorems are outside Lean. [Cauchy-time proof](notes/ps-exterior-cauchy.md) · [Published stable causality](https://arxiv.org/abs/1010.0213) · [Physical comparison and hypotheses](notes/ring-full-classification.md#review-of-the-geometric-hypotheses)

## Known solutions and checks

| Solution | What is checked |
| --- | --- |
| Schwarzschild–Tangherlini | The static spherical boundary model realizes all four geometric inputs in Lean and gives the three-rod diagram. |
| Rotating Myers–Perry | The one- and two-spin metric checks reproduce all three boundary rods. A Lean example has two nonzero spins of opposite signs. |
| Emparan–Reall ring | A balanced singly spinning boundary model realizes all four geometric inputs. Exact substitution into the published metric checks its boundary Gram matrix and signs on every open rod. |
| Pomeransky–Sen'kov ring | The published metric reproduces the interval and spin formulas across the family. At an exact two-spin point all four boundary rods agree, in both rod orders and all spin-sign choices. |

The familiar nonuniqueness at fixed mass and spins survives. A Myers–Perry hole, a thin ring and a fat ring can share these charges while having three different horizon interval lengths. [Exact comparison](scripts/check_known_exterior_families.py)

[Geometric input examples](lean/VacuumBlackHoles/PublishedExampleWitnesses.lean) · [Rotating spherical witness](lean/VacuumBlackHoles/GeneralTransferRotatingWitness.lean) · [Ring comparison family](lean/VacuumBlackHoles/RingPomeranskySenkovFamily.lean) · [Exact special cases](notes/ring-full-classification.md#controls)

## Reproduce the checks

From the repository root with Elan and uv installed, run

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
./check.sh
uv sync --locked
uv run python scripts/independent_reduction_check.py
uv run python scripts/independent_five_rod_check.py
uv run python scripts/published_ring_metric.py
uv run python scripts/check_known_exterior_families.py
```

To typeset the technical summary, run `pdflatex classification-summary.tex` with a TeX installation.

The checkout pins Lean and Mathlib. The build checks that every study module is imported, treats warnings as errors and rejects new axiom declarations. The main classifications print only `propext`, `Classical.choice` and `Quot.sound`. Their geometric hypotheses appear in the theorem statements. [Toolchain](lean-toolchain)

## How this was produced

This work was carried out by AI systems under the direction of James Brofos, between 27 and 28 November 2026. OpenAI's Codex (model GPT-6.2-astra) proposed the arguments, wrote the notes and the Lean proofs, and ran its own subagent reviews of each argument. Anthropic's Claude (Opus 5.5) wrote the research briefs and reviewed the results independently. It rebuilt the key boundary computations from the published papers ([scripts/independent_reduction_check.py](scripts/independent_reduction_check.py), [scripts/independent_five_rod_check.py](scripts/independent_five_rod_check.py)) and rebuilt pinned commits to confirm the Lean results.

The Lean proofs are machine-checked against Mathlib with only the axioms `propext`, `Classical.choice` and `Quot.sound`. No independent human expert has yet reviewed the mathematics. The places most worth checking are the published inputs above, Theorem S, and the Cauchy-time argument for the comparison ring.

The research record (briefs, logs, run reports, search data, exploratory scripts and superseded Lean modules) is preserved at the tag [`research-record`](https://github.com/JamesBrofos/5d-vacuum-black-holes/tree/research-record). The notes link there for files that are no longer in this tree. [Technical summary source](classification-summary.tex) · [Source papers](references/README.md)
