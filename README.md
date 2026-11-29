# Classification of stationary, biaxially symmetric vacuum black holes with a single nondegenerate horizon in five dimensions

**Under the stated geometric hypotheses, every regular, asymptotically flat, stationary and biaxially symmetric vacuum black hole in five dimensions with a single connected nondegenerate horizon has a domain of outer communication isometric to that of a Myers–Perry black hole or a Pomeransky–Sen'kov black ring.** This includes the static Tangherlini black hole and the singly spinning Emparan–Reall ring. In terms of rod structures, only two balanced diagrams survive: the three-rod spherical diagram and the four-rod ring. Lean excludes every lens horizon of order two or greater and every diagram with extra finite axes, for arbitrary angular momenta, and recovers the lengths and signed spins of the surviving ring from its rod data. [Diagram classification](lean/VacuumBlackHoles/RingFullClassification.lean) · [Four-rod data and exterior theorem](lean/VacuumBlackHoles/RingFourRodPhysicalData.lean)

![Linked Hopf circles depict the Myers–Perry horizon above its rods (0,1) — H — (1,0). Four spheres along a circle depict the Pomeransky–Sen'kov ring above its rods (0,1) — H — (0,1) — (1,0).](assets/horizon-rod-diagrams.png)

*At left, the Myers–Perry horizon section S³ is pictured through the Hopf fibration in stereographic projection. Each loop is a circle fiber, and every pair links once. At right, four sample S² sections along the ring’s S¹ illustrate the product S¹ × S². Below, the copper interval H represents the horizon in the orbit space. The adjoining axis labels identify which rotational circle shrinks at each end of H. For Myers–Perry, (0,1) shrinks at one end and (1,0) at the other. For Pomeransky–Sen'kov, (0,1) shrinks at both ends, forming the poles of each S².*

This strengthens uniqueness at a fixed rod diagram by determining which diagrams are possible in the first place. [One-page proof sketch](classification-summary.pdf) · [Guide to the notes](notes/README.md)

<details>
<summary><b>Background for non-specialists</b></summary>

In ordinary four-dimensional general relativity, a famous set of uniqueness theorems shows that every stationary black hole in vacuum is a Kerr black hole, fixed entirely by its mass and spin. Add a fifth dimension, as string theory and many models of quantum gravity do, and that simplicity breaks down. In 2002 physicists found a "black ring," whose horizon is shaped like a doughnut rather than a sphere, and the equations seemed to allow many more exotic shapes: horizons that are twisted three-dimensional "lens spaces," and black holes surrounded by extra topological "bubbles." Whether any of these can exist as smooth, physically sensible solutions was an open question. This repository answers it for the standard symmetric setting: black holes that don't change in time, rotate in two independent planes, and have a single non-extremal horizon. In that setting, the only possibilities are the known spherical Myers–Perry black hole and the Pomeransky–Sen'kov black ring. Every other shape is ruled out, because it would require a conical singularity somewhere along its rotation axes. The proof reduces Einstein's equations to a finite set of boundary data along those axes and shows that the smoothness conditions can be met only in those two cases. Every step from the published equations onward is machine-checked in the Lean proof assistant, while the reduction from a full spacetime to that boundary data rests on cited theorems from the literature and on written arguments that are not machine-checked.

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
| The same two diagrams and exteriors from two real characteristic transports of the measured metric | `Review.RealTransport.rod_diagrams`, `Review.RealTransport.exteriors`, `Review.RealTransport.Canonical.exteriors` | [Main.lean](lean/VacuumBlackHoles/Main.lean) |
| Lucietti–Tomlinson's four-rod conjecture: the balance polynomial is positive for every winding \(n\ne0\) | `positiveBalance_all`, with corollary `noRegularBlackLens` | [Nonexistence.lean](lean/VacuumBlackHoles/Nonexistence.lean) |

Witness modules (files ending in `Witness.lean`) show that the hypotheses are satisfiable, including signed admissible data with many finite axes, and that both balanced four-rod rings and the three-rod sphere pass. A balanced datum with real-rescaled, nonprimitive frames shows that `AdmissibleLattice` cannot be dropped.

## What Lean checks and what is assumed

The reviewer entry points expose the geometric inputs explicitly.

- **Published rod matrices.** `PublishedGeometricInputs` supplies the Hollands–Yazadjiev orbit space, primitive rods and horizon topology, smooth axis corners, and the necessary boundary matrices of Lucietti–Tomlinson’s Theorem 4. Their matching uses common endpoint values of the auxiliary matrix. A hand argument derives the matching in regular local coordinates. [Statement](lean/VacuumBlackHoles/PublishedGeometricInputs.lean) · [Sources](notes/trust-boundary.md)
- **Real transports.** With `RealTransportInputs`, Lean derives the same rod matrices at each open-rod ordinate from two real solutions of the characteristic equations for the *same measured metric*. The proof for a general exterior that these solutions have the required boundary data is written mathematics. It uses the smooth metric on each open rod, joint factorization at ordinary corners and horizon poles, and differentiated falloff at spatial infinity to fix the two independent frame normalizations. Lean verifies a complete instance for the physical Tangherlini metric. [Field guide](notes/real-transport-headlines.md) · [Analytic argument](notes/direct-rod-identities.md) · [Physical instance](lean/VacuumBlackHoles/TangherliniRealRods.lean)
- **Exterior uniqueness.** `PublishedExteriorUniqueness` supplies Hollands–Yazadjiev exterior uniqueness (arXiv:0812.3036, Theorem 5), static uniqueness, and the comparison with Myers–Perry. [Statement](lean/VacuumBlackHoles/SphereClassification.lean)
- **Ring comparison.** `memberData` identifies the interval lengths and signed angular momenta of each explicit Pomeransky–Sen'kov metric. Lean derives that a balanced four-rod datum matches one of these members. It also derives `memberData` from the metric’s published Weyl and angular-momentum formulas once the exterior measurements are identified with them, for every native chart parameter at any positive mass. [Comparison proofs](notes/comparison-invariants-lean.md)

The orbit-space and spectral reduction relate a regular metric to ordered rods, their endpoint signs and the primitive angular lattice. Smoothness makes the residues cancel at each ordinary axis junction. From these inputs Lean classifies the diagrams and derives the family parameters of an arbitrary balanced four-rod ring. The derivation covers both Weyl orders, independent spin signs and the zero second-spin boundary. [Geometric inputs](lean/VacuumBlackHoles/PublishedGeometricInputs.lean) · [Four-rod derivation](notes/ring-four-rod-chart-inverse.md) · [Citation and sign audit](notes/citation-audit.md#pomeranskysenkov-comparison-in-lt-56)

For the physical conclusion, the measured exterior and the explicit comparison metrics must share a mass normalization and angular frame and satisfy the hypotheses of exterior uniqueness. For the standard nondegenerate doubly spinning ring, the geometric note proves that every inextendible causal curve crosses each level of stationary time. This establishes global hyperbolicity of the comparison exterior throughout the open two-spin family. The proof uses published stable causality and separate estimates at the horizon and infinity. This argument, the passage from a spacetime to rod data, the physical metric realization and the uniqueness theorems are outside Lean. [Cauchy-time proof](notes/ps-exterior-cauchy.md) · [Published stable causality](https://arxiv.org/abs/1010.0213) · [Physical comparison and hypotheses](notes/ring-full-classification.md#review-of-the-geometric-hypotheses)

**Where to check the real-transport argument.** The boundary estimates deserve particular scrutiny. At a rotating horizon pole the divided metric entries must be jointly smooth as the axis and horizon meet. At infinity the decay must control both separately normalized frames all the way to the rotation axes. These are the geometric steps connecting the measured metric to the Lean hypotheses. [Horizon-pole factorization](notes/weyl-corner-regularity.md) · [Open-rod estimates](notes/real-rod-short-segments.md) · [Normalization at infinity](notes/real-transport-infinity.md)

## Known solutions and checks

| Solution | What is checked |
| --- | --- |
| Schwarzschild–Tangherlini | The physical bulk metric realizes the full real-transport record in Lean, on all three rods and on both incident sides of both endpoints. |
| Rotating Myers–Perry | Exact polynomial identities check both real transports of the physical metric on all three rods for every subextremal spin pair. Lean checks the horizon length and signed momenta. [Myers–Perry calculation](notes/mp-real-transport-inputs.md) |
| Emparan–Reall ring | A boundary model realizes the published matrix interface in Lean. A separate exact calculation checks the real transports on the singly spinning edge of the physical ring family. |
| Pomeransky–Sen'kov ring | The exact calculation uses both real transports of the physical metric on all four rods. It covers both rod orders and both independent spin signs across the balanced subextremal family. [Ring calculation](notes/ring-real-transport-inputs.md) |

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

To reproduce the all-parameter rotating checks, run

```sh
uv run python scripts/check_mp_real_inputs.py
uv run python scripts/check_ring_dressing_gram.py
uv run python scripts/check_ring_real_inputs.py
```

To typeset the technical summary, run `pdflatex classification-summary.tex` with a TeX installation.

The checkout pins Lean and Mathlib. The build checks that every study module is imported, treats warnings as errors and rejects new axiom declarations. The main classifications print only `propext`, `Classical.choice` and `Quot.sound`. Their geometric hypotheses appear in the theorem statements. [Toolchain](lean-toolchain)

## How this was produced

This work was carried out by AI systems under the direction of James Brofos, between 27 and 29 November 2026. OpenAI's Codex (model GPT-6.2-astra) proposed the arguments, wrote the notes and the Lean proofs, and ran its own subagent reviews of each argument. Anthropic's Claude (Opus 5.5) wrote the research briefs and reviewed the results independently. It rebuilt the key boundary computations from the published papers ([scripts/independent_reduction_check.py](scripts/independent_reduction_check.py), [scripts/independent_five_rod_check.py](scripts/independent_five_rod_check.py)) and rebuilt pinned commits to confirm the Lean results.

The Lean proofs are machine-checked against Mathlib with only the axioms `propext`, `Classical.choice` and `Quot.sound`. No independent human expert has yet reviewed the mathematics. The places most worth checking are the published inputs above, the boundary estimates of the real-transport argument, Theorem S, and the Cauchy-time argument for the comparison ring.

The research record (briefs, logs, run reports, search data, exploratory scripts and superseded Lean modules) is preserved at the tag [`research-record`](https://github.com/JamesBrofos/5d-vacuum-black-holes/tree/research-record). The notes link there for files that are no longer in this tree. [Technical summary source](classification-summary.tex) · [Source papers](references/README.md)
