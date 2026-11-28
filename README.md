# Five-dimensional vacuum black hole classification

**Lean proves that a balanced, admissible single-horizon rod diagram is either the three-rod spherical diagram or the four-rod black ring.** This excludes lens horizons of order two or greater and rules out additional finite axes, for arbitrary spins and every positive horizon length. With the geometric reduction, comparison-family data and exterior uniqueness hypotheses described below, the black hole exterior is isometric to a Myers–Perry black hole or a Pomeransky–Sen'kov ring, including the singly spinning Emparan–Reall ring. [Diagram theorem](lean/BlackLens/RingFullClassification.lean) · [Exterior theorem](lean/BlackLens/RingFullExteriorClassification.lean) · [One-page technical summary](classification-summary.pdf)

## What the classification covers

The intended spacetime is five-dimensional, analytic, stationary, asymptotically flat and vacuum, with positive mass, two commuting rotational symmetries and one connected nonextremal horizon. A *rod* is an interval on the boundary of the space obtained by quotienting out the symmetries. It records where a particular circle of rotation shrinks, or where the horizon lies. Smoothness requires primitive integer rotation generators, smooth axis junctions and balance without a conical defect. [Geometric hypotheses](notes/trust-boundary.md)

The problem began with a proposed black hole with a lens-space horizon. The final obstacle involved rings with extra axis segments on both sides of the horizon. Their number and winding are unbounded. Theorem S accounts for every additional segment in inequalities for the physical angular momenta. Those inequalities exclude balance for the entire class at once. [Original black-lens question](https://arxiv.org/abs/2012.00381) · [Theorem S](lean/BlackLens/RingTheoremS.lean) · [Proof on arbitrary rod lists](notes/ring-split-all-pressure.md)

## What Lean checks and what the geometry supplies

Lean checks the diagram classification from the signed rod equations, the admissible angular lattice and ordinary corner balances. For the exterior theorem, published results relate a regular spacetime to those equations, identify the physical interval lengths and momenta of the comparison families, and give uniqueness in a common angular frame. Both exteriors must satisfy the global hypotheses, including a globally hyperbolic domain of outer communication. For the doubly spinning comparison ring, the cited causal analysis establishes stable causality. Membership in the global uniqueness class remains an explicit input. [Geometric reduction](lean/BlackLens/PublishedGeometricInputs.lean) · [Physical comparison and source checks](notes/ring-full-classification.md#review-of-the-geometric-hypotheses) · [Causality result](https://arxiv.org/abs/1010.0213)

## Known solutions and checks

| Solution | What is checked |
| --- | --- |
| Schwarzschild–Tangherlini | The static spherical boundary model realizes all four geometric inputs in Lean and gives the three-rod diagram. |
| Rotating Myers–Perry | The one- and two-spin metric checks reproduce all three boundary rods. A Lean example has two nonzero spins of opposite signs. |
| Emparan–Reall ring | A balanced singly spinning boundary model realizes all four geometric inputs. Exact substitution into the published metric checks its boundary Gram matrix and signs on every open rod. |
| Pomeransky–Sen'kov ring | The published metric reproduces the interval and spin formulas across the family. At an exact two-spin point all four boundary rods agree, in both rod orders and all spin-sign choices. |

The familiar nonuniqueness at fixed mass and spins survives. A Myers–Perry hole, a thin ring and a fat ring can share these charges while having three different horizon interval lengths. [Exact comparison](scripts/check_known_exterior_families.py)

[Geometric input examples](lean/BlackLens/PublishedExampleWitnesses.lean) · [Rotating spherical witness](lean/BlackLens/GeneralTransferRotatingWitness.lean) · [Ring comparison family](lean/BlackLens/RingPomeranskySenkovFamily.lean) · [Exact special cases](notes/ring-full-classification.md#controls)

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

The checkout pins Lean and Mathlib. The build checks that every study module is imported, treats warnings as errors and rejects new axiom declarations. The main classifications print only `propext`, `Classical.choice` and `Quot.sound`. Their geometric hypotheses appear in the theorem statements. [Toolchain](lean-toolchain) · [Results register](RESULTS.md) · [Research history](log/2026-11-28.md)

AI agents contributed to the arguments, source checks, Lean proofs, computations and exposition. The results are provisional pending independent human review. [Technical summary source](classification-summary.tex) · [Source papers](references/README.md)
