# Five-dimensional vacuum black hole classification

**Only two balanced single-horizon rod diagrams survive the signed equations and the primitive angular lattice in five-dimensional stationary biaxial vacuum gravity.** One has a spherical horizon and three rods. The other is a four-rod black ring. Lean excludes every lens horizon of order two or greater and every diagram with extra finite axes, for arbitrary angular momenta. It also recovers the two lengths and both signed spins of the surviving ring directly from its rod data. [Diagram classification](lean/BlackLens/RingFullClassification.lean) · [Four-rod data and exterior theorem](lean/BlackLens/RingFourRodPhysicalData.lean)

Under the geometric hypotheses below, the exterior is therefore Myers–Perry or Pomeransky–Sen'kov, including the static Tangherlini black hole and the singly spinning Emparan–Reall ring. This strengthens uniqueness at a fixed rod diagram by determining which diagrams are possible in the first place. [One-page proof sketch](classification-summary.pdf)

## What the classification covers

The intended spacetime is five-dimensional, analytic, stationary, asymptotically flat and vacuum, with positive mass, two commuting rotational symmetries and one connected nonextremal horizon. Its domain of outer communication satisfies the global hypotheses of Hollands–Yazadjiev §2, including global hyperbolicity. A *rod* is an interval on the boundary of the space obtained by quotienting out the symmetries. It records where a particular circle of rotation shrinks, or where the horizon lies. Smoothness requires primitive integer rotation generators, smooth axis junctions and balance without a conical defect. [Geometric hypotheses](notes/trust-boundary.md)

The problem began with a proposed black hole with a lens-space horizon. The final obstacle involved rings with extra axis segments on both sides of the horizon. Their number and winding are unbounded. Theorem S accounts for every additional segment in inequalities for the physical angular momenta. Those inequalities exclude balance for the entire class at once. [Original black-lens question](https://arxiv.org/abs/2012.00381) · [Theorem S](lean/BlackLens/RingTheoremS.lean) · [Proof on arbitrary rod lists](notes/ring-split-all-pressure.md)

## What Lean checks and what the geometry supplies

The orbit-space and spectral reduction relate a regular metric to ordered rods, their endpoint signs and the primitive angular lattice. Smoothness makes the residues cancel at each ordinary axis junction. From these inputs Lean classifies the diagrams and derives the family parameters of an arbitrary balanced four-rod ring. The derivation covers both Weyl orders, independent spin signs and the zero second-spin boundary. [Geometric inputs](lean/BlackLens/PublishedGeometricInputs.lean) · [Four-rod derivation](notes/ring-four-rod-chart-inverse.md) · [Citation and sign audit](notes/citation-audit.md#pomeranskysenkov-comparison-in-lt-56)

For the physical conclusion, the measured exterior and the explicit comparison metrics must share a mass normalization and angular frame and satisfy the hypotheses of exterior uniqueness. For the standard nondegenerate doubly spinning ring, the geometric note proves that every inextendible causal curve crosses each level of stationary time. This establishes global hyperbolicity of the comparison exterior throughout the open two-spin family. The proof uses published stable causality and separate estimates at the horizon and infinity. This argument, the passage from a spacetime to rod data, the physical metric realization and the uniqueness theorems are outside Lean. [Cauchy-time proof](notes/ps-exterior-cauchy.md) · [Published stable causality](https://arxiv.org/abs/1010.0213) · [Physical comparison and hypotheses](notes/ring-full-classification.md#review-of-the-geometric-hypotheses)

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
