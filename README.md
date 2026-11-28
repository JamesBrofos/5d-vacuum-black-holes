# A horizon-index bound for five-dimensional vacuum black holes

For a single nondegenerate horizon, let $p$ be the absolute determinant of the two primitive axial rod vectors immediately adjacent to it. **Balance at every ordinary axis corner forces $p\leq 1$.** The theorem allows any finite number of axis rods on each side and both angular momenta. Its geometric corollary excludes a regular lens horizon $L(p,q)$ with $p\geq 2$ in the five-dimensional, positive-mass, asymptotically flat stationary biaxial vacuum class specified in §2. [Review manuscript (PDF)](black-lens-summary.pdf) · [LaTeX source and figures](black-lens-summary.tex) · [Precise assumptions](notes/trust-boundary.md)

On the bubbles branch the strict exterior estimate shows that a fully balanced spherical horizon has only its two exterior axes. The investigation also gives ring obstructions, sharp extremal controls and a separate two-spin counterexample search. [Bubble investigation](REPORT-2026-11-28-bubbles.md)

## Results to review

| Result | Where to check it |
| --- | --- |
| For signed, symmetric data, $p^2\leq\rho_R/\rho_L$, where each product measures the residue mismatch at ordinary corners on that side. At full balance both products are one. | [General Lean theorem](lean/BlackLens/GeneralSingleHorizon.lean) · [Hand proof](notes/general-index-theorem.md) |
| The left and right normalized exterior bounds agree exactly. In the signed, unbalanced four-rod example of index two, both margins are $1/4$, and the horizon estimate reads $4\leq 21/4$. | [Identity and worked examples](notes/general-exterior-equality.md) · [Lean equality](lean/BlackLens/GeneralExteriorEquality.lean) |
| The four-rod balance function is strictly positive for every nonzero winding on the stated residue domain. With five rods the location of the two finite axes gives sharper estimates. | [Four-rod proof](lean/BlackLens/Nonexistence.lean) · [Five-rod results](REPORT-2026-11-28-general.md) · manuscript §5 |
| Four published geometric inputs for the same orbit space, section and Gram matrix imply the horizon exclusion. The global orbit-space and integrability reductions enter as hypotheses. | [Lean interface and corollary](lean/BlackLens/PublishedGeometricInputs.lean) · [Trust boundary](notes/trust-boundary.md) · [Citation audit](notes/citation-audit.md) |
| All four geometric inputs have explicit inhabitants for the static spherical hole (index one) and the balanced rotating ring (index zero). Their Gram matrices satisfy the boundary laws on every open rod. The ring also tests the smooth-corner condition at an actual junction. | [Lean instances](lean/BlackLens/PublishedExampleWitnesses.lean) · [Tangherlini calculation](notes/published-sphere-example.md) · [Ring calculation](notes/published-ring-example.md) · [Section and topology proofs](notes/published-example-sections.md) |

## Verify a checkout

From the repository root, with [Elan](https://github.com/leanprover/elan) and [uv](https://docs.astral.sh/uv/) installed, run

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
./check.sh
uv sync --locked
```

Elan uses the version in `lean-toolchain`. Lake and uv use the checked-in manifests. The build treats Lean warnings as errors, checks that every study module is imported and rejects new axiom declarations. Inspect the printed axioms of the main theorems. The geometric inputs appear as parameters in the corollary's type.

For the worked inequalities and the direct comparison against the published rotating ring metric, run

```sh
uv run python scripts/general_exterior_examples.py
uv run python scripts/published_ring_metric.py
```

For the exterior principal minors, the horizon interpolation, the five-rod reconstruction and the larger exact examples, run

```sh
uv run python scripts/general_index_form.py
uv run python scripts/general_horizon_form.py
uv run python scripts/independent_five_rod_check.py
uv run python scripts/general_balanced_corner_controls.py
uv run python scripts/general_mixed_controls.py
uv run python scripts/general_rod_search.py --check
```

The last command checks the search implementation on stored inputs. Appendix A distinguishes exact controls from numerical searches. To rebuild the manuscript and its four vector figures, run `latexmk -pdf black-lens-summary.tex` with a TeX installation that includes TikZ and PGFPlots.

The [results register](RESULTS.md) and [study state](STATE.md) track individual proofs and review status. The [reference guide](references/README.md) identifies the source texts. Appendix B of the manuscript records verification details and AI contributions.
