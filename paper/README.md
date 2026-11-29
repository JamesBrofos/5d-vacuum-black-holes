# One horizon and two rotations

[Read the manuscript (PDF)](main.pdf)

This working draft explains how two rotations constrain the shape of a black
hole in five-dimensional vacuum gravity.
The introduction traces the question from the first spherical solutions to
black rings and the proposed black lens.
The preliminaries use smooth manifolds, tensor calculus, and Lie group actions
to define the causal and symmetry assumptions of the classification.

The two classification theorems determine the balanced rod diagrams of a
single horizon and identify the exterior as Myers–Perry or Pomeransky–Sen'kov
under the stated geometric and uniqueness hypotheses. The final example shows why
the interval lengths matter. A spherical hole and two rings can all have the
same mass and angular momenta.

## Reviewing the draft

Read the PDF for the typeset equations and figures. In the pull request, open
**Files changed** to leave a comment on the corresponding source passage. For a
question spanning several passages, a PR comment with the theorem number, figure
number, or a short quotation is enough.

| Source | What it covers |
| --- | --- |
| [main.tex](main.tex) | Introduction and history of the classification problem |
| [spacetimes.tex](spacetimes.tex) | The spacetime class and its global hypotheses |
| [orbits.tex](orbits.tex) | Rotation orbits, Weyl coordinates, and horizon topology |
| [boundary.tex](boundary.tex) | Rod data, corner balance, and the index bound |
| [chains.tex](chains.tex) | The one-axis ring and the rod diagram theorem |
| [exteriors.tex](exteriors.tex) | Matching rods to metrics and uniqueness |
| [transport.tex](transport.tex) | Rod matrices and the analytic reduction |

The [figures directory](figures/) contains the TikZ sources for the
[causal diagram](figures/fig-doc.tex), [rotation orbits and Weyl
coordinates](figures/fig-coordinates.tex), [split rods](figures/fig-split.tex),
[horizon models](figures/fig-horizons.tex), and
[equal-charge example](figures/fig-charges.tex).
The PDF links formal results to their Lean declarations at the revision used
for the draft.

## Building the PDF

From the repository root, run the following with a full TeX Live or MacTeX
installation. LuaLaTeX typesets the text and figures. BibTeX processes the
[bibliography](references.bib), and `latexmk` reruns the tools until the
citations and cross-references settle.

```sh
cd paper
latexmk -lualatex main.tex
```

The output is `main.pdf`. When editing the source, start new sentences on fresh
lines and wrap prose and captions at 80 columns. Display equations can keep
their mathematical alignment.
