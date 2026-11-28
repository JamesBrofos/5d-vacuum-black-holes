# Black lens study

The [review manuscript](black-lens-summary.pdf) presents a Lean-checked horizon-index bound for a five-dimensional, asymptotically flat, stationary, biaxisymmetric vacuum black hole with a single nondegenerate horizon. For arbitrary finite axial rod lists and unrestricted angular momenta, the original signed spectral data and balance at every axis corner imply that the index is at most one. Published geometric results give the exclusion of regular lens-space horizons of index at least two under the stated global hypotheses. [Source and figures](black-lens-summary.tex) · [Precise assumptions](notes/general-conjecture.md) · [Lean theorem](lean/BlackLens/GeneralSingleHorizon.lean)

The study began with the simplest four-rod structure. In that case the moduli equations, positive rod lengths and three axis residue signs imply strict positivity of the balance function for every nonzero winding. [Four-rod problem](notes/problem.md) · [Four-rod theorem](lean/BlackLens/Nonexistence.lean)

## Starting, pausing and restarting

- **To start or restart,** open a new agent session in this folder and say: "Read AGENTS.md and STATE.md, then execute." Start a new session rather than resuming an old one.
- **To pause,** tell the director "Pause the study." It stops the specialists, rewrites `STATE.md`, and updates `RESULTS.md` and the log.
- **To see where things stand,** read `STATE.md` (one page) and `RESULTS.md`.

The general single-horizon study is complete. The [general report](REPORT-2026-11-28-general.md) records the milestones and exact checks. The [review manuscript](black-lens-summary.pdf) develops the proof from the original rod data.

## Layout

| Path | Contents |
| --- | --- |
| `README.md` | This guide |
| `AGENTS.md` | Instructions for the agents: roles, research rules, tools, pausing |
| `STATE.md` | Goal, route, open lemmas, status and assignments |
| `RESULTS.md` | Results that later work may rely on, with their status |
| `notes/problem.md` | The precise problem, known results, and what is taken on trust |
| `references/` | The 2021 and 2020 Lucietti–Tomlinson papers: PDF, LaTeX source and extracted text. They are not in git; `references/README.md` explains how to download them. |
| `lean/BlackLens/` | Lean sources; `lean/BlackLens.lean` imports them all |
| `scripts/` | Python computations. `lens_system.py` defines the system and `check_special_cases.py` checks it. |
| `drafts/` | Lean files that did not build when the study paused |
| `log/` | Research log, one file per day |
| `check.sh` | Lean build |
| `lakefile.toml`, `lean-toolchain` | Lean project: Lean 4.34.1 and a pinned Mathlib revision |
| `pyproject.toml`, `uv.lock` | Python environment |

## Building and running

- `latexmk -pdf black-lens-summary.tex` builds the manuscript and its four vector figures.
- `./check.sh` builds the Lean library, treating warnings (including `sorry`) as errors. It also fails if a module is not imported by `lean/BlackLens.lean` or if a file declares an `axiom`.
- `uv run python scripts/check_special_cases.py` checks the transcribed equations against the paper.
- `uv run python scripts/residues.py` checks all six residue formulas against the rod matrices and the published special cases.
- After changing the Mathlib revision, run `lake exe cache get` (with `~/.elan/bin` on the PATH) to download prebuilt Mathlib files.

## Trust

The end-to-end spacetime formalization is in progress. The [outer statement](notes/spacetime-target.md) specifies the spacetime hypotheses and remaining geometric implications. The [lens-space construction](lean/BlackLens/HorizonLensQuotient.lean) tests the topology definitions for every coprime pair, including higher-index horizons. The [spacetime metric](lean/BlackLens/SpacetimeVacuum.lean) defines the vacuum equation intrinsically and checks it on five-dimensional Minkowski space.

Lean derives the endpoint residue signs, corner balance and index bound from the normalized rod data, boundary determinant formulas and regular corner metric. The geometric corollary uses Lucietti and Tomlinson’s spacetime-to-boundary reduction and the orbit-space and horizon topology results of Hollands and Yazadjiev. [Boundary metric theorem](lean/BlackLens/RegularMetricIndex.lean) · [General hypotheses and sources](notes/general-conjecture.md) · [Four-rod assumptions](notes/problem.md)
