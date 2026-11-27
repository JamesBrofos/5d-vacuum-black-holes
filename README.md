# Black lens study

This study, started on November 27, 2026, uses AI agents to look for a Lean-checked proof that regular vacuum black lenses do not exist. The setting is five-dimensional, asymptotically flat, stationary vacuum black holes with two rotational symmetries, an L(n,1) lens-space horizon and the simplest rod structure.

Lucietti and Tomlinson (arXiv:2012.00381, JHEP 2021) reduced the question to whether a system of polynomial equations and inequalities in seven variables has real solutions. They proved nonexistence in three special cases and gave numerical evidence for the general doubly spinning case. This study proves their algebraic nonexistence and positive-balance conjectures for every nonzero integer n, with both angular momenta unrestricted. The balance proof uses only three residue signs from (19), namely r_L⁺ < 0, r_D⁻ > 0 and r_R⁻ > 0. The geometric conclusion inherits the papers’ four-rod and nondegeneracy assumptions. [Lean theorems](lean/BlackLens/Nonexistence.lean)

`notes/problem.md` has the precise statement.

## Starting, pausing and restarting

- **To start or restart,** open a new agent session in this folder and say: "Read AGENTS.md and STATE.md, then execute." Start a new session rather than resuming an old one.
- **To pause,** tell the director "Pause the study." It stops the specialists, rewrites `STATE.md`, and updates `RESULTS.md` and the log.
- **To see where things stand,** read `STATE.md` (one page) and `RESULTS.md`.

The route in `STATE.md` has four steps with budgets, $50k in total. The director stops and reports to you after each step. Before step 2 begins, review the main theorem statement in `lean/BlackLens/Statement.lean`, which step 0 produces. Everything later depends on that statement being right.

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

- `./check.sh` builds the Lean library, treating warnings (including `sorry`) as errors. It also fails if a module is not imported by `lean/BlackLens.lean` or if a file declares an `axiom`.
- `uv run python scripts/check_special_cases.py` checks the transcribed equations against the paper.
- `uv run python scripts/residues.py` checks all six residue formulas against the rod matrices and the published special cases.
- After changing the Mathlib revision, run `lake exe cache get` (with `~/.elan/bin` on the PATH) to download prebuilt Mathlib files.

## Trust

Lean checks only the algebra. The reduction from the Einstein equations to this algebra comes from the two Lucietti–Tomlinson papers. `notes/problem.md` lists exactly which steps are taken on trust and which still need review.
