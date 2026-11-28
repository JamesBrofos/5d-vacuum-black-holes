# Instructions for agents

This study classifies balanced single-horizon rod diagrams for five-dimensional stationary biaxial vacuum black holes and investigates the geometric hypotheses that identify their exteriors. It began with Lucietti and Tomlinson's black-lens conjecture. The user starts it with "Read AGENTS.md and STATE.md, then execute," and stops it with "Pause the study."

## Files

| Path | What it holds | Read at startup? |
| --- | --- | --- |
| `STATE.md` | Goal, route, open lemmas, status and assignments | Yes |
| `RESULTS.md` | One row per result that later work may rely on | Yes |
| `notes/problem.md` | Precise statement, known results, and what is taken on trust | Yes |
| `references/` | The 2021 and 2020 Lucietti–Tomlinson papers: PDF, LaTeX source and extracted text | As a task needs |
| `lean/BlackLens/` | Lean modules. All must build with `./check.sh`. | Only the files a task needs |
| `scripts/` | Python computations. `lens_system.py` defines the system. | Only the files a task needs |
| `notes/` | Written mathematics behind each result | Only the files a task needs |
| `drafts/` | Lean files that did not build when the study paused | Only your own drafts |
| `log/` | Dated research log, one file per day | No. Append only. |

## Roles

The **director** runs the study. It owns `STATE.md`, `RESULTS.md` and the log, assigns work, and decides when a step is done. Each **specialist** works on one task from the Assignments table, edits only the files it creates, and reports to the director.

Use the session's subagent tools to run each specialist as its own subagent, with at most three running at a time. Run each skeptic review (see Research rules) in a new subagent that has not seen the argument, rather than in the agent that wrote it. If subagents are unavailable, the director carries out the assignments itself, one at a time and in the listed order, and asks the user to run skeptic reviews in a separate session.

Use the highest reasoning effort for proposing and reviewing mathematics, and a lower effort for builds, bookkeeping and literature searches.

## Starting

1. Read this file, `STATE.md`, `RESULTS.md` and `notes/problem.md`. Don't read anything else yet.
2. The director starts one specialist subagent per row of the Assignments table. Give each its row, this file, and the paths of the files it needs.

## Research rules

- **Work only on the current step in `STATE.md`.** Exploration for the next step is allowed, but nothing from it enters Lean until the earlier steps are done.
- **Claims need exact arithmetic.** Floating point is for exploration only. A claimed identity, sign or bound must be checked in exact rational or algebraic arithmetic, with interval arithmetic, or in Lean.
- **Write the argument before the Lean.** Put the proof in `notes/` first. Then have a skeptic, a new subagent that has not seen the argument, try to break it. Give the skeptic the note and the relevant files, not the author's reasoning. Formalize only what survives.
- **Use the paper's notation.** Use λ_D, λ_H, f^D_μ, j_i, ω_i, D, C and r_a^±, and the paper's terms: rod, rod vector, residue, balance condition, unbalanced moduli space. If you introduce a new parameter, as the paper does with t, u and v, define it by an explicit formula in a note before using it.
- **Test every argument at n = 0.** There the system has genuine regular solutions (the balanced black ring). An argument or certificate that does not fail at n = 0 has an error.
- **Check the literature.** Before claiming something is new, search arXiv and INSPIRE for papers citing arXiv:2012.00381.
- **Stop if a regular solution appears.** If numerics find a candidate with C = 0 satisfying the equations and endpoint inequalities, stop the search. Verify the candidate with interval arithmetic and check the full signature conditions (17)–(18) before reporting it. Verify the axis determinant is negative throughout each open axis rod, including the semi-infinite rods, and the horizon determinant is positive throughout the open horizon rod.
- **Stop at the end of each step.** When a step is done or over budget, the director updates `STATE.md` and reports to the user instead of starting the next step.

## Environment

- If reading or writing anything under `~/Desktop` fails with "Operation not permitted", macOS has revoked the terminal's Desktop access. Run `tccutil reset SystemPolicyDesktopFolder com.mitchellh.ghostty` (the user has authorized this), then retry.
- If the user starts a session with a brief in `briefs/`, follow it. Where the brief conflicts with this file, the brief wins.

## Tools

- **Python:** `uv run python scripts/<name>.py`. The environment has sympy, python-flint (fast exact polynomials and resultants), mpmath, numpy and scipy. Add packages with `uv add <package>`.
- **Julia** is installed with no packages. If you need Gröbner bases, homotopy continuation or sum-of-squares tools, create a project in `scripts/julia/` and add packages there (for example Groebner.jl, HomotopyContinuation.jl or SumOfSquares.jl).
- **z3** can decide small problems in nonlinear real arithmetic.
- **Lean 4.34.1 with Mathlib.** Useful tactics: `field_simp`, `ring`, `linear_combination`, `nlinarith`, `positivity`, `norm_num`.

## Lean

- Each module lives in `lean/BlackLens/` and must be imported by `lean/BlackLens.lean`. `./check.sh` fails if one is missing.
- `./check.sh` builds everything with warnings treated as errors, so `sorry` fails the build. Never add an `axiom`.
- For each main theorem, run `#print axioms` and confirm it uses only `propext`, `Classical.choice` and `Quot.sound`.
- Report a build as passed or failed, with the error text if it failed. Don't write audit reports, hash manifests or replay archives.

## Recording results

- **`RESULTS.md`:** add a row for each result that later work may rely on, with its status.
- **`log/YYYY-MM-DD.md`:** append a short entry per round, timed in UTC. Say what was tried, what worked and what failed. Write a few sentences, not a transcript or build output.
- **`notes/`:** one note per result that needs explaining, in plain mathematical prose with references to the paper's equation numbers.

## Pausing

When the user asks to pause:

1. Tell the specialists to stop at a point where `./check.sh` passes. Move any Lean file that does not build to `drafts/`, and say why in one sentence in `STATE.md`.
2. Rewrite `STATE.md`. Record when it was updated, where each specialist stopped and what it should do next. Keep the file under 5 KB.
3. Add any new rows to `RESULTS.md` and an entry to the day's log.
