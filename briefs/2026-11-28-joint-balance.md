# Brief: joint balance for the five-rod family

**Mode: autonomous.** The user will not answer questions. Never wait for input. This brief overrides `AGENTS.md` where they conflict. As last night, there are no user approval gates, and the stop conditions below replace "stop at the end of each step and report". Everything else in `AGENTS.md` still applies: exact arithmetic for claims, a written argument and a skeptic review before Lean, the paper's notation, the n = 0 test, and no audit theater.

**The main change from last night: do not stop early.** Last night's run finished its tasks in 30 minutes and stopped, leaving 10 hours and two thirds of the budget unused. Tonight, finishing or stalling on a task means moving to the next item in the queue. You stop only for the reasons listed under rule 6.

## Where things stand

Read `REPORT-2026-11-28.md`, `STATE.md` and the five-rod notes before starting. In brief:

- **Four rods are done.** No regular L(n,1) lens exists for n ≠ 0. The reduction from the 2020 rod matrices and the bound ρ > 2 for |n| ≥ 3 are in Lean, marked provisional and awaiting user review. Claude reviewed them: the build passes, the statements use the original definitions, and the exact-computation scripts rerun cleanly.
- **The five-rod family** is (0,1) | H | (n,1) | (n−1,1) | (1,0), with an L(|n|,1) horizon. The system is in `notes/five-rod-system.md` and `scripts/five_rod_system.py`. There are two corner conditions, B_DE = −(r_D⁺ + r_E⁻) and B_ER = −(r_E⁺ + r_R⁻), and a regular solution needs both to vanish. The relative gap is b_ab = B_ab / (|r_a⁺| + |r_b⁻|).
- **Each corner can balance on its own.** There is an exact static n = 3 point with B_DE = 0, and a certified rotating n = 1 point with B_ER = 0. So no proof that each gap is separately positive can work; any proof must use both corners together.
- **The rotating point is less informative than it looks.** It has λ_D = 0.01 and sits next to the known balanced black ring, which is the D-collapse limit at n = 1. Its inner gap is about 152. Following the outer-balance surface from it, the smallest relative inner gap seen was about 0.6, but the sampling was narrow.
- **The best lead** is in `notes/five-rod-corners.md`. At n = 1 and j₂ = 0, with h = λ_H, d = λ_D, e = λ_E, X = d + f₁ᴰ and t = f₁ᴱ:

  2de(d+h)·X·B_DE + 2e(d+e)(d+e+h)·(X+t)·B_ER = N,

  with N an explicit polynomial. If X > 0, X + t > 0 and N > 0 on admissible data, joint balance is impossible on this slice. An exact counterexample shows the endpoint and open-rod signs alone do not force N > 0, so a proof must use the twelve matrix symmetry equations.
- **A correction to remember.** The n = 0 ring does not escape the four-rod bound through ρ = 1 − r, as the previous brief claimed. At the ring, r = 4/3 and F = 0, so the identity becomes 0/0 there (see `notes/identity.md`). Expect five-rod identities to have similar degenerate points, and check the n = 0 and collapse limits explicitly.

## Ground rules

1. **Git.** Check that `HEAD` contains `e184ba6`, then create branch `joint-balance-2026-11-28` from it. First commit this brief and `scripts/token_usage.py`. Commit after every verified result, so a crash loses little. Never push, never merge, and never touch `main` or `overnight-2026-11-27`. Never contact anyone or post anything.
2. **Lean files.** Do not edit any existing file in `lean/BlackLens/`, including last night's, which await user review. Add new modules and import them in `lean/BlackLens.lean`.
3. **Workspace.** Stay inside `~/Desktop/black-lens`. If reading or writing under `~/Desktop` fails with "Operation not permitted", run `tccutil reset SystemPolicyDesktopFolder com.mitchellh.ghostty` (the user has authorized this), then retry.
4. **Statements and labels.** Statement review works as last night: a note, a Lean witness showing the hypotheses can hold, a control case where the conclusion must fail, and a fresh skeptic review. Mark new Lean results "provisional: awaiting user review". Label every claim Lean, exact computation or numerical.
5. **Budget.** At most 150 million tokens in total, including helper agents. As soon as you start, record the UTC start time in `log/` and keep it. Measure usage with `uv run python scripts/token_usage.py <start>`, and add `--end <time>` for a single task's window. Check after each commit and record per-task usage in the log. At 135M, stop new work, then write the report.
6. **Time and stopping.** Run until the stop time given in the launch prompt, or 10 hours after starting if none is given. Stop before then only if:
   - the budget is reached;
   - an environment failure blocks all work and the fix in rule 3 doesn't help;
   - the whole queue, including the open-ended last item, is exhausted. Say why in the report.

   A finished or stalled task is never a reason to stop.
7. **Stall rule.** If a task has produced no new verified result after a third of its allocation, record exactly where it is stuck and move to the next item. Return to it later if time remains.
8. **Discovery rule.** If a search finds a point with positive lengths, all eight endpoint signs, matrix symmetry within 1e-8, and both relative gaps below 1e-8, stop other work. Certify it with rational interval arithmetic, as in `scripts/five_rod_rotating_corner.py`, including the determinant sign on all five open rods. Write it up as the first item of the report. A point with both relative gaps below 1e-3 is a near-candidate: follow it with continuation before moving on.
9. **Report as you go.** Keep `REPORT-<end date>.md` current after each task, so a crash still leaves a usable report.

## Queue

Start A, B and D in parallel as specialists (at most three at a time). Start C when a specialist slot frees up. B's data feeds A and C, so share it through files in `notes/` or `data/`, not through messages. Allocations are guides; the 150M total is the hard limit.

### A. Prove no joint balance on the n = 1, j₂ = 0 slice (up to 40M)

1. **Check the signs on the data first.** On every accepted n = 1, j₂ = 0 sample from B, and on the certified rotating point, record the signs of X, X + t and N, and the minimum of N after a suitable normalization. If X or X + t can be zero or negative on admissible data, find that region and treat it separately. The identity does not divide by X.
2. **Use the matrix equations.** Find an algebraic certificate that N > 0, modulo the twelve symmetry equations and the gauges, given positive lengths and the endpoint signs. Possible routes include resultants, Gröbner bases with python-flint, and positive combinations of the equations. The four-rod elimination is the model: there, eliminating the residuals gave L·X = 0 and the identity F·c = (H+q)[F + r(s−F)] + X (`notes/identity.md`, `notes/all-rods.md`). Try the analogous rescaled coordinates.
3. **Controls.** The sign-only counterexample in `scripts/five_rod_conditional.py` must fail the hypotheses of any proof. The rotating point must satisfy them, with N > 0. Check the D-collapse limit to the n = 0 ring, where the outer gap is 0, and say what happens to N there.
4. **Lean.** If an argument survives review, prove the slice theorem in a new module, with the rotating point (or a rational nearby admissible point) as the witness.

Partial results count. For example, proving X > 0 on admissible data is a real step.

### B. Map both balance surfaces numerically (up to 40M)

Goal: the strongest numerical evidence for or against joint balance at each winding, plus data for A and C.

- **Windings:** n = −3, …, 4.
- **For each n:** trace the surface B_ER = 0 and minimize |b_DE| on it. Then do the reverse, tracing B_DE = 0 and minimizing |b_ER|. Report the infimum per n and where it is approached.
- **Coverage:**
  - choose λ_D/λ_H and λ_E/λ_H log-uniformly over 1e-3 to 1e3;
  - cover all spin directions, starting from quasi-random points (Sobol or Latin hypercube) as well as continuation from static seeds;
  - include all four collapse limits and the limits where one finite rod is much longer than the other.
- **If an infimum is approached only at a collapse or another boundary,** identify the limiting four-rod or degenerate configuration analytically. That tells A and C where an identity must degenerate.
- **At every accepted sample,** save the eight residues, both gaps, X, X + t, N (on the n = 1, j₂ = 0 slice) and the symmetry residual to a data file.
- **Acceptance** is the same as in `notes/five-rod-search.md`. The discovery rule applies.

### C. Find a joint identity for general n (up to 40M)

Goal: the five-rod analogue of ρ = 1 + r(n²/F − 1). Find weights α, β that are positive on admissible data such that α·B_DE + β·B_ER is manifestly positive modulo the matrix equations.

1. **Generalize the elimination of K.** At n = 1 and j₂ = 0, the time Ernst potentials and ω₂ enter both gaps only through K = j₁(f₀ᴰ + f₀ᴱ − hω₂), and eliminating K produces the identity. Find the corresponding combination for j₂ ≠ 0 and for general n. Use the local corner formula 2B_ab = uMuᵀ + vMvᵀ − (u·c_b + v·c_a)·uMvᵀ from `notes/five-rod-corners.md`.
2. **Do the static case cheaply, as a template.** Lean already excludes static joint balance at n = 1, 2. A static identity for all n is a useful pattern, but static solutions are already excluded by the uniqueness theorem, so keep it short.
3. **Test before proving.** Check candidate inequalities against B's data before attempting a proof.
4. **Deliverables:** `notes/five-rod-joint-identity.md`, plus a Lean module if a theorem emerges.

### D. Check the literature for known solutions in this family (up to 5M, do it early)

At n = 0 the family is an S²×S¹ horizon with a bubble. At n = ±1 it is an S³ horizon with two bubbles (a disc and a sphere). Search arXiv and INSPIRE for regular or explicitly singular vacuum solutions with these rod structures, at any n. Useful search terms include "black ring with a bubble", "black hole with bubbles vacuum", "disc topology", and inverse scattering or Belinski–Zakharov constructions with two finite axis rods.

A known regular solution at some n would be decisive: it would refute nonexistence for that n and become the test case for A–C. Record the findings in `notes/five-rod-literature.md`, with links, and state what each found solution's rod vectors are in our frame.

### E. Backlog (open-ended; work here whenever A–D are finished or stalled)

1. **Five-rod residues in Lean (up to 30M).** Formalize the five-rod rod matrices and prove the eight residue formulas and the gauge and charge equations from them. This mirrors `RodMatrices.lean` and `RodReduction.lean`, and it makes every later five-rod theorem rest on the same footing as the four-rod one.
2. **The other order, L, D, H, E, R.** Here the horizon sits between the two finite rods. Derive and validate its system with collapse checks, run a short numerical survey, and record whether each corner can balance on its own.
3. **The best open lead among A–C.** Go back to it with a fresh approach and a fresh skeptic.

## Report

Before stopping, finish `REPORT-<end date>.md`, keeping it to one page. It must cover:

- each result with its status (Lean, exact, numerical, or "provisional: awaiting user review");
- per winding, the strongest current evidence for or against joint balance;
- what failed and why;
- tokens per task from `scripts/token_usage.py`, and wall-clock time per task;
- the branch and its commits;
- recommended next steps.

Update `STATE.md`, `RESULTS.md` and the day's log, and make sure `./check.sh` passes at the branch tip.
