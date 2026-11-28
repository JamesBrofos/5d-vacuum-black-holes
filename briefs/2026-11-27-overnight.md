# Overnight brief: November 27–28, 2026

**Mode: autonomous.** The user is asleep and will not answer questions. Never wait for input. This brief overrides `AGENTS.md` where they conflict. In particular, tonight there are no user approval gates, and "stop at the end of each step and report" is replaced by the stop conditions below. Everything else in `AGENTS.md` still applies: exact arithmetic for claims, a written argument and a skeptic review before Lean, the paper's notation, the n = 0 test, and no audit theater.

## Where things stand

The main result is finished and must not be disturbed. Lean proves `balance_pos_of_three_residues`, `no_balance_of_three_residues`, `positiveBalance_all` and `noRegularBlackLens`: for every integer n ≠ 0, the four-rod L(n,1) system has C > 0 given the moduli equations (26)–(27), positive rod lengths and three axis residue signs. The one-page summary (`black-lens-summary.tex`) is committed.

`scripts/independent_reduction_check.py` (by Claude Code) rebuilds the rod matrices of the 2020 general solution and checks the six residue formulas, the identities for D and C, and equations (26)–(27). It also shows that 2021 equation (12) misprints the transition order. Use it as the reference implementation for task 2.

## Ground rules

1. **Protect the result.** Do not edit any existing file in `lean/BlackLens/`. Add new modules only. `./check.sh` must pass at every commit.
2. **Git.** Before any other work, create the branch `overnight-2026-11-27` from `main` and commit the uncommitted files there (the `AGENTS.md` environment section, `scripts/independent_reduction_check.py` and this brief). Commit after each milestone. Leave `main` untouched. Never push, never change GitHub settings, never contact anyone, never post anything.
3. **Stay in this folder.** Do not read or modify `~/Desktop/spade` or anything else outside `~/Desktop/black-lens`.
4. **Desktop access.** If anything under `~/Desktop` fails with "Operation not permitted", run `tccutil reset SystemPolicyDesktopFolder com.mitchellh.ghostty` (authorized by the user), then retry.
5. **Statement review replaces the user's approval.** Every new main Lean statement needs four things before work on its proof counts:
   - a note saying in plain words what it asserts and what geometry it is meant to capture;
   - a Lean witness showing the hypotheses can be satisfied;
   - a control showing it fails where it should (for example, the n = 0 balanced ring);
   - a review by a fresh skeptic subagent that compares the statement with the papers.

   Mark each such result "provisional: awaiting user review" in `RESULTS.md`.
6. **Label every claim** as Lean, exact computation or numerical. Never present numerics as a theorem.
7. **Budget.** At most 150 million tokens tonight (the whole study so far used about 96 million). Stop by 07:00 EST on November 28 (12:00 UTC). Record tokens per task in the log.
8. **Stall rule.** If a task has produced no new verified result after a third of its budget, write down exactly where it stuck and move on.
9. **Discovery rule.** If any search finds a candidate regular solution, with all balance conditions vanishing and all endpoint signs holding, stop all other work. Verify it with interval arithmetic, check the full signature conditions (17)–(18) on every open rod, and write it up as the first item of the morning report.

## Tasks

Run tasks 1 and 2 first, as the director, since they are short. Then run tasks 3 and 4 in parallel, as separate specialists (at most three specialists at a time).

### 1. Close the sharp bound (up to 10M tokens)

The summary says the infimum ρ = 2 for |n| ≥ 3, on the exceptional locus 1 − ω₁(ω₁ − n f₀ᴰ) = 0, lies outside Lean. Here ρ = C / [λ_D(λ_H + λ_D)]. Either prove in Lean that every endpoint-admissible point on that locus has ρ > 2 when |n| ≥ 3, or record precisely what blocks the proof. Change the summary only if its claims change.

### 2. Explain the key identity (up to 10M tokens)

On the main chart, Lean proves ρ = 1 + r(n²/F − 1), with r = 2r_R⁻ > 0 and 0 < F < 1 (`scaledC_generic_ratio`). Write `notes/identity.md`, explaining:
- what r and F are in terms of the rod data;
- where n² comes from;
- why the n = 0 ring escapes, since there ρ = 1 − r.

This note is the basis for the paper and for task 4.

### 3. Formalize the reduction from the general solution (up to 50M tokens)

Goal: shrink what is taken on trust to the main theorem of arXiv:2008.12761.

- **(a) Define the matrices in Lean.** Define the rod matrices X_a(z, k), the transitions P_a = X_a(z_a, k)⁻¹ X_{a+1}(z_a, k) (the 2020 order, not the misprinted 2021 (12)), C = diag(−1, 1, −1), and F_L, F_H, F_D, F_R for this four-rod structure. Use the asymptotic relations (25) and units 8M/(3π) = 1, as in the reference script.
- **(b) Residues.** Prove that the residues of the adapted diagonal entries at the rod endpoints equal `rLPlus`, `rDMinus` and `rRMinus`, and if feasible the other three. A residue here is the value of (k − z_a)·F̃(k) at k = z_a. Avoid real analysis: work with explicit fractions, and let sympy produce closed forms that Lean checks with `field_simp` and `ring`, split into steps if large.
- **(c) Equations.** Prove that equation (27) is equivalent to the gauge condition b^D(z₂) = 0, and that equation (26) is equivalent to the 1/z conditions on b^L₀ (in the transposed form) and on b^R₀.
- **(d) The 2020 theorem as a hypothesis.** State the conclusions of the 2020 theorem for this rod structure as an explicit Lean structure. Include the metric on each rod given by X_a(z, z)F_a(z), the gauge and asymptotic conditions, positive rod lengths, and the sign conditions on the adapted entries. Prove that the structure implies the hypotheses of `balance_pos_of_three_residues`, and hence C > 0. For the residue signs, document whether they are derived from positivity on the open rods or taken as the endpoint conditions (19).

Partial progress is valuable: (a) and (b) alone already turn the residue formulas from derived inputs into theorems.

### 4. The next rod structure (up to 70M tokens)

Goal: test whether rotation alone can balance the next-simplest single-horizon structures. These have one horizon and two finite axis rods, which is where the supersymmetric L(n,1) lenses with |n| > 2 live.

- **(a) Choose the structure.** From the literature (Lucietti–Tomlinson 2020 §2; Kunduri–Lucietti; Tomizawa; Breunholder–Lucietti), list the admissible five-rod structures, where adjacent axis rod vectors have |det| = 1. Pick the most natural family with an integer parameter. Record its rod vectors and horizon topology. Search arXiv and INSPIRE for vacuum results on it.
- **(b) Derive and validate the system.** Derive its algebraic system from the 2020 general solution, adapting the reference script:
  - the unknowns and the asymptotic relations;
  - consistency conditions on each finite rod;
  - the balance and corner conditions on each finite axis rod;
  - the endpoint residues.

  Validate it before using it: shrinking either finite rod must recover the four-rod system, and known solutions must reappear in the appropriate limits.
- **(c) Explore numerically.** Sample the unbalanced moduli space and search for points where every balance condition vanishes and all endpoint signs hold. The discovery rule applies.
- **(d) If the evidence says no balance,** look for an analogue of ρ = 1 + r(n²/F − 1) for each balance quantity, and try a Lean proof for the smallest parameter values.

Deliverables are `notes/five-rod-*.md` and scripts, plus Lean modules if a theorem emerges. A derived and validated system with clear numerics is a good night's result even without a proof.

## Morning report

When you stop:
- Write `REPORT-2026-11-28.md`, no longer than one page. It should cover:
  - what was done, with each result and its status (Lean, exact, numerical, or "provisional: awaiting user review");
  - what failed and why;
  - tokens used per task;
  - the branch and its commits;
  - the recommended next steps.
- Update `STATE.md`, `RESULTS.md` and the day's log.
- Make sure `./check.sh` passes at the branch tip.
