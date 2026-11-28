# Brief: the full single-horizon classification

**Mode: autonomous.** The user will not answer questions. Never wait for input. This brief overrides `AGENTS.md` where they conflict. There are no user approval gates, and the stop conditions below replace "stop at the end of each step and report". Everything else in `AGENTS.md` still applies: exact arithmetic for claims, a written argument and a fresh skeptic review before Lean, the paper's notation, the n = 0 test, and no audit theater.

**There is no token budget.** Work until the stop time. Use `scripts/token_usage.py` only to report usage, never to decide when to stop.

## Goal

Classify the regular single-horizon black holes in the class of the published geometric inputs: show that every one is Myers–Perry or the Pomeransky–Sen'kov black ring. Everything reduces to one statement about the signed rod system.

> **Target R.** In the signed single-horizon system of `GeneralSingleHorizon.lean` (`Data`, `Signed`, `Balanced`), a fully balanced diagram of index zero has exactly one finite axis.

Why R suffices:

- **Index at least two** is excluded at full balance (`balanced_horizon_index`).
- **Index one with a finite axis** is excluded (`balanced_horizon_index_strict`, `published_spherical_section_no_finite_axes`). The three-rod diagram is Myers–Perry (`SphereClassification.lean`).
- **Index zero** needs a finite axis. With exactly one, admissibility forces (0,1) | H | (0,1) | (1,0) or its reflection (0,1) | (1,0) | H | (1,0). Lucietti–Tomlinson 2020 §5.6 shows that Pomeransky–Sen'kov is the most general regular solution with that rod structure: eqs. (270)–(276) for two spins, and the singly spinning case before it. Their map is stated for ω₁, ω₂ > 0, so check how the other sign cases are covered before citing it.

The opposite outcome would be just as important. A regular vacuum black ring with an extra bubble would be a new black hole. Treat the counterexample track as a real goal, not a formality.

## Where things stand

Read `STATE.md`, `REPORT-2026-11-28-bubbles.md` and the notes they link before starting.

- **In Lean and checked independently by Claude:**
  - the general index bound p² ≤ ρ_R/ρ_L;
  - its strict form when any finite axis is present;
  - the sphere corollaries.

  The pinned build of `10544b0` passed (3,627 jobs, standard axioms only).
- **Ring results, as hand proofs with exact checks.** These are not yet in Lean and not yet independently checked.
  - No five-rod ring balances fully (`notes/split-ring-closure.md`, `notes/axis-corner-unimodular.md`).
  - Two or more finite axes force h < 1 − √3/2 (`notes/ring-horizon-residues.md`).
  - Split chains have |P − Q| > 1. The side with the smaller exterior residue has zero outer slope, and its total finite length exceeds the other side's by more than h (`notes/split-ring-outer-corners.md`).
  - One-sided chains need terminal axis (0,1) and at least three finite axes, and satisfy h < 1/16 and |j₂| < 1/4.
- **The gap is three or more finite axes at small h.** The exterior-corner inequalities alone admit the rational point in `notes/split-ring-outer-corners.md`, so a proof must also use the interior corners and the transported residues.
- **Literature.** A check on 28 November found no prior proof of R, of the sphere result or of the lens bound. Re-check INSPIRE records citing arXiv:2012.00381 and arXiv:2008.12761 before claiming novelty.

**Lessons that still apply:**

1. **Each corner can balance on its own.** An argument must couple corners.
2. **Near-misses happen only at the extremal edge.** At five rods, h, d, e and |j₂| are O(b²) as the outer mismatch b goes to zero, and the data tend to extremal singly spinning Myers–Perry. There is no uniform gap there. Describe nearness to balance with relative gaps, and exclude exact balance with raw gaps.
3. **How the sphere case closed.** Myers–Perry saturates T_L = T_R = 1. Any finite axis adds a strictly positive omitted square to the exterior Gram matrix, so T < 1. Look for the ring analogue: a quantity that the balanced four-rod ring saturates and that any further axis pushes strictly past.
4. **Vacuum must matter.** In minimal supergravity, regular black holes with bubbles exist (arXiv:2311.11653, 2403.17796, 2411.19082). Distrust an argument that never uses a feature specific to the vacuum spectral system.
5. **The number of finite axes is unbounded.** Results for one diagram are partial results. R must hold uniformly in the number of axes.

## Ground rules

1. **Git.**
   - Check that `HEAD` contains `10544b0`, then create branch `rings-2026-11-28` from it. First commit this brief, then commit after every verified result.
   - Never push, never merge, and never touch any other branch. Never contact anyone or post anything.
2. **Lean files.** Do not edit any existing file in `lean/BlackLens/`. Add new modules and import them in `lean/BlackLens.lean`.
3. **The manuscript is frozen** while the user reads it. Do not edit `black-lens-summary.tex` or `black-lens-summary.pdf`.
4. **Workspace.** Stay inside `~/Desktop/black-lens`. If reading or writing under `~/Desktop` fails with "Operation not permitted", run `tccutil reset SystemPolicyDesktopFolder com.mitchellh.ghostty` (the user has authorized this), then retry.
5. **Statements and labels.**
   - Each new result needs four things: a note, a Lean witness showing the hypotheses can hold, a control case where the conclusion must fail, and a fresh skeptic review.
   - Every ring argument must leave the balanced four-rod ring standing. Test it at the point (λ_H, λ_D, j₁, j₂, ω₁, ω₂) = (3/7, 9/7, 8/7, 0, 1/2, 0), at a two-spin point of the Pomeransky–Sen'kov family, and on signed, unbalanced multi-axis controls.
   - Before a new argument relies on one of the hand proofs above, either formalize that proof or have a fresh skeptic rederive it from the note alone.
   - Label every claim as Lean, exact computation, numerical or hand proof. Mark new Lean results "provisional: awaiting user review".
6. **Time and stopping.** Run until the stop time in the launch prompt, or 10 hours after starting if none is given. Record the UTC start time in `log/`. Stop early only in these cases:
   - an environment failure blocks all work and rule 4 doesn't fix it;
   - a usage limit outside your control ends the session;
   - the whole queue is exhausted, which should not happen, since the last item is open-ended.

   A finished or stalled task is never a reason to stop.
7. **Stall rule.** After about two hours on a task with no new verified result, write down exactly where it is stuck and move to the next item. Return to it later with a fresh approach.
8. **Discovery rule.** A candidate is a signed point that meets all of these conditions:
   - positive lengths;
   - all endpoint signs;
   - matrix symmetry within 1e-8;
   - every relative corner gap below 1e-8.

   What to do with a candidate depends on where it lies:
   - **At the extremal edge** (h and every finite length tending to zero together), a candidate is expected. Certify the raw gaps, and count it as a discovery only if every raw gap is certified to be zero.
   - **Anywhere else**, stop all other work. Certify the point with rational interval arithmetic, including the full signature conditions (17)–(18). The axis determinant must be negative throughout every open axis rod, including both semi-infinite rods, and the horizon determinant positive throughout the open horizon rod. Report it first.
9. **Report as you go.** Keep `REPORT-2026-11-28-rings.md` current after each task, so a crash still leaves a usable report.
10. **Independent checks.** Keep `scripts/independent_reduction_check.py` and `scripts/independent_five_rod_check.py` passing.

## Queue

Run at most three specialists at a time. Start A, B and C in parallel. Share data through files, not messages.

### A. Find what the balanced ring saturates (main proof track)

1. **Parametrize.** Write the balanced four-rod ring family exactly, with both spins, from the study's four-rod system or from LT 2020 (270)–(276).
2. **Look for saturation.** Evaluate candidate quantities exactly on that family, and find the ones that are constant or that saturate an inequality identically. Candidates:
   - T_L = T_R, which is 1/4 at the h = 3/7 point (is it constant?);
   - the horizon angular bound c·vᵀKv + t(1 − t)·det K ≤ 1 of `notes/ring-horizon-residues.md`, in which det K = 0 for the ring;
   - estimates (1)–(3) of `notes/split-ring-outer-corners.md`;
   - the corner pressures.
3. **Test, then prove.** For each saturated quantity, check on signed index-zero data with six and seven rods whether every extra axis moves it strictly the wrong way. Then try to prove that for arbitrary rod lists, as the omitted-column argument did for spheres.
4. **Lean.** Formalize any argument that survives review, starting from the same raw system as `GeneralSingleHorizon.lean`.

### B. The small-h regime (second proof track)

The current ring obstructions exclude ranges of h, so what remains is small h.

1. **Limits.** Fix a diagram and take balanced or nearly balanced index-zero sequences with h → 0. Determine the possible limits. Prove that the finite lengths and potential jumps tend to zero, as they do at five rods, or find the limits where they don't.
2. **Leading order.** Expand the balance equations around each limit; at five rods the limit is extremal singly spinning Myers–Perry. Show that the leading-order equations are inconsistent for two or more finite axes, with an estimate for the remainder.
3. **Uniformity.** Aim for bounds that hold uniformly in the number of axes. A clean result for all six-rod diagrams is a good partial result.

### C. Counterexample search on six and seven rods

1. **Enumerate** the admissible index-zero diagrams with three and four finite axes, up to reflection and the signs of rod vectors. Prune them with the necessary conditions above, and record which condition removed each diagram.
2. **Search** with two spins inside the allowed region, concentrating on small h and the extremal edge. Monitor raw and relative gaps at every corner. In particular, try to realize scalar data near the rational point of `notes/split-ring-outer-corners.md` on a split six-rod diagram.
3. **Record coverage honestly:** seeds, ranges, iteration caps, and how many fits failed to converge.

### D. Lean for the ring results (start whenever a slot frees)

1. **Formalize existing exclusions.** Put the five-rod ring exclusion (both placements) and the horizon-length bound for two or more axes in Lean, starting from the raw system.
2. **Combinatorics.** Prove that an admissible index-zero diagram with exactly one finite axis is the four-rod ring diagram or its reflection.
3. **Prepare the corollary.** Once R is proved, state the classification at the level of the rod system: every fully balanced diagram is the three-rod diagram or the four-rod ring diagram. Then state its geometric corollary, citing LT 2020 §5.6 as a published input in the style of `PublishedExteriorUniqueness`. Do not add R itself as a hypothesis.

### E. Backlog (open-ended; work here whenever A–D are finished or stalled)

1. **Fresh attempt.** Return to the best open lead among A–C with a fresh approach and a fresh skeptic.
2. **Complete partial classifications**, each a result in its own right:
   - all six-rod rings;
   - all one-sided chains of any length;
   - all split chains with exactly one finite axis on one side.
3. **Sphere section.** In `notes/`, not in the manuscript, draft a manuscript-ready section on the sphere theorem and its corollary. Credit Lucietti–Tomlinson 2020 §2.1 with the zero-angular-momentum case and with the Myers–Perry step, together with Hollands–Yazadjiev arXiv:0812.3036 Theorem 5 and Morisawa–Ida. List analyticity among the hypotheses.

## Report

Before stopping, finish `REPORT-2026-11-28-rings.md`, keeping it to one page. It must cover:

- each result with its status (Lean, exact, numerical, hand proof, or "provisional: awaiting user review");
- the state of Target R: which diagrams and regimes are closed and which remain open;
- what failed and why;
- tokens per task from `scripts/token_usage.py` (uncached input and output as well as the total), and wall-clock time per task;
- the branch and its commits;
- recommended next steps.

Update `STATE.md`, `RESULTS.md` and the day's log. Make sure `./check.sh` and both independent scripts pass at the branch tip.
