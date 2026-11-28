# Brief: close the split ring, at every count

**Mode: autonomous.** The user will not answer questions. Never wait for input. This brief overrides `AGENTS.md` where they conflict. There are no user approval gates, and the stop conditions below replace "stop at the end of each step and report". Everything else in `AGENTS.md` still applies: exact arithmetic for claims, a written argument and a fresh skeptic review before Lean, the paper's notation, the n = 0 test, and no audit theater.

**This is a fresh session on a new account.** It continues the paused run on `rings-2026-11-28`. Read `STATE.md` (paused at `b7010bc`), `REPORT-2026-11-28-rings.md`, `RESULTS.md`, and the notes they link, especially the **Handoff** section of `STATE.md`. Use `scripts/token_usage.py` only to report usage, never to decide when to stop.

## Where things stand

The classification is: every regular single-horizon black hole in the class of the published geometric inputs is Myers–Perry or the Pomeransky–Sen'kov ring. It is proved except in one case.

- **In Lean, and build-verified by Claude:**
  - no lenses;
  - spheres have no extra axes, hence Myers–Perry;
  - if either spin vanishes, every placement is classified;
  - a one-sided ring has exactly one finite axis, for both spins and at every count.

  All of these need the admissible lattice: primitive integer generators and unimodular ordinary corners. The bare signed system has a nonprimitive counterexample.
- **In Lean:** on a balanced split ring, |J| < min(|j₁|, |j₂|) with J = v_H·j, and h < 1/50.
- **Reviewed hand proofs, not yet Lean:**
  - every five- and six-rod ring with extra axes is excluded;
  - a smaller-pivot side with exactly two axes is excluded against any opposite list (`192b044`);
  - all seven-rod rings at J = 0 are excluded.

**The open case.** Split primitive diagrams with both spins nonzero, **at least three finite axes on the smaller-pivot side**, at least one on the other, and 0 < h < 1/50. Orient the smaller side to the left. Then its doubled outer pivot exceeds two, and its first jump satisfies 1/2 < |z| < |τ| < 1. At seven rods only L, R, (1,1), (2,1), H, (2,1), R remains, up to reflection and signs, with J = 2j₁ + j₂ ≠ 0.

**Why the doubleton proof stops** (from the `STATE.md` handoff):
- In `192b044` the second smaller-side axis is the horizon neighbor. The error in the first-axis spin is therefore charged entirely to the horizon atom.
- On a longer list, the intervening ordinary time masses must share that cost, and their signed angular and time residues enter the diagonal identity.
- The two-sided cost estimate in `b0f7239` controls their sum and excludes the large-time regime.
- **What is missing is a replacement bound in the small-jump regime.**

## The single target

> **Theorem S.** No fully balanced admissible split ring has a smaller-pivot side of any length k ≥ 3, facing any opposite list, for both spins and every positive horizon length.

Theorem S, together with the one-sided theorem and `192b044`, completes the classification.

**Do not enumerate rod counts.** Rod counts and windings are both unbounded, so exhausting seven rods, then eight, then nine cannot finish. Every success in this study came from a mechanism in which extra axes only add terms of known sign:
- **one-sided rings:** the last ordinary corner, with every earlier axis entering as a nonnegative weight;
- **the doubleton:** an arbitrary opposite list.

A fixed-count result is useful only as a test of a statement made at every count, or as the source of a mechanism you then state at every count. The single remaining seven-rod turn is the natural test case. Closing it is worthwhile only if the argument reveals the general mechanism.

## Ground rules

1. **Git.**
   - Check that `HEAD` is `b7010bc`, then create branch `split-rings-2026-11-28` from it. First commit this brief, then commit after every verified result.
   - Never push, never merge, and never touch any other branch. Never contact anyone or post anything.
2. **Lean files.** Do not edit any existing file in `lean/BlackLens/`. Add new modules and import them in `lean/BlackLens.lean`.
3. **The manuscript is frozen.** Do not edit `black-lens-summary.tex` or `black-lens-summary.pdf`.
4. **Workspace.** Stay inside `~/Desktop/black-lens`. If reading or writing under `~/Desktop` fails with "Operation not permitted", run `tccutil reset SystemPolicyDesktopFolder com.mitchellh.ghostty` (the user has authorized this), then retry.
5. **Statements and labels.**
   - Each new result needs four things: a note, a Lean witness showing the hypotheses can hold, a control where the conclusion must fail, and a fresh skeptic review.
   - Every argument must leave both balanced four-rod rings standing: the singly spinning point (3/7, 9/7, 8/7, 0, 1/2, 0) and the two-spin Pomeransky–Sen'kov control. It must also fail on the 22/91 nonprimitive witness, so it must use integrality.
   - Label every claim as Lean, exact computation, numerical or hand proof. Mark new Lean results "provisional: awaiting user review".
6. **Time and stopping.** Run until the stop time in the launch prompt, or 8 hours after starting if none is given. Record the UTC start time in `log/`. Stop early only in these cases:
   - an environment failure blocks all work and rule 4 doesn't fix it;
   - a usage limit outside your control ends the session;
   - Theorem S is proved, formalized and the final classification assembled (queue item D).

   A finished or stalled task is never a reason to stop.
7. **Stall rule.** After about ninety minutes on an approach to Theorem S with no new verified result, write down the exact obstruction and switch to the next approach in item A. Return to it later with a fresh idea.
8. **Discovery rule.** A candidate is a signed point that meets all of these conditions:
   - positive lengths;
   - all endpoint signs;
   - matrix symmetry within 1e-8;
   - every relative corner gap below 1e-8.

   What to do with a candidate depends on where it lies:
   - **At the extremal edge** (h and every finite length tending to zero together), a candidate is expected. Certify the raw gaps, and count it as a discovery only if every raw gap is certified to be zero.
   - **Anywhere else**, stop all other work. Certify it with rational interval arithmetic, including the full signature conditions (17)–(18) on every open rod, both semi-infinite rods included. Report it first.
9. **Report as you go.** Keep `REPORT-2026-11-28-split.md` current after each task, so a crash still leaves a usable report.
10. **Independent checks.** Keep `./check.sh`, `scripts/independent_reduction_check.py` and `scripts/independent_five_rod_check.py` passing.

## Queue

Run at most three specialists at a time. Start A, B and C in parallel.

### A. Theorem S (main proof track)

Try these approaches in order, switching under the stall rule:

1. **Replacement bound in the small-jump regime.** In the regime 1/2 < |z| < |τ| < 1, find an inequality that charges the first-axis spin error across all intervening ordinary time masses, with each contributing a term of known sign. Combine it with the `b0f7239` cost estimate, which already covers the large-time regime.
2. **Run the one-sided terminal argument on the smaller side.** Keep its last-pole square, and work out how the split horizon and the opposite poles change the shifted norm. The doubleton proof's treatment of the opposite list is the model.
3. **Induction along the smaller side.** Find a quantity carried from axis to axis whose sign or bound survives each added ordinary corner, as the time jumps did in the one-spin proof.

Test every candidate inequality first on exact or interval data from the seven-rod turn and from signed eight-rod split controls.

### B. Lean for what Theorem S will use

Formalize the reviewed hand proofs that the final theorem will rely on: the doubleton exclusion (`192b044`), the six-rod split, the five-rod rings in all placements (if not already complete), and seven-rod J = 0. Then finish the three drafts in `drafts/`, in the order the handoff gives.

### C. Reviews and search

1. **Pending reviews.** Have fresh skeptics review the two pending items: the proposed gap |J|/√T > j₁²/1024 on the seven-rod turn, and the two three-corner interval enclosures.
2. **Counterexample search.** Search the seven-rod turn and eight-rod splits with at least three axes on the smaller side, monitoring raw and relative gaps. Record the smallest worst-corner relative gap at each rod count. **If it trends toward zero as the count grows, say so prominently in the report.** That would point toward a counterexample at large count, not a proof.

### D. Assemble the classification (once S is proved)

Combine the published inputs, the index bound, the sphere theorem, the one-spin and one-sided theorems, the doubleton exclusion and Theorem S into one Lean theorem. Every fully balanced admissible diagram is the three-rod diagram or the four-rod ring diagram. Then derive its geometric corollary in the style of `PublishedExteriorUniqueness`.

### E. Backlog

1. **Fresh attempt.** Return to the most promising failed approach in A with a fresh skeptic.
2. **Obstruction note.** If Theorem S resists every approach, write a clear note on the obstruction. A precise statement of what is missing is a useful result.

## Report

Before stopping, finish `REPORT-2026-11-28-split.md`, keeping it to one page. It must cover:

- each result with its status;
- the state of Theorem S;
- the gap trend by rod count;
- what failed and why;
- tokens per task from `scripts/token_usage.py`, and wall-clock time;
- the branch and its commits;
- recommended next steps.

Update `STATE.md`, `RESULTS.md` and the day's log. Make sure `./check.sh` and both independent scripts pass at the branch tip.
