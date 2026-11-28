# The problem: is there a regular vacuum black lens?

This note states the problem precisely, says what is already known, and lists what is taken on trust from the literature. Equation numbers refer to the PDF of Lucietti and Tomlinson, *On the nonexistence of a vacuum black lens*, arXiv:2012.00381v2, JHEP 02 (2021) 005. The PDF and LaTeX source are in `references/lucietti-tomlinson-2021/`.

## Setting

Consider five-dimensional, asymptotically flat, stationary vacuum spacetimes with a nondegenerate horizon and two commuting axial Killing fields. Their orbit space is a half-plane whose boundary splits into intervals called rods. Each rod is either part of an axis, where a combination of the axial Killing fields vanishes, or part of the horizon. The black lens studied here has the simplest rod structure with a lens space L(n,1) horizon:

- a semi-infinite axis rod I_L with rod vector (0,1)
- the horizon rod I_H
- a finite axis rod I_D with rod vector (n,1), where n is an integer
- a semi-infinite axis rod I_R with rod vector (1,0)

For n = 0 this is the black ring, which has regular solutions. For n = ±1 the horizon is a sphere, but the rod structure differs from that of the Myers–Perry black hole.

Lucietti and Tomlinson's earlier paper (arXiv:2008.12761, in `references/lucietti-tomlinson-2020/`) gives the general solution of the Einstein equations on the axes and horizon for any rod structure. The 2021 paper specializes it to the black lens and reduces the existence question to algebra.

## Unknowns

Fix the mass M > 0. The solution is described by seven dimensionless real parameters, defined in equation (24):

| Symbol | Meaning |
| --- | --- |
| λ_D | length of the finite axis rod I_D (λ_D = 3πℓ_D/4M) |
| f^D_0, f^D_1 | Ernst potentials of the rod I_D at its upper endpoint z_3 |
| j_1, j_2 | angular momenta |
| ω_1, ω_2 | angular velocities of the horizon |

The horizon rod length is then λ_H = 1 − ω_1 j_1 − ω_2 j_2, from (25). Equation (25) also fixes the Ernst potentials f^L and f^R of the other rods.

## Equations

The angular momenta must satisfy (26):

- j_1 = ω_1 − ω_1 j_2 (ω_2 − f^D_0) + (λ_D + n f^D_1)(ω_1 − n f^D_0)
- j_2 = −f^D_0 + (1 − ω_1 j_1)(ω_2 − f^D_0) − f^D_1 (ω_1 − n f^D_0)

Write R = n + j_2 (ω_1 − n ω_2). The Ernst potentials must satisfy (27):

- f^D_0 · D = λ_D [ j_2 + n j_1 − R (ω_1 − n f^D_0) ]
- f^D_1 · D = −λ_D² R

where, from (28),

D = (1 − ω_1 j_1)(1 − j_1(ω_1 − n ω_2)) − (j_2 + n j_1) f^D_0 + (2nλ_D − ω_1 j_2 + (n² − 1) f^D_1) R.

The paper shows D ≠ 0 on the moduli space, because D = 2 λ_H λ_D r_D^−.

A **regular** black lens also has no conical singularity on the inner axis rod I_D. The paper combines this with regularity at the corner z_3 into a single condition C = 0, from (37):

C = (1 − ω_1 j_1)(1 − j_1(ω_1 − n ω_2) + 2λ_D) − (j_2 + n j_1) f^D_0 + ((n² − 2) f^D_1 − ω_1 j_2) R + (n(n² − 2) f^D_1 + n²(1 − ω_2 j_2 + λ_D) − 1) λ_D.

The paper defines C := −2 λ_D (λ_H + λ_D)(r_D^+ + r_R^−), so C = 0 is the continuity condition (36), r_D^+ + r_R^− = 0.

`scripts/lens_system.py` contains these equations, and `scripts/check_special_cases.py` checks them against the paper's solved cases and its Myers–Perry limit.

## Inequalities

- Rod lengths are positive, (30): λ_H > 0 and λ_D > 0.
- Residue sign conditions, (19) and (20). For each axis rod I_a (a = L, D, R), let r_a^− and r_a^+ be the residues of the adapted component F̃_{a,22}(k) at the lower and upper endpoints of the rod. For the horizon, r_H^∓ are the residues of F̃_{H,00}(k) at z_1 and z_2. The conditions are r_a^− > 0 and r_a^+ < 0 for a ≠ H, and r_H^− < 0 and r_H^+ > 0. They are a weak form of the requirement that the induced metric is Lorentzian on the axes and Riemannian on the horizon, (17) and (18).

**The residue conditions cannot be dropped.** In the static case C = 0 has solutions with λ_D > 0 and λ_H > 0 for |n| ≥ 3, on a branch excluded only by the residue conditions: there r_D^+ > 0 and r_R^− < 0 (footnote to (47)). The singly spinning case behaves the same way. The paper gives explicit residues only in special cases, for example r_D^+ = −(t+1)/2 in the static case. The six general formulas are derived in [the residue note](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/residues.md) from the matrices F_a(k), using endpoint matching from §3.3 of the 2020 paper. The note explains the differing transition conventions in the two papers.

## Nonexistence theorem

**Three-residue theorem.** For every integer n ≠ 0, equations (26)–(27), λ_H > 0, λ_D > 0 and the three axis signs r_L⁺ < 0, r_D⁻ > 0, r_R⁻ > 0 imply C > 0. They therefore exclude C = 0. [Proof and exact examples](statement.md#positivity-from-three-axis-residues)

The positive-balance conjecture in the paper’s Discussion follows because every point satisfying all six endpoint signs has these three axis signs.

Two discrete symmetries, g_1 and g_2 in section 4, map n to −n. Together they reduce the problem to n ≥ 1 and j_1 ≥ 0.

**Sanity check for any proof method:** at n = 0 the same system has genuine solutions, the balanced black ring (t = 2v² − 1 with 1/2 < v² < 1, just after (64)). A valid argument must use n ≠ 0, and a positivity certificate must fail at n = 0.

## What is known

| Case | Status | Where |
| --- | --- | --- |
| Static, j_1 = j_2 = 0 | Proved: C = t(1+t)(t² + n²(1+t))/(t² − n²)² > 0 on the only admissible branch, t > \|n\| | Section 3.1 |
| Singly spinning, j_2 = 0 | Proved: explicit parametrization by (t, v), and C > 0 on the admissible branch | Section 3.2 |
| Singly spinning, j_2 = −n j_1 | Proved for n = ±1 and for n² > 1, using parametrizations by (λ_D, ω_1) and (t, λ_D) | Section 3.3 |
| Large n | Heuristic only: assumes the parameters have expansions in 1/n | Section 3.4 |
| Small λ_D, the Myers–Perry limit | Heuristic only: C → (1 − ω_1²)²/(1 − ω_1²ω_2²) > 0 | End of section 3.4 |
| Doubly spinning with n = ±1 | This study proves C > λ_D(λ_H + λ_D) on the entire admissible set, with reflection preserving all six residues. | [n = 1 theorem](../lean/VacuumBlackHoles/DoublySpinningOne.lean), [reflection](../lean/VacuumBlackHoles/Reflection.lean) |
| General doubly spinning case in the paper | The unbalanced samples in Figures 2–3 use spacing 0.02 and all give C > 0. A separate search imposing C = 0 for n = 1, 2, 3, 10 and 100 uses spacing 0.015 and finds a violated inequality for every sampled solution | Section 4 |

This study subsequently obtained a [uniform sign certificate](all-rods.md) and [exact sharp constants](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/exceptions-nonzero.md) on the endpoint-admissible algebraic set.

The unbalanced moduli space, where (26), (27) and the inequalities hold and C is unrestricted, is 3-dimensional in the dimensionless variables. The paper also conjectures the bound \|j_1\| + \|j_2\| < √(1 + 1/\|n\|) on it, equation (96).

The authors write that they could not solve the system analytically, and suggest that "an alternate parameterisation of the moduli space" might work. Each solved special case relied on a clever change of variables, such as t, u and v in section 3.2.

## Taken on trust

Lean will check only the algebra. These steps come from the literature, and a fresh session should review them before the final write-up:

1. The general solution on the axes and horizon (2020 paper), and its specialization to this rod structure (section 2 of the 2021 paper).
2. That the moduli equations (26)–(27), the balance condition (37), the positive lengths (30) and the three stated axis signs from (19) are **necessary** conditions for a regular black lens. The nonexistence statement needs only necessity. The paper's conjecture in section 2.1, that (16) is equivalent to (26) and (27), concerns sufficiency and should not be needed. The implication from a regular spacetime to these conditions is detailed in `notes/statement.md`.
3. The paper works with an alternate form of the general solution, with F_a replaced by its transpose for a ≠ R (just before (24)). The matrices F_a are symmetric on geometric solutions by Proposition 1 in the general-solution paper. The adapted diagonal entries used for the residues also agree under transposition.

## Context

- Regular black lenses do exist when a Maxwell field is present: the supersymmetric L(2,1) lens of Kunduri and Lucietti (2014). The physical interpretation is that magnetic flux can support the nontrivial topology but rotation alone cannot. The black ring would then be the only exception.
- Earlier constructions of vacuum black lenses all had singularities: Evslin (2008), Chen and Teo (2008), Tomizawa (2019).
- A literature search on November 27, 2026 found no later work settling the doubly spinning case. It reported related papers by Sakamoto and Tomizawa (arXiv:2510.02093, singly spinning only), Suzuki and Tomizawa (2024), and Khuri and Rainone (2022), with matter fields. The subsequent [focused review](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/literature-four-rods.md) screened the 12 INSPIRE citing records and checked the closest sources on arXiv.
