# A single horizon in an arbitrary admissible rod structure

**Conjecture.** Fix a positive mass and a five-dimensional, asymptotically flat, stationary, biaxisymmetric vacuum rod system with one nondegenerate horizon. For any finite number of axis rods, if the normalized data are spectrally symmetric, have the signed endpoint residues below, and satisfy balance at every axis–axis junction, then
\[
                  |\det(v_H^-,v_H^+)|\le 1 .
\]
Here \(v_H^-\) and \(v_H^+\) are the primitive axial generators on the rods immediately to the left and right of the horizon. For the geometric interpretation, index zero gives \(S^1\times S^2\), index one gives \(S^3\), and index greater than one gives a lens space \(L(p,q)\) with \(p=|\det(v_H^-,v_H^+)|\). The index is unchanged by reorienting a rod or changing the integral axial basis. [Rod structure and topology, §2](https://arxiv.org/abs/2008.12761)

**Status.** An exact argument from the original matrices proves this statement for arbitrary rod lists with both spins. It gives the stronger inequality \(p^2\le\rho_R/\rho_L\) before balance. The full argument and both principal estimates passed independent mathematical review. Lean proves the estimate, the balanced integral index theorem and the common-form bound from the arbitrary-list signed spectral system. These Lean results are provisional: awaiting user review. [Original-matrix theorem](../lean/BlackLens/GeneralSingleHorizon.lean) · [Proof](general-index-theorem.md)

## Rods and data

Write the ordered list as
\[
 L,A_1,\ldots,A_a,H,B_1,\ldots,B_b,R,\qquad a,b\ge0 .
\]
Empty lists are allowed on either side. The semi-infinite axes are \(v_L=(0,1),v_R=(1,0)\) in the normalized basis of \(2\pi\)-periodic angular generators. Every axis vector belongs to \(\mathbb Z^2\) and is primitive. Admissibility means \(|\det(v_i,v_{i+1})|=1\) for every pair of adjacent axes, as in (9) of the 2020 paper. Equation (19) chooses the unimodular complement for a single rod. There is no unimodularity requirement across \(H\). The separate compatibility condition for one existence theorem for singular harmonic maps is not an assumption here. Each finite axis has strictly positive dimensionless length \(\lambda_i\), and the strictly positive horizon length satisfies \(\lambda_H=1-\omega_1j_1-\omega_2j_2\). We use \(8M/(3\pi)=1\) and \(y=2k\). Both signs of either angular momentum are allowed. [General moduli system, §§2–3 and 5](https://arxiv.org/abs/2008.12761)

Choose a unimodular axial frame on each finite axis, with the primitive generator as its last row in the inverse frame. The continuous moduli include both horizon angular velocities and momenta and the two upper endpoint potentials \(f^i_\mu\) on each finite axis. Finite lower potentials vanish in the chosen gauges. The horizon twist jump is \((j_1,j_2)\) in this normalization. Exterior potentials obey asymptotic flatness and the charge and mass normalizations. Construct the original transfer matrices and the adapted \(\widetilde F_i(k)\) by (93), (106), (119), (143)–(147). Require full spectral symmetry at every regular parameter and consistency of both endpoint readings with the chosen jumps. These are statements on the algebraic moduli, before making any inference about reconstruction in the bulk. [Original matrix conventions](five-rod-system.md) · [General solution](https://arxiv.org/abs/2008.12761)

At a finite endpoint let \(r_i^\pm\) be the \(k\)-residue of the last adapted diagonal, with − denoting the lower endpoint and + the upper. At every axis upper endpoint require \(r_i^+<0\); at every axis lower endpoint require \(r_i^->0\). At the horizon require \(r_H^-<0<r_H^+\). At an axis–axis junction require \(r_i^++r_{i+1}^-=0\). Equivalently the normalized residue mismatch
\[
 b_{i,i+1}=\frac{|r_i^+|-|r_{i+1}^-|}{|r_i^+|+|r_{i+1}^-|}
\]
vanishes. There are exactly \(a+b\) such equalities, including those incident to an exterior axis. Neither horizon endpoint contributes an axis balance equality. On a regular geometry the determinant of the induced axis metric is negative on each open axis, and the determinant of the axial metric is positive on the open horizon. The endpoint-signed conjecture is stronger than the version which also assumes these open-rod conditions. For a regular metric, (28) gives unit conical parameters, (287) gives the equality of opposite endpoint derivatives, and (126) gives the derivative in terms of its signed residue. These three relations yield the stated balance equation. A numerical lens candidate triggers rational interval checks of every open rod, including both half-lines. [Cones and endpoint conditions](https://arxiv.org/abs/2012.00381) · [Regularity identities](https://arxiv.org/abs/2008.12761)

## Established cases and controls

* With no finite axis, the two exterior basis vectors meet the horizon, so its index is one. Nonextreme Myers–Perry provides signed regular examples.
* With one finite axis, reversal puts its vector next to \(R\). Admissibility then orients it as \((n,1)\), and the horizon index is \(|n|\). This study’s four-rod theorem gives \(C>0\) for every \(n\ne0\); the coefficient \(n^2\) is the square of the horizon index. The normalized singly spinning black ring with \(n=0,\lambda_H=3/7,\lambda_D=9/7,j_1=8/7,\omega_1=1/2\) satisfies balance. [Four-rod identity and Lean theorem](statement.md)
* With two finite axes on the same side, the terminal balance forces the last rod parallel to the opposite exterior axis. Its unimodular neighbor is incident to the horizon, hence the index is one. With one finite axis on each side the vectors are \((1,a),(b,1)\); two time evaluations and a common spatial quadratic form force \(|1-ab|\le1\). All three horizon positions are covered with unrestricted spins. [Five-rod classification and original Lean theorems](five-rod-split-lens.md)
* With arbitrarily many same-side axes, the corner products and a terminal slope obstruction are known. For three or more finite axes a terminal vector need not be a neighbor of the horizon-adjacent one. The exterior principal-minor argument and horizon interpolation now propagate the bound from both ends. [Same-side corner products](axis-corner-unimodular.md)

The geometric corollary uses the necessity of the rod equations, signs and cone matching for a regular solution in the 2020 framework, including its global hypotheses on the domain of outer communication. The algebraic conjecture by itself makes no assertion about reconstructing a smooth spacetime from candidate moduli. A degenerate horizon, disconnected horizons, matter fields, and alternative asymptotic ends lie outside this statement. [Geometric scope](statement.md) · [Existence theory with possible conical singularities](https://arxiv.org/abs/1711.05229)


A 28 November 2026 search of arXiv and the 12 citing records returned by INSPIRE for the 2021 paper found the reconstruction of three known singly rotating examples using a monodromy matrix, a static lens inside a bubble, and regular lens horizons supported by Kaluza–Klein matter. Each has different hypotheses or a more restricted rod family than the statement above. [INSPIRE citation record](https://inspirehep.net/literature/1834268) · [Sakamoto and Tomizawa](https://arxiv.org/abs/2510.02093) · [Tomizawa and Suzuki](https://arxiv.org/abs/2209.11640) · [Khuri and Rainone](https://arxiv.org/abs/2212.06762)

The original arbitrary-list Lean definitions now include signed data, physical corner balance and the determinant in the exterior integral basis. The balanced ring realizes them with index zero and nonrotating Myers–Perry with index one. [Definitions](../lean/BlackLens/GeneralRodStatement.lean) · [Original-matrix witnesses](../lean/BlackLens/GeneralRodWitness.lean)
