# Four rods from the 2020 transfer matrices

Use the mass unit \(8M/(3\pi)=1\), translate \(z_1=0\), and write \(x=2k\), \(h=\lambda_H\), \(d=\lambda_D\). The three junctions in \(x\) are \(e=(0,h,h+d)\). The values of the endpoint potentials are those in (25) and the gauge convention before (9), as tabulated in [the residue derivation](residues.md). The construction takes (25), the physical mass normalization, and the rod vectors as input.

## Matrices and coefficients

Use the four actual change-of-basis matrices \(L_a\) in 2021 (4). For the two potentials \(b=(b_0,b_1)\) and \(y=2(k-z)\) write \(X_a=L_a B L_a^{-1}\), where the first two columns of \(B\) are \(-e_0,-e_1\) and its last column is \((b_0,b_1,y)^T\). Replacing its first two columns by \(-y e_0,-y e_1\) and its last by \((b_0,b_1,1)^T\) gives a matrix \(A_a\) after the same conjugation. Then \(A_a X_a=X_a A_a=yI\). At junction \(i\) set \(T_i=A_a X_{a+1}\) and \(U_i=A_{a+1}X_a\), at the same \(y_i=x-e_i\). Consequently \(P_i=T_i/y_i=X_a^{-1}X_{a+1}\), with inverse \(U_i/y_i\), away from the junction. This is the order in 2020 (106).

Put \(J=\operatorname{diag}(-1,1,-1)\), and index the rods by \(m=0,1,2,3\). The adapted numerator matrix is
\[
 N_m(x)=-L_m^{-1}(U_m\cdots U_1)J(T_{m+1}\cdots T_3)^T(L_m^{-1})^T .
\]
On the complement of the three junctions its division by \(Q(x)=x(x-h)(x-h-d)\) gives exactly the adapted matrix in 2020 (119), or 2021 (10)–(11). Empty products are identities. The residue of any entry at \(z_i=e_i/2\) is the evaluation of \(N_{m,ij}(e_i)/(2\prod_{s\ne i}(e_i-e_s))\): cancelling the factor \((k-z_i)=(x-e_i)/2\) gives this representative even if the apparent pole is removable. The polynomial matrix multiplication for the six diagonal entries gives the six functions in Residues.lean, with the horizon generator last in its adapted basis. The formulas for the scalar contractions are given in [the residue derivation](residues.md).

## Gauge and asymptotic equations

Let \(R_0=f_0^D D-d[j_2+n j_1-(n+j_2(\omega_1-n\omega_2))(\omega_1-n f_0^D)]\) and \(R_1=f_1^D D+d^2(n+j_2(\omega_1-n\omega_2))\), using (27)–(28). Direct expansion gives \((N_{D,20},N_{D,21},N_{D,22})(h)=(-R_0,-R_1,-D)\). On the domain \(D\ne0\) the endpoint value of each transposed-potential quotient is well defined, and its vanishing is equivalent to the corresponding equation in (27). On the intended domain \(r_D^->0\) and the positive lengths imply \(D>0\). The zero input in the *lower* D spectral block fixes its gauge; zero of the independently reconstructed limiting quotient checks its consistency.

For \(a=L,R\), take \(A_L=N_{L,20}\), \(A_R=N_{R,02}\) and \(B_a=N_{a,22}\). Thus the left potential uses the alternate solution immediately before (23), while the right uses the ordinary one. With (25), multiplication gives \(A_a(x)=A_a(0)+s_a t_a x\), \(B_a(x)=B_a(0)+b_a x+s_a x^2\), where \(s_L=-1,s_R=1\), \(b_a=B_a(1)-B_a(0)-s_a\). Here \(t_L,t_R\) are minus the respective right hand sides for \(j_2,j_1\) in (26). Substituting \(x=2z\) gives \(b_0^a(z)=t_a/(2z)+O(z^{-2})\). The two coefficients required by (21)–(22) are \(-j_2/2,-j_1/2\), giving precisely (26). This argument also proves that the leading denominators never vanish.

## Scope and controls

The Lean structure `RodData` records necessary rod data from 2020 Theorem 4. On each open rod it requires a symmetric two-dimensional Gram matrix and embeds it with a zero last row and column in the adapted basis. Conjugating this by \(L_a\) gives exactly \(X_a(z,z)F_a(z)\). The \(X_a\) in this equality uses the same reconstructed Ernst or twist potential as the endpoint and charge conditions. The structure requires symmetry on each open rod, so the alternate potential quotients and the ordinary ones agree there. It checks the potential pair on both sides of all three junctions against their prescribed transfer inputs. The two charge conditions are ordinary limits of \(z b_0^a(z)\) as \(z\) tends to the corresponding infinity. [Matrices](../lean/VacuumBlackHoles/RodMatrices.lean), [endpoint and asymptotic proofs](../lean/VacuumBlackHoles/RodReduction.lean), [rod structure and controls](../lean/VacuumBlackHoles/RodData.lean)

`RodData` includes both the four open-rod diagonal sign conditions (17)–(18) and the six endpoint conditions (19)–(20). The proof of `RodData.admissible` uses the endpoint conditions directly. In particular it obtains \(D>0\) from \(r_D^->0\) and the positive lengths before invoking the gauge equivalence. To infer strict endpoint signs geometrically one also uses endpoint degeneration and nonremovability, as in footnote 3 of the 2021 paper and remark 5 after 2020 Theorem 4. Simplicity of the common denominator alone allows a removable pole.

`RodData.balance_pos` applies the existing three-residue theorem for any nonzero integer \(n\). The identification of smooth corner and axis geometry with vanishing of the upper finite and lower right residue sum uses 2020 Appendix B.1 (287) or 2021 (31)–(36). The matrix sum itself equals \(-C/[2d(h+d)]\) by `balance_from_matrices`. The mass and endpoint identities (25) are built into the transfers; their earlier-paper specialization is detailed in the [asymptotics note](four-rod-asymptotics.md). The construction supplies a necessary test for vacuum solutions, and does not reconstruct a spacetime from these data.

At the static \(n=1,t=2\) point, \(D=3\), both finite gauge ratios and both infinity coefficients vanish, and \(C=14/3\). At the balanced ring \(n=0\), \(D=9/49\), the finite ratios are zero, the left/right coefficients are \(0,-4/7\), the three retained residues are \(-1/8,1/6,2/3\), and \(C=0\). These points respectively witness the input and the necessity of \(n\ne0\) in the positivity conclusion. The scalar identities themselves must hold at both points. A non-solution control takes \(n=1,d=1\), all other parameters zero. Its finite second potential quotient is nonzero. Taking \(n=0,d=1,j_1=1\) with all remaining parameters zero violates the right infinity coefficient.

## Witnesses on the entire open rods

For each witness the four matrices \(N_a\) are symmetric for all real \(x\). The following are their last diagonal entries, in the order \(L,H,D,R\), before division by the common cubic \(Q(x)\).

| Data | \(N_{L,22}\) | \(N_{H,22}\) | \(N_{D,22}\) | \(N_{R,22}\) |
| --- | --- | --- | --- | --- |
| Static \(n=1,t=2\) | \(-(x-1)(3x-4)/3\) | \(x-2\) | \(-3x\) | \(x(3x-4)/3\) |
| Balanced ring | \(-(7x-3)^2/49\) | \((7x-12)(7x+9)/196\) | \(-x^2\) | \((7x-3)(7x+4)/49\) |

On the static rods the endpoints in \(x\) are \(0,1,2\); on the ring rods they are \(0,3/7,12/7\). Division by \(Q\) gives signs \((+,-,+,+)\) on the respective open rods, including both unbounded intervals. Since the denominator entry of the adapted matrix is nonzero there, 2020 Theorem 4 gives the Gram block explicitly as \(-\tilde F_{ij}+(\tilde F_{i2}/\tilde F_{22})\tilde F_{2j}\). The Lean witnesses use this block and verify the metric equation, the endpoint pairs, the two asymptotic charges, and the residue signs.
