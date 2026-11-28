# Five-rod vacuum boundary equations

**Status.** The formulas below specialize the general solution of Lucietti and Tomlinson to the [one-sided family](five-rod-structures.md). They give a rational system of necessary conditions for a regular spacetime. The exact regression tests work with rational numbers and an indeterminate spectral parameter. The estimates from positive-length continuation are numerical. [General solution, §§3–5](https://arxiv.org/abs/2008.12761) · [Four-rod conventions, §2](https://arxiv.org/abs/2012.00381) · [Five-rod implementation](../scripts/five_rod_system.py)

## Parameters and endpoint matching

Fix \(8M/(3\pi)=1\), and order the rods \(L,H,D,E,R\). Put \(m_D=n\), \(m_E=n-1\), \(v_A=(m_A,1)\), \(u_A=(1,0)\) for \(A=D,E\). The ten remaining parameters before imposing matrix symmetry are \(\lambda_D,\lambda_E,j_1,j_2,\omega_1,\omega_2,f_0^D,f_1^D,f_0^E,f_1^E\). The length of rod \(A\) in Weyl coordinates is \(\ell_A=\lambda_A/2\). Set \(h=\lambda_H=1-\omega_1j_1-\omega_2j_2>0\), \(d=\lambda_D>0\), \(e=\lambda_E>0\), and \((Z_1,Z_2,Z_3,Z_4)=(0,h,h+d,h+d+e)\), where \(Z_i=2z_i\). The asymptotic relations for these unit-determinant frames follow by summing the individual finite rods in the general formulas (212) and (214) of §5.2.
\[
 f^L=(\omega_2,-\omega_2j_1)-f^D-f^E,\qquad
 f^R=(-\omega_1,\omega_1j_2)+\sum_{A=D,E}m_A(f_0^A,-\lambda_A-m_Af_1^A).
\]
Use \(\chi(z_1)=0\), \(\chi(z_2)=j\); each finite axis has potential zero at its lower endpoint and \(f^A\) at its upper endpoint. At the finite ends of the exterior rods use \(f^L,f^R\) as above. Their potentials vanish at the corresponding infinities.

For \(y=2k\) and a potential column \(b=(b_0,b_1)^T\), define
\[
 X_a(b,s)=L_a\begin{pmatrix}-1&0&b_0\\0&-1&b_1\\0&0&s\end{pmatrix}L_a^{-1},\qquad s=y-Z_i.
\]
The bases are \(L_L=I\), \(L_R\) exchanging the last two coordinates, and
\[
 L_H=\begin{pmatrix}-\omega_1&-\omega_2&1\\1&0&0\\0&1&0\end{pmatrix},
 \qquad L_A=\begin{pmatrix}1&0&0\\0&1&0\\0&-m_A&1\end{pmatrix}.
\]
Write \(P_i=X_i(b_i^+,s)^{-1}X_{i+1}(b_{i+1}^-,s)\), using the neighbouring endpoints given above. With \(A=P_1\cdots P_{i-1}\), \(B=P_i\cdots P_4\), \(C_0=\operatorname{diag}(-1,1,-1)\) and empty products equal to the identity, the adapted rod matrix is
\[
 \tilde F_i=-L_i^{-1} A^{-1} C_0 B^T L_i^{-T}.
\]
This order follows the endpoint matching of the 2020 paper and the [independent four-rod calculation](../scripts/independent_reduction_check.py).

## Equations and inequalities

Put \(Q=P_1P_2P_3P_4\). Impose the full matrix condition \(C_0Q=(C_0Q)^T\) identically in \(k\). One finite system for it is to take the three antisymmetric entries of each of the four residue matrices of \(C_0Q\). The polynomial part at infinity is symmetric after the asymptotic substitutions, by the expansion for \(q_n,q_{n+1}\) following (214) in the 2020 paper. Equivalently, clear \(\prod_i(y-Z_i)\) and set every antisymmetric coefficient to zero. Equations (143)–(147) give a factorisation in which the residues require only matrix multiplication. If \(b_a\) is the upper potential of a finite rod (including \(j\) on \(H\)), define \(U_a=L_a(-b_{a0},-b_{a1},\lambda_a)^T(e_3^T L_a^{-1})\), with \(e_3=(0,0,1)^T\). Then
\[
 Q=X_L(f^L,y)^{-1}
 \left(I+\frac{U_H}{y-Z_2}\right)
 \left(I+\frac{U_D}{y-Z_3}\right)
 \left(I+\frac{U_E}{y-Z_4}\right)X_R(f^R,y-Z_4).
\]
This follows by collecting the two endpoint factors of each finite rod. Only one factor has a pole at any given endpoint. The twelve resulting scalar equations can have redundancies; the computation retains all twelve.

In the transposed convention on \(L,H,D,E\), each finite-rod potential is \(\tilde F_{a,3\mu}/\tilde F_{a,33}\), with the last slot numbered 3 here. Its lower value vanishes exactly when the two entries \(\operatorname{Res}_{z_{i-1}}\tilde F_{a,3\mu}\) vanish, provided the diagonal residue is nonzero. The upper ratio is the prescribed upper value by the endpoint form of \(X_a\). On \(R\) use the untransposed last column. At infinity the coefficients of \(1/z\) in the time Ernst potentials are \(-j_2/2\) at the left and \(-j_1/2\) at the right. Symmetry makes the alternate and original solutions equal, so the endpoint and charge relations follow from the 2020 consistency proposition and asymptotics. Numerical generation may solve the six lower gauge equations first, but every accepted sample also passes the full symmetry test. A converse based on the six gauges alone is unnecessary.

For each of the four finite endpoints take both neighbours' last adapted diagonal entries and compute \(r_a^\pm=\operatorname{Res}_{k=z_i}\tilde F_{a,33}\). This slot is the time slot on \(H\), denoted 00 by the papers. A residue in \(y\) is twice a residue in \(k\). Explicitly, set \(c_a=L_a(b_0,b_1,1)^T\), \(u_a^*=e_3^TL_a^{-1}\) on the lower-index side of a transition, and similarly \(c_b,u_b^*\) on the upper-index side, using the potentials at that corner. In the product defining \(\tilde F\), replace the unique singular factor by
\[
 \operatorname{Res}_k P_i=\tfrac12 c_a[-u_a^*+(u_a^*c_b)u_b^*].
\]
For \(P_i^{-1}\) interchange \(a,b\). Evaluate all other factors at \(k=z_i\). This product gives all eight rational residues without expansion. In increasing endpoint order \((L^+,H^-,H^+,D^-,D^+,E^-,E^+,R^-)\) the required signs are \((-,-,+,+,-,+,-,+)\). The full determinant requirement is \(\tilde F_{a,33}(z)>0\) on every open axis and \(\tilde F_{H,33}(z)<0\) on the open horizon; the determinant itself is \(-1/\tilde F_{a,33}\).

For transverse balance impose \(c_D^2=c_E^2=1\), with \(c_a^2=\lim_{\rho\to0}\rho^2e^{2\nu}/|v_a|^2\). The exterior normalization is \(c_R^2=1\). The smooth corner condition on each participating side is \(((\det h^a)')^2/h^a_{00}=-4c_a^2\). Since \(h_{00}\) has the same value on the two sides of each corner and \((\det h^a)'=-1/r_a^\pm\), joint regularity forces
\[
 B_{DE}:=-(r_D^++r_E^-)=0,\qquad B_{ER}:=-(r_E^++r_R^-)=0.
\]
The sign convention agrees with the 2021 \(C\) up to a positive normalization. These two practical balance equations are necessary. The underlying corner equations retain the common metric value; equal residues alone do not certify a spacetime. [2021 paper, (31)–(37)](https://arxiv.org/abs/2012.00381)

## Degenerations

Set the length **and both potential jumps** of the collapsing rod to zero. At its coincident endpoints the two equal \(X\)'s cancel between the neighbouring transition matrices. The asymptotic sums lose precisely this rod's contribution. For the surviving rods the adapted matrices as rational functions of \(k\), the surviving consistency equations and the asymptotic charge equations are therefore precisely their four-rod counterparts. The remaining smooth corner uses the *reduced* residues after cancellation. Individual residues at two approaching poles need not equal those of the merged pole. A zero length with a nonzero limiting jump leaves a pole in the transfer matrix; complete cancellation does not follow on such a sequence.

For collapse of \(D\) the remaining winding is \(n-1\); collapse of \(E\) leaves \(n\). At each boundary the script compares all nine entries on each of the four surviving rods with the independent implementation, identically in \(k\), at the 2021 static \(m=1,t=2\) point, the balanced \(m=0\) ring, and a rational off-shell \(m=3\) point. All six reduced residues agree with the reference formulas there. Both simultaneous collapses also give a two-spin Myers–Perry solution with \((\omega_1,\omega_2)=(1/3,-1/2)\) and \(j_i=\omega_i(1-\omega_{3-i}^2)/(1-\omega_1^2\omega_2^2)\), passing matrix symmetry and all four signs. An independent direct Laurent extraction at a rational interior point verifies all eight residue evaluations and all twelve coefficients in the symmetry test. [Exact checks](../scripts/five_rod_system.py)

Numerical continuation from positive lengths corroborates each of the four paths to the static lens and balanced ring. The disappearing length takes the five values \(10^{-2},3\times10^{-3},10^{-3},3\times10^{-4},10^{-4}\). At the last value, the maximum difference in the six velocities and finite-rod potentials from the target quadruple-rod data (with two zero jumps inserted) was \(1.66\times10^{-4}\) and \(6.22\times10^{-5}\) for the static lens when collapsing \(D,E\), respectively. For the ring the corresponding errors were \(1.00\times10^{-4}\) and \(5.00\times10^{-5}\). All eight signs held at every reported point, all twelve symmetry residuals were below \(5\times10^{-13}\), and the six lower gauge residuals were below \(10^{-7}\). This tests access from the unbalanced, positive-length data without assuming all algebraic branches have these limits. [Continuation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_limits.py)
