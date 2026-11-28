# The four-rod equations in an arbitrary finite-axis frame

Take a signed, balanced datum in the order \(L,H,D,R\). The native finite-axis generator is \((0,\sigma)\) with \(\sigma^2=1\). Write \(u=\omega_1\), \(v=\omega_2\), \(p=j_1\), \(q=j_2\), \(a=\lambda_D\), \(h=\lambda_H=1-up-vq\) and \(Z=h+a\). The pole coordinate is doubled, with endpoints \(0,h,Z\). All denominators in the three residue readings below are nonzero because the signed datum has \(h,a>0\).

The physical forward jump of the finite axis is \(J_D=-B\operatorname{jumpCore}(b,a)B^{-1}\), where \(B\) is its native frame and \(b\) its upper potential pair. Define the effective upper potentials by \(F=f_0^D=-(J_D)_{02}\) and \(G=f_1^D=-(J_D)_{12}\). Each row of \(J_D\) is a multiple of the last row \((0,0,\sigma)\) of \(B^{-1}\). Cyclicity of the trace gives \(\mathrm{tr}(J_D)=a\), so its last column is \((-F,-G,a)^T\) and its other columns vanish. The identity frame with upper pair \((F,G)\) therefore has the same physical jump and length. Its lower pair is zero by the original gauge in `Signed`.

For (106), (119) of Lucietti–Tomlinson (2020), each pair of factors contributed by a whole finite rod of length \(s\) starting at \(z\) is \((y-z-s)I+J\) forward and \((y-z)I-J\) backward. Consequently the cleared spectral product and both exterior potentials agree for the two frames. For the finite-axis adapted numerator, its last row on either side of the infinity form gets multiplied by \(\sigma\). Its diagonal 22 entry thus agrees at *both* endpoints. The proof applies to every complementary row, including nonintegral choices in the native matrix datum. [Frame-change identities](../lean/VacuumBlackHoles/GeneralTransferFrameChange.lean)

## Four equations from matrix symmetry

In the identity frame put

\[
K=(1,-p,-q)^T(1,u,v),\qquad J=(-F,-G,a)^T(0,0,1),\qquad T=\operatorname{diag}(-1,1,-1).
\]

The left adjugate and right block at the exterior ends are

\[
 L(y)=\begin{pmatrix}-y&0&v-F\\0&-y&-pv-G\\0&0&1\end{pmatrix},\qquad
 R(y)=\begin{pmatrix}-1&-u&0\\0&y-Z&0\\0&uq&-1\end{pmatrix}.
\]

Hence the cleared spectral matrix is \(S(y)=T L(y)((y-h)I+K)((y-Z)I+J)R(y)\). Set \(s_{ij}=S_{ij}-S_{ji}\), and define

\[
 E=p-u(1+a+q(F-v)),\qquad W=q-v+u(pv+G)-F(up-2),\qquad
 D=(1-up)^2-q(F+u(uq+G)).
\]

Direct multiplication yields \(s_{01}(1)+s_{01}(-1)-2s_{01}(0)=2E\) and \(s_{02}(1)-s_{02}(0)=W\). Symmetry forces \(E=W=0\), the two angular momentum equations (251) of 2020, equivalently (26) of 2021 at \(n=0\).

Let \(N(y)\) be the cleared adapted numerator on the finite rod in the identity frame. Its prefix and suffix give

\[
 N(y)=-\operatorname{diag}(h-y,h-y,1)(yI-K)
 \begin{pmatrix}-1&0&v-F\\0&-1&-pv-G\\0&0&y\end{pmatrix}
 T\left[\begin{pmatrix}Z-y&0&F\\0&Z-y&G\\0&0&1\end{pmatrix}R(y)\right]^T.
\]

Spectral symmetry implies symmetry of this numerator at every point, including the poles, by the existing polynomial numerator transport theorem. Write \(n_{i2}=N_{i2}(Z)-N_{2i}(Z)\). Two polynomial identities are

\[
 \begin{aligned}
 n_{02}&=F D-aq(1-u^2)+aW,\\
 n_{12}&=G D+a^2qu-a\big(s_{12}(1)-s_{12}(0)\big).
 \end{aligned}
\]

Both left sides, \(W\), and both spectral skew entries vanish. This proves both Ernst equations (252) of 2020, equivalently (27) of 2021. The calculation divides by neither angular velocity nor angular momentum.

## Positivity and balance

The same diagonal is \(N_{22}(h)=-D\). With the other two pole factors \(-ha\), this gives \(2ha\,r_D^-=D\), strictly positive by the lower-axis sign at \(h\). At \(Z\) let \(N_R\) be the right exterior numerator and put \(A=a(1-vq+a)+Guq\). Matrix multiplication gives

\[
 (N_R)_{22}(Z)=A,\qquad N_{22}(Z)=-A-C,\qquad C=D+a(1-2up)-u qG.
\]

The two residue denominators are both \(2aZ\), which yields \(C=-2aZ(r_D^++r_R^-)=0\) at the ordinary corner, as in (36)–(37) of 2021. Together with the angular and Ernst equations this gives the four-rod system in the paper’s normalization from the native hypotheses. [Canonical matrix identities](../lean/VacuumBlackHoles/RingFourRodNativeMatrices.lean) · [Native extraction theorem](../lean/VacuumBlackHoles/RingFourRodNativeEquations.lean)

At the balanced \(n=0\) one-spin control, \((u,v,p,q,a,F,G)=(1/2,0,8/7,0,9/7,0,0)\) gives \((h,D)=(3/7,9/49)\). At the two-spin control, \((2/3,17/12,13/14,1/7,15/28,5/12,-15/56)\) gives \((h,D)=(5/28,5/49)\). All four equation residuals and \(C\) vanish exactly at both points.

An independent review recomputed the four skew identities and three diagonal readings as polynomial identities in the native transfer factors. The signed controls give the six residues in increasing rod order as $(−1/8,−3/8,1/2,1/6,−2/3,2/3)$ and $(−2/5,−5/24,5/18,8/15,−9/10,9/10)$, respectively.
