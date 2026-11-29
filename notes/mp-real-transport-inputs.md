# Two independently normalized real transports for every subextreme Myers–Perry hole

**Hand theorem and exact polynomial verification.** Let the five-dimensional Myers–Perry mass parameter be \(\mu_0>(|\tilde a|+|\tilde b|)^2\), with either sign allowed independently for each rotation length. On its actual Killing Gram, two explicit frames satisfy all four characteristic equations in every open quadrant whose real spectral ordinate lies on an open rod. Their pairing is \(C=\operatorname{diag}(-1,1,-1)\) throughout the bulk. Both divided frames and the divided Gram have the native `ScaledLimits` on the entire left axis, horizon and right axis. This gives the four incident `EndInputs` in the mass-normalized `RealTransportInputs` interface. The construction includes the two single-spin families, Tangherlini and arbitrarily short positive horizon intervals. The executable certificate uses polynomial identities with both spins, both position coordinates and the signed root indeterminate. The rotating instance is a hand construction with computer algebra. Its assembly into a Lean term remains open. [Exact verification](../scripts/check_mp_real_inputs.py) · [Lean field definitions](../lean/VacuumBlackHoles/RealTransportMatrixForm.lean) · [Complete record](../lean/VacuumBlackHoles/RealTransportInputs.lean)

## The physical metric and its scales

Choose units in which the outer squared Boyer–Lindquist radius is \(4\). Write
\[
 a=2s,\quad b=2r,\quad V=(1+r^2)(1+s^2),\quad
 \mu=4V,\quad \delta=1-r^2s^2>0 .
\]
Here \(r,s\) range over all real pairs with \(|rs|<1\). Indeed, for a given physical hole let \(R_+>R_-\geq0\) be the roots of \((R+\tilde a^2)(R+\tilde b^2)=\mu_0R\). Take \(s=\tilde a/\sqrt{R_+}\), \(r=\tilde b/\sqrt{R_+}\). Then \(r^2s^2=R_-/R_+\). Multiplying lengths in the displayed metric by \(\sqrt{R_+}/2\) returns the original parameters. [Harmark (5.11)–(5.18)](https://arxiv.org/pdf/hep-th/0408141#page=23)

Use \(x>1\), \(-1<\eta<1\) in the open orbit space and include its faces by closure. Put \(f=(1-\eta)/2=\sin^2\theta\), \(c=(1+\eta)/2=\cos^2\theta\). The squared radius, Weyl chart and spectral parameter are
\[
 R=4+2\delta(x-1),\quad \tau=(x^2-1)(1-\eta^2),\quad
 t=\rho^2=\delta^2\tau,\quad z=\delta(1+x\eta),\quad
 k=\delta(1+\kappa).
\]
Thus the endpoints in \(Y=2z\) are \(0\) and \(D=4\delta\). In the primitive basis \((\partial_t,m_1,m_2)\), with future-directed stationary field, the physical Killing Gram is
\[
 \begin{split}
 \Sigma&=R+a^2c+b^2f=2W,\qquad
 W=(x-1)\delta+2+r^2(1-\eta)+s^2(1+\eta),\\
 G&=\operatorname{diag}(-1,(R+a^2)f,(R+b^2)c)
      +\frac{\mu}{\Sigma}(1,-af,-bc)^T(1,-af,-bc).
 \end{split}
\]
The script verifies \(\det G=-\delta^2\tau\). In particular \(W>0\) up to all three rods and \(\det G\ne0\) everywhere in the interior. [Harmark (5.11)–(5.16)](https://arxiv.org/pdf/hep-th/0408141#page=23)

## A rational frame and the two exterior normalizations

Write \(L=\lambda/\delta\) for a signed spectral root and \(z_0=x\eta\), so \(2(\kappa-z_0)L=L^2-\tau\). Denote the trajectories by
\[
 p_A=(x-1)(1-\eta),\quad p_B=(x+1)(1-\eta),\quad
 q_A=-(x+1)(1+\eta),\quad q_B=-(x-1)(1+\eta).
\]
The raw frame is
\[
 \begin{gathered}
 V_0=\begin{pmatrix}r&-s\\0&-(x+1)\\x+1&0\end{pmatrix},\quad
 B_0=\begin{pmatrix}r(1-\eta)&0&1\\s(1+\eta)&1&0\end{pmatrix},\quad
 K=\begin{pmatrix}-1&2s&2r\\0&1&-rs\\0&-rs&1\end{pmatrix},\\
 J=\begin{pmatrix}
 (x+1+s^2(1+\eta))(x+\eta)&-rs(x^2-\eta^2)\\
 -rs(x^2-\eta^2)&(x+1+r^2(1-\eta))(x-\eta)
 \end{pmatrix},\\
 P(L)=K^T\big[2V_0 J\operatorname{diag}(L-q_B,L-p_A)B_0+
         (L-p_A)(L-q_B)(x+1)W I\big]\operatorname{diag}(1,L-q_A,p_B-L)K,\\
 d_F(L)=(x+1)W(p_B-L)(L-q_B),\qquad F(L)=P(L)/d_F(L).
 \end{gathered}
\]
These are the two-pole Myers–Perry dressing factors in outer-radius units. The certificate checks \(F(0)=G\) entrywise against the independent metric above and
\(\det F(L)=2\delta^2 L(\kappa+1)^2/(\kappa-1)\). On the cover \(d_F(L)=-2(x+1)W L(\kappa-1)\). In every required quadrant \(L\ne0\) and \(\kappa\ne\pm1\). [Pomeransky (8)–(11), (17)–(23)](https://arxiv.org/pdf/hep-th/0507250#page=8) · [Earlier half-length normalization](bz-canonical-rotating.md)

For \(j=r,s\) define
\[
 A_j^\pm=\frac{\kappa\delta\pm(1+2j^2+r^2s^2)}{(\kappa-1)\delta},
 \qquad B_j=\frac{4jV}{(\kappa-1)\delta},\qquad
 Q_j=\frac{j}{(\kappa-1)\delta},\qquad d_+=2\delta(\kappa+1).
\]
The nonzero-root traces on the two exterior axes give the independent right multipliers
\[
 M_L=\begin{pmatrix}
 A_r^+&0&-B_r\\ -2sA_r^+&d_+&2sB_r\\ Q_r&0&A_r^-
 \end{pmatrix},
 \qquad
 M_R=\begin{pmatrix}
 A_s^-&B_s&0\\ Q_s&-A_s^+&0\\ -2rA_s^-&-2rB_s&-d_+
 \end{pmatrix}.
\]
Their common determinant is \(2\delta(\kappa+1)^2/(\kappa-1)\). Below, the full exterior trace calculation also identifies \(M_L\) as the \(z\to-\infty\) limit of \(\operatorname{diag}(-1,-1,1/[2(k-z)])F\), and \(M_R\) as the \(z\to+\infty\) limit with prefactor \(\operatorname{diag}(-1,1/[2(k-z)],-1)\). Each physical exterior potential vanishes at its own infinity.

For \(u,v>0\) use \(t=uv\), \(z=k+(v-u)/2\). Define
\[
 U=F(u/\delta)M_L^{-1},\qquad V_-=F(-v/\delta)M_R^{-1},\qquad
 T=G_t,\quad Z=G_z .
\]
The frame determinants are \(u\) and \(-v\). At fixed \(L\), let \(F_\tau,F_{z_0}\) denote the two physical derivatives in dimensionless coordinates. Direct polynomial differentiation gives
\[
 \begin{aligned}
 F_L+(\tau/L)F_\tau-\tfrac12 F_{z_0}&=(\tau/L) G_\tau G^{-1}F,\\
 L F_\tau+\tfrac12F_{z_0}&=\tfrac12 G_{z_0}G^{-1}F.
 \end{aligned}
\]
For example \(2(x^2-\eta^2)\partial_\tau=x\partial_x-\eta\partial_\eta\) and \((x^2-\eta^2)\partial_{z_0}=\eta(x^2-1)\partial_x+x(1-\eta^2)\partial_\eta\). The script differentiates the displayed \(P,d_F,WG,W\) and clears the denominators of both equations. For \(L=u/\delta\) these are \(U_u=vTG^{-1}U\) and \(U_v=ZG^{-1}U/2\). For \(L=-v/\delta\) they give \((V_-)_u=-ZG^{-1}V_-/2\) and \((V_-)_v=uTG^{-1}V_-\). The chain rule gives \(G_u=vT-Z/2\) and \(G_v=uT+Z/2\), with \(G,T,Z\) symmetric. The fields on an adapted rod are \(E_i^{-1}U,E_i^{-1}V_-\) and \(E_i^{-1}(G,T,Z)E_i^{-T}\). These give the `QuadrantEquations` on the actual pullback. [Lean characteristic equations](../lean/VacuumBlackHoles/RealBZConservation.lean)

There is also a direct full-bulk identity
\[
 F(-\tau/L)^T G^{-1} F(L)=M_R(\kappa)^T C M_L(\kappa).
\]
The check evaluates \(P(-\tau/L)L^3\) by polynomial reversal and substitutes \(\kappa=x\eta+(L^2-\tau)/(2L)\) into the two exterior multipliers. Cross multiplication gives nine zero polynomials. Hence \(V_-^T G^{-1}U=C\) for every \(u,v>0\). This supplies the infinity limit for the same two frames in each adapted basis. The matrix \(C\) agrees with LT (202). [Exact full-bulk check](../scripts/check_mp_real_inputs.py) · [LT (202)](https://arxiv.org/pdf/2008.12761v2#page=36)

## Physical twists, traces and divided limits

Put \(p=a/(4+a^2)\), \(q=b/(4+b^2)\). These are the physical angular velocities in the chosen units. The common-to-adapted changes are \(E_i^{-1}\), where
\[
 E_L=I,\qquad E_H=\begin{pmatrix}-p&-q&1\\1&0&0\\0&1&0\end{pmatrix},
 \qquad E_R=\begin{pmatrix}1&0&0\\0&0&1\\0&1&0\end{pmatrix}.
\]
Write \(K_i\) for the upper block of \(E_i^{-1}GE_i^{-T}\) on the indicated open rod. The potential \(b_i\) uses the stationary and noncollapsing axial field on an axis, and both angular fields on the horizon.

| Rod | \(\Sigma_i\) | Physical \(b_i^T\) | \(\det K_i\) |
| --- | --- | --- | --- |
| Left, \(\eta=-1,\ Y<0\) | \(4+b^2-Y\) | \(\mu(b,-ab)/\Sigma_L\) | \(Y(D-Y)/\Sigma_L\) |
| Horizon, \(x=1,\ 0<Y<D\) | \((4+b^2)f+(4+a^2)c\) | \((\mu a-4\mu^2 p f^2/\Sigma_H,\ 4\mu^2 q c^2/\Sigma_H)\) | \(4\mu^2 fc/\Sigma_H\) |
| Right, \(\eta=1,\ Y>D\) | \(4+a^2+Y-D\) | \(\mu(-a,ab)/\Sigma_R\) | \(Y(D-Y)/\Sigma_R\) |

To obtain the twists directly from the metric, set \(g_i=E_i^{-1}GE_i^{-T}\). On each face the last column vanishes. The physical twist definitions in the chosen orientation give
\[
 \frac{d(b_i)_A}{dY}=\det K_i\,\frac{\partial_n(g_i)_{A3}}{\partial_n t}
 \quad(A=1,2)
\]
there, using \(n=\eta\) on either axis and \(n=x\) on the horizon. The transverse denominator is nonzero at every interior point of its rod. For example the two left derivatives are \(\mu(b,-ab)/\Sigma_L^2\). The certificate checks all six derivatives and the three determinants from the metric. The two exterior primitives vanish at infinity. The horizon primitive is zero at its lower end and equals \(\mu(a,b)^T\) at its upper end. The adjacent exterior endpoint values are \((\mu q,-\mu a q)^T\) and \((-\mu p,\mu b p)^T\). [LT (20), (32), (46)–(53)](https://arxiv.org/pdf/2008.12761v2#page=15) · [Mass-normalized quadratures](no-frame-rotating-rods.md)

Here is the calculation of the actual final rows. Write \(P(L)=\sum_{j=0}^3P_jL^j\) and \(G_0=(x+1)WG\). Since \(P_0=\tau G_0\), the cover relation gives \(F=\mathcal A+L\mathcal B\), with
\[
 \begin{aligned}
 d_0&=-2(x+1)W(\kappa-1),\\
 d_0\mathcal A&=P_1+\tau P_3-2(\kappa-z_0)G_0,\\
 d_0\mathcal B&=P_2+G_0+2(\kappa-z_0)P_3 .
 \end{aligned}
\]
For a column \(b_*\), let \(J(b_*,d)=\begin{pmatrix}-I_2&b_*\\0&d\end{pmatrix}\) and \(X_i=E_iJ(b_i,2(k-z))E_i^{-1}\). Set \(L=2(\kappa-z_0)\) on each face. Substitution into \(M_i=X_i^{-1}[\mathcal A+2(\kappa-z_0)\mathcal B]\) cancels the free rod coordinate in every entry. The exterior answers are exactly \(M_L,M_R\) above. Independently, on each whole face the certificate checks the polynomial identities
\[
 e_3^T E_i^{-1}\mathcal A=0,\qquad
 e_3^T E_i^{-1}\mathcal B=\delta\,e_3^T E_i^{-1}M_i .
\]
These identities certify the coefficient of the divided row, including its sign, for both root choices. The divided-frame calculation uses the individual frames and their physical potentials. The LT classification and `NecessaryMatrixForm` are downstream.

For either incident cut \(j=0,1\), evaluate the two \(X\)'s at its physical endpoint, keeping \(k\) arbitrary, and put \(P_j^{\rm cut}=X_j^{-1}X_{j+1}\). Both evaluations of \(\mathcal A+2(\kappa-z_0)\mathcal B\) agree there since \(d_0\ne0\). The script checks \(X_jM_j=X_{j+1}M_{j+1}\) at both endpoints. Thus \(M_H=(P_0^{\rm cut})^{-1}M_L\) is also a closed formula for the middle multiplier. With \(P=P_0^{\rm cut},\ Q=P_1^{\rm cut}\), all gauge inverses and products below are defined for \(\kappa\ne\pm1\). The singular factors in the two \(X\)-inverses at a cut are precisely the corresponding \(2(k-z_{\rm cut})\).

| Rod | \(M_iM_L^{-1}\), native backward prefix | \(M_iM_R^{-1}\), native forward suffix |
| --- | --- | --- |
| Left | \(I\) | \(PQ\) |
| Horizon | \(P^{-1}\) | \(Q\) |
| Right | \(Q^{-1}P^{-1}\) | \(I\) |

On the positive diagonal \(u=v=\varepsilon\), \(z_0=\kappa\), \(\tau=(\varepsilon/\delta)^2\) and \(L=\pm\varepsilon/\delta\). At each open rod point the two square roots \(\sqrt{(z_0\pm1)^2+\tau}\) are analytic in \(\tau\) at zero. Their half-sum and half-difference are \(x,\eta\). Thus \(\mathcal A,\mathcal B,g_i\) differ from their face values by \(O(\varepsilon^2)\). The upper rows at \(L=0\), \(z_0=\kappa\) are those of \(J(b_i,0)E_i^{-1}M_i\) by the trace identity continued to \(k=z\). Dividing the bottom frame row by \(\varepsilon\) now gives the two limits
\[
 J(b_i,+1)E_i^{-1}M_iM_L^{-1},\qquad
 J(b_i,-1)E_i^{-1}M_iM_R^{-1}.
\]
For the Gram, the mixed entries are \(O(\varepsilon^2)\). The code also checks \(\partial_n (g_i)_{33}/\partial_n t=-1/\det K_i\) at each face. Scaling the third row and column by \(1/\varepsilon\) therefore gives \(\operatorname{diag}(K_i,-1/\det K_i)\). These are exactly the three limits of `ScaledLimits`. At \(Y=0\) one uses the entire left axis and the entire horizon. At \(Y=D\) one uses the entire horizon and the entire right axis. The one-sided determinants vanish continuously at their respective ends, are negative on each open axis, and are positive on the open horizon. Both horizon records use the same functions over its full interval. [Scaled limits](../lean/VacuumBlackHoles/RealRodPairing.lean) · [The four cut-side fields](../lean/VacuumBlackHoles/RealTransportMatrixForm.lean)

## Mass normalization and geometric fields

For a length rescaling \(l>0\), write \(E=\operatorname{diag}(1,l,l)\), \(J_L=\operatorname{diag}(1,1,l^2)\), \(J_R=\operatorname{diag}(1,l^2,1)\). The rescaled fields and arguments are
\[
 G'=EGE,\quad U'=EUJ_LE^{-1},\quad V_-'=EV_-J_RE^{-1},\qquad
 (z',\rho',k',u',v')=l^2(z,\rho,k,u,v).
\]
The four equations follow by the chain rule and \(J_R^TCJ_L=E^2 C\) preserves the pairing. For an axis the two potential entries scale by \((l,l^2)\), and on the horizon both scale by \(l^3\). Indeed, for the adapted weights \(E_{a,L}=E_{a,R}=E,\ E_{a,H}=\operatorname{diag}(l,l,1)\) one has \(E'_i=E E_i E_{a,i}^{-1}\) and \(J(b'_i,l^2d)=E_{a,i}J(b_i,d)E_{a,i}^{-1}\operatorname{diag}(1,1,l^2)\). Therefore the rescaled nonzero traces give the rescaled endpoint transitions and divided rows with \(\varepsilon'=l^2\varepsilon\).

Take \(l=1/\sqrt{\mu}\). The chart is \((\hat\rho,Y/\mu)\) with \(\hat\rho=\delta\sqrt{\tau}/\mu\), giving `massRadius`. The native datum is
\[
 (j_1,j_2)=(a,b)/\sqrt{\mu},\qquad
 (w_1,w_2)=\sqrt{\mu}(p,q),\qquad
 h=1-w_1j_1-w_2j_2=4\delta/\mu,\qquad
 \mathrm{leftAxes}=\mathrm{rightAxes}=[] .
\]
In these units the endpoints are \(0,h\), the lower and upper exterior potentials are \((w_2,-j_1w_2)^T,\,(-w_1,j_2w_1)^T\) at their adjacent cuts, and the horizon jump is \((j_1,j_2)^T\). These are the actual `Data.L`, `Data.H` and `Data.right`. Explicitly \(1-w_1^2=\delta/(1+s^2)\) and \(1-w_2^2=\delta/(1+r^2)\). Conversely, for prescribed \(|w_i|<1\), let \(A_*=(1-w_2^2)/(1-w_1^2w_2^2)\) and \(B_*=(1-w_1^2)/(1-w_1^2w_2^2)\). Taking \(s=w_1\sqrt{A_*/B_*}\), \(r=w_2\sqrt{B_*/A_*}\) gives the displayed datum. All required denominators on a fixed open rod stay nonzero for either one-spin edge or \(r=s=0\). In the latter case \(h=1\), both potentials vanish on the axes and on the horizon, and both frames are diagonal. Changing the sign of \(s\) or \(r\) independently changes the sign of its rotation length and angular velocity. For instance, with \(s=0\) one has \(h=1/(1+r^2)\downarrow0\) as \(|r|\to\infty\). With both spins nonzero one can take \(|rs|\uparrow1\) at finite \(r,s\). Each positive interval has the displayed pointwise limits. The extremal face \(h=0\) has a different interval diagram. [Native horizon and endpoint gauges](../lean/VacuumBlackHoles/SameSideMatrices.lean) · [Native data](../lean/VacuumBlackHoles/GeneralTransferData.lean) · [Existing Lean identification of mass, spins and length](../lean/VacuumBlackHoles/MyersPerryComparison.lean)

The remaining geometric identifications are by hand. The half-sum and half-difference formulas give a continuous inverse from the closed Weyl half-plane to the closed prolate strip \(x\ge1,\ |\eta|\le1\), including the two corners. On either open axis the last adapted row vanishes and the complementary block is invertible, proving that the kernel is exactly its primitive circle. The two finite-axis lists are empty, so the finite-axis identifications, normal-axis premises and ordinary-corner slope conditions are vacuous. In the regular Myers–Perry extension the horizon section has the two \(2\pi\)-periodic angular coordinates of \(S^3\). In Hopf coordinates \((z_1,z_2)=(\sin\theta\,e^{i\phi},\cos\theta\,e^{i\psi})\) its orbit projection is \((0,h|z_2|^2)\), with image \([0,h]\) on the boundary. The adjacent primitive generators have determinant of absolute value one. The sphere lens-order theorem gives the corresponding `horizonTopology` field after identifying this physical section with \(S^3\). These geometric identifications and the elementary analytic limit arguments lie outside the polynomial checker. [Harmark, rod directions and horizon section](https://arxiv.org/pdf/hep-th/0408141#page=25) · [Hollands–Yazadjiev, Proposition 2](https://arxiv.org/pdf/0707.2775v2#page=10) · [Lean sphere lens order](../lean/VacuumBlackHoles/PublishedExampleTopology.lean)

Run `uv run python scripts/check_mp_real_inputs.py` from the repository root.

## Independent adversarial review

**Verdict (hand check and exact controls).** The strongest objection concerns a single right gauge on both spectral roots. In centered coordinates with interval endpoints \(\pm A\), the scalar factor from the auxiliary seed to the physical wave is \(s(\lambda)=-(m-\lambda)/(n-\lambda)\), where \(m,n\) are the positive pole trajectories over \(-A,+A\). Their quadratic equations give \(s(\lambda_+)s(\lambda_-)/s(0)=-(k+A)/(k-A)\). With the diagonal seed convention of Pomeransky (15)–(16) the raw pairing at \(k=0\) is positive definite. A common real congruence could never turn it into \(C\). The construction uses independent right multipliers fixed by the two exterior traces. The bulk product check uses the signed root relation \(k=z+(\lambda^2-\rho^2)/(2\lambda)\), fixed directly by the pole trajectories and LT (60)–(64), and the physical Gram in (5.11). The constant in LT (89), (202) concerns that cross-pairing.

At \((\mu,a,b)=(4,1,0),\ r_{\rm BL}^2=4,\ \theta=\pi/2\), the stationary norm is zero and the surviving axis block is \(\left(\begin{smallmatrix}0&-1\\-1&6\end{smallmatrix}\right)\). Its determinant is \(-1\). The reviewer also recovered both divided last-row limits from the two transverse equations, using the \(O(uv)\) lower-left current. The resulting error after division is \(O(\varepsilon)\) at a fixed open-rod ordinate. Independent gauges, this signature test and the nonzero outer root cover the two potential failures at an ergosurface and in the one-spin limit. [Pomeransky (5), (8), (15)–(20)](https://arxiv.org/pdf/hep-th/0507250#page=4) · [Harmark (5.11)–(5.18)](https://arxiv.org/pdf/hep-th/0408141#page=23) · [LT (61)–(66), (89), (202)](https://arxiv.org/pdf/2008.12761v2#page=20)
