# Real transport on the measured Pomeransky–Sen'kov ring

**Result.** Every balanced ring with \(0\leq\nu<\mu<1\) in Chen–Hong–Teo (CHT) parameters and \(\varkappa>0\) admits the two exterior-normalized real transports in *RealTransportInputs*. They use the actual mass-normalized Gram throughout the orbit half-plane. Both full differential systems, the pairing at infinity, all four native potential columns and all six incident end records are determined below. The calculation includes the phantom ordinate inside the left axis, the singly spinning edge, independent spin signs and the other Weyl order. In original Pomeransky–Sen'kov (PS) notation the parameters are \(\lambda_{\rm PS}=\mu+\nu,\ \nu_{\rm PS}=\mu\nu,\ k_{\rm PS}=\varkappa\). [Real transport record](../lean/VacuumBlackHoles/RealTransportInputs.lean) · [CHT §3 and Appendix B.1](https://arxiv.org/pdf/1108.1849) · [Original PS metric](https://arxiv.org/html/hep-th/0612005)

**Proof status.** The rational identities and sign certificates below are exact computations with free parameters. The interpretation of the two characteristic roots, the limits of analytic rational functions, the coordinate and marking changes, and the section topology are hand deductions. The identification of the physical exterior and its horizon uses the explicit spacetime literature. This is an external realization of the Lean record. The calculation starts with the finite dressing and the independently transcribed PS metric. This gives the inputs independently of the classification and the native necessary matrix identities. [Checker](../scripts/check_ring_real_inputs.py) · [Six-entry physical Gram comparison](ring-dressing-physical-gram.md) · [Characteristic interface](../lean/VacuumBlackHoles/RealTransportMatrixForm.lean)

## Coordinates and measured fields

Write \(p,q\) for the rational CHT orbit coordinates called \(u,v\) in the dressing calculation. Put
\[
 e_\mu=\frac{1+\mu}{1-\mu},\quad
 r=\frac{(1-\mu)(1+\nu)}{(1+\mu)(1-\nu)},\quad
 w=\sqrt{\nu/\mu}\frac{1+\mu}{1+\nu},\qquad
 p=\frac{1-x}{e_\mu(1+x)},\quad q=\frac{1-y}{e_\mu(1+y)} .
\]
Here \(0<r<1,\ 0\le w<1,\ p>0,\ q<-1\). Conversely \(e_\mu^2=(1-r^2w^2)/(r^2(1-w^2))\), \(\mu=(e_\mu-1)/(e_\mu+1)\), \(\nu=(re_\mu-1)/(re_\mu+1)\). Use the scale \(\varkappa^2=r(1+r)^2/4\) temporarily. The four seed origins, in order, are
\[
 z_4=\varkappa^2,\qquad z_1=z_4-(1+r)/2,\qquad
 z_2=-r(1-r^2)/4,\qquad z_3=r(1-r^2)/4 .
\]
The physical junctions are \(z_2,z_3,z_4\). At \(\mu=\nu\) the horizon interval contracts to a point. The record requires positive horizon length. The following table uses \(s\) for the free coordinate on each boundary edge. Every ordinate follows by restricting the CHT Weyl map. [CHT (2.14)–(2.16) and Fig. 2](https://arxiv.org/pdf/1108.1849#page=7)

| Rod in increasing \(z\) | Ring coordinate edge | \(z(s)\) | Zero-potential anchor | Collapsing field |
| --- | --- | --- | --- | --- |
| Left axis | \(p=\infty,\ s=q<-1\) | \(z_4+r(1+r)s/2\) | \(s=-\infty\) | \(m_2\) |
| Horizon | \(q=-1,\ s=p>0\) | \(z_4-r(1+r)(r+s)/(2(1+s))\) | \(s=\infty\), at \(z_2\) | \(\ell\) |
| Finite axis | \(p=0,\ s=q<-1\) | \(z_4+r^2(1+r)/(2s)\) | \(s=-1\), at \(z_3\) | \(m_2\) |
| Right axis | \(q=-\infty,\ s=p>0\) | \(z_4+r(1+r)s/2\) | \(s=\infty\) | \(m_1\) |

Write \(t=\rho^2\). The Jacobian \(\partial(t,z)/\partial(p,q)\) has a strict sign throughout the open rectangle. On the four edges the inward coordinates \(n=1/p,-1-q,p,-1/q\), respectively, have \(t/n>0\) at the edge and \(dz/ds\ne0\). These are polynomial sign checks. Consequently \(t,z\) are analytic open-rod coordinates on *each* edge, including at \(s=-1/r\) on the left. For the global chart, finite approaches to the rectangle boundary have \(t\to0\), except at spatial infinity \(p,-q\to\infty\). There the distance \(\sqrt{t+(z-z_4)^2}\) is asymptotic to \(r(1+r)p|q|/(2(p+|q|))\). The interior Weyl map is therefore a proper local diffeomorphism to the connected open half-plane. Its image is open and closed, and a connected covering of that simply connected target has one sheet. The edge formulas extend the map to the completed orbit space, with the three common endpoint values. This gives the orbit chart directly. [Weyl map and scaled poles](ring-dressing-physical-gram.md)

The mass units are
\[
 \alpha=\frac{8M}{3\pi}=\frac{(1+r)^2(1-r)(1+rw^2)}{1-w^2},\qquad
 \widehat\rho=\rho/\alpha,\qquad Y=2(z-z_2)/\alpha .
\]
Choose the record's radial scale \(1\). At spectral ordinate \(\widehat k=Y/2\), let \(k=z_2+\alpha\widehat k\). In the characteristic quadrant \(u,v>0\), \(t=\alpha^2uv,\ z=k+\alpha(v-u)/2\), with roots \(\lambda_+=\alpha u,\ \lambda_-=-\alpha v\). The orbit chart evaluates the supplied Gram at \((\sqrt{uv},Y+v-u)\), including at \((0,Y)\) for the boundary block. [Characteristic point and boundary identification](../lean/VacuumBlackHoles/RealTransportMatrixForm.lean)

To keep all computations rational choose \(L=\sqrt{(1-w^2)(1-r^2w^2)},\ \chi=\alpha L^2,\ D=\operatorname{diag}(1,\sqrt\chi,\sqrt\chi)\). Let \(Q=A J_t\operatorname{diag}(1,L,L)\), where \(A\) is CHT (2.12) and \(J_t\) reverses time as in their physical metric. The polynomial matrix \(Q\) is displayed in the physical Gram comparison. Define
\[
 g=Q^TG_{\rm raw}Q=Dg_mD,\qquad G=Q^TG_{\rm raw},\qquad
 J=Q^T\operatorname{diag}(0,-1,1).
\]
Here \(g_m\) is the physical mass-normalized Gram, with the angular order \((\psi,\phi)_{\rm CHT}=(\phi,\psi)_{\rm PS}\). The checker compares all six entries to PS (1)–(3) afresh. It verifies \(\det g=-L^4t\), so \(\det g_m=-uv\). An auxiliary frame \(Y_a\) gives the physical fixed-basis frame \(D^{-1}Y_aD\). Thus in the auxiliary basis the infinity pairing is \(C'=D^{-1} C D^{-1}=\operatorname{diag}(-1,1/\chi,-1/\chi)\). Congruence back gives exactly \(C=\operatorname{diag}(-1,1,-1)\). [Physical Gram, rotation and time choice](ring-dressing-physical-gram.md) · [LT (194)–(202)](https://arxiv.org/pdf/2008.12761v2#page=35)

## Both bulk equations and the independently anchored frames

Let \(F\) denote the original CHT seed dressed with its three projective polarization rows. The checker eliminates the same three pivots as for the physical Gram, now keeping the linear and quadratic coefficients of the spectral numerator. With \(h=(p-q)^2/(1+r)\), \(d=hp_4,\ e=ht/p_4,\ l=h\lambda\), write \((d-l)(e+l)F=\sum_{i=0}^3 C_i l^i\). The seed and row polynomials give \(C_0=h^2tG_{\rm raw}\) and \(hC_3=\operatorname{diag}(0,1,-1)\). Put \(X=-Q^TC_1/h,\ Z=-Q^T(C_2+G_{\rm raw})\). Eliminating \(\lambda^2=2(k-z)\lambda+t\) gives the full frame
\[
 2(k-z_4)\,Q^T F
   =A+\lambda B,\qquad A=X+\delta G+tJ,\qquad B=Z+\delta J,\qquad
 \delta=2(k-z).
 \tag{1}
\]
Every coefficient of the phantom radical vanishes in the exact quadratic algebra. To check regularity, the program factors *every distinct reduced denominator* of \(g,G,X,Z\) on the full bulk domain. Substituting \(r=a/(1+a),\ p=b,\ q=-1-c,\ w=d'/(1+d')\) makes the cleared coefficients of each factor have one strict sign, with a nonzero polynomial at \(d'=0\). It also checks the leading denominators at the four physical edges **before edge-specific cancellation** and at each true two-coordinate corner. The analytic limits used below follow at every point covered by these certificates. [Raw seed and polarization rows](ring-dressing-physical-gram.md) · [Coefficient and denominator calculations](../scripts/check_ring_real_inputs.py)

For \(N=A+\lambda B\), direct differentiation in \(p,q\) and inversion of the Weyl Jacobian give the following two identities. Subscripts \(t,z,\lambda\) on \(N\) hold the other displayed variables and \(k\) fixed before imposing the quadratic relation.
\[
 2\lambda N_t+N_z=g_zg^{-1}N,\qquad
 2tN_t-\lambda N_z+2\lambda N_\lambda=2t g_tg^{-1}N.
 \tag{2}
\]
Both matrix remainders vanish identically in \(r,p,q,w\), coefficient by coefficient in \(\lambda,\delta\). For a check of their meaning take \(\lambda,\eta\) at fixed \(k\), with \(t=-\lambda\eta,\ z=k-(\lambda+\eta)/2\). Equation (2) is \(\partial_\eta N=-g_zg^{-1}N/2,\ \partial_\lambda N=-\eta g_tg^{-1}N\). On the two real roots, the hatted chain rule gives respectively the positive-root derivatives in directions \(u,v\) with coefficients \(v(g_m)_{\widehat t}g_m^{-1},(g_m)_{\widehat z}g_m^{-1}/2\), and the negative-root coefficients \(-(g_m)_{\widehat z}g_m^{-1}/2,u(g_m)_{\widehat t}g_m^{-1}\). These are all four frame equations. The symmetric physical derivatives and the metric chain rule supply the other fields of *QuadrantEquations*. Right multipliers below depend only on \(k\). The record evaluates the fields on the positive quadrant and takes its limits there. Zero extension supplies values on the rest of their declared domains. The same convention extends each physical potential outside its rod after assigning its measured endpoint values. [Real conservation equations](../lean/VacuumBlackHoles/RealBZConservation.lean)

On rod \(a\) use the auxiliary adapted-row matrix \(T_a\). The two \(m_2\) axes use the identity. The right exterior exchanges the two angular slots. The horizon has rows \(e_1^T,e_2^T,(1,o_1,o_2)\), where indices on fixed Killing slots start at zero. The kernel of the **measured** horizon Gram gives
\[
 o_1=\frac{1}{(1+r)(1-r^2w^2)},\qquad
 o_2=\frac{w(1+r^2-2r^2w^2)}
 {(1-r^2)(1-r^2w^2)(1+rw^2)} .
\]
The dimensionless physical angular velocities are \(\omega_i=\sqrt\chi\,o_i\). The program solves for the kernel at one anchor, then checks it on the entire horizon. These inverse frames obey \(T_aD=D_aT_{a,m}\), where \(T_{a,m}\) is the actual physical rod inverse, \(D_a=D\) on axes and \(D_a=\operatorname{diag}(\sqrt\chi,\sqrt\chi,1)\) on the horizon. Thus the auxiliary potential column is \(b_a=(D_a)_{\rm top} b_{a,m}/(D_a)_{22}\).

On each edge take the nonzero-root trace of (1),
\[
 E_a(s,k)=T_a\{X+\delta(G+Z)+\delta^2J\}\big|_{\rm edge}.
\]
For \(i=0,1\) set \(W_{a,i}=-E_{a,i}(s_{\rm anchor},k)\), using the indicated infinity limit when appropriate. Set \(W_{a,2}=\alpha E_{a,2}(s,k)/\delta\). The subscript denotes a row. This prescription fixes the two exterior multipliers independently, including their potential integration constants. The checker verifies that \(W_a\) is independent of \(s\), with polynomial degree at most two in \(k\), and computes \(b_a(s)\) from an entry of \(E_{a,i}+W_{a,i}\) divided by the matching entry of \(W_{a,2}\). All columns and each full row satisfy
\[
 E_a=\begin{pmatrix}-I_2&b_a(s)\\0&\delta/\alpha\end{pmatrix}W_a,\qquad
 b_a(s_{\rm anchor})=0,\qquad
 \alpha\,\frac{db_{a,i}}{ds}
   =-2\,\frac{dz}{ds}\left.\frac{(T_agT_a^T)_{i2}}{(T_agT_a^T)_{22}}\right|_{\rm edge}.
 \tag{3}
\]
The final ratio is taken from the bulk before restriction. This independently identifies the extracted functions as the metric's gauged Ernst or twist potentials, in the convention of LT (93)–(100). Equations (1) and (3), together with the four elementary anchors, are finite rational formulas for the full column at any ordinate. [Rod potentials and normalized exterior frames](bz-canonical-rotating.md) · [LT §3.3](https://arxiv.org/pdf/2008.12761v2#page=21)

Write \(\mathcal W_a=T_a^{-1}W_a\). In the auxiliary fixed basis the normalized frames are
\[
 Y_L=(A+\lambda_+B)\mathcal W_L^{-1},\qquad
 Y_R=(A+\lambda_-B)\mathcal W_R^{-1}.
\]
At the interior point \(p=1,q=-2\) the checker obtains \(B^Tg^{-1}A=A^Tg^{-1}B\), and
\[
 A^Tg^{-1}A-tB^Tg^{-1}B+\delta B^Tg^{-1}A
                 =\mathcal W_R^T C'\mathcal W_L .
\]
Both shape parameters and the entire spectrum are indeterminate here. The left side is \((A+\lambda_-B)^Tg^{-1}(A+\lambda_+B)\). Equation (2) and symmetry of \(g\) make the pairing constant on the connected physical quadrant. Hence \(Y_R^Tg^{-1}Y_L=C'\) everywhere, in particular at spatial infinity. This evaluation uses the two previously measured exterior normalizations. [Conservation calculation](direct-rod-identities.md) · [General asymptotic calibration](real-transport-infinity.md)

## Native data and six incident ends

The only finite axis has primitive row \((0,1)\), complement \((1,0)\) and lower-zero gauge. In the doubled mass ordinate the horizon and finite-axis lengths and the auxiliary upper endpoint columns are
\[
\begin{split}
 h_H&=\frac{r(1-w^2)}{(1+r)(1+rw^2)},&
 d_A&=\frac{r^2(1-w^2)}{(1-r^2)(1+rw^2)},\\
 b_H^+&=(1-r^3w^2,\ r(1-r)w),&
 b_A^+&=\left(\frac{f}{1-r^2w^2},-rf\right),\qquad
 f=\frac{wr^2(1-w^2)}{(1-r^2)(1+rw^2)} .
\end{split}
\]
In physical units of the record \(j_i=(b_H^+)_i/\sqrt\chi\). Direct substitution of the two signed angular momenta in PS (12) gives \(b_H^+=\sqrt\chi\,4(J_1,J_2)/(\pi\alpha^{3/2})\). The checker verifies \(h_H=1-o\cdot b_H^+\). For the two finite rods form the sum of the actual jumps \(S=\sum T_a^{-1}(-b_{a,0}^+,-b_{a,1}^+,d_a)^T(T_a)_{2,*}\), with \(d_a=h_H,d_A\). The measured endpoint columns on the outer axes are exactly \((S_{02},S_{12})\) on the left and \((-S_{01},-S_{21})\) on the right. These checks supply the endpoint gauges built into *GeneralTransfer.Data*, before constructing products of corners. [Native datum](../lean/VacuumBlackHoles/GeneralTransferData.lean) · [PS mass and angular momenta](https://arxiv.org/html/hep-th/0612005)

At each of \(z_2,z_3,z_4\), the two physical endpoint Grams agree. The determinant of the incident adapted upper block is zero on both sides. It varies continuously along each incident interval, is negative on each axis and is positive on the horizon, whose upper block is positive definite. Strict signs follow from the same positive-coefficient test. At the ordinary corner the stationary norm is \(-r^2(1-w^2)^2/(1-r^2w^2)^2\). In the mass-normalized metric the two physical determinant slopes against \((Y-Y_4)/2\) are \(+2r(1-w^2)/(1-r^2w^2)\) from the finite axis and its negative from the right exterior. Their common square is \(-4(g_m)_{00}\). These are the two *SmoothCornerSlopes* limits. [Endpoint fields](../lean/VacuumBlackHoles/GeometricDataIndex.lean)

For a corner \(c\), form each incident fixed-basis triangular matrix \(X_a(c,k)\) from (3), with its physical endpoint column. Before converting units, its auxiliary expression is \(T_a^{-1}\bigl(\begin{smallmatrix}-I&b_a(c)\\0&2(k-c)/\alpha\end{smallmatrix}\bigr)T_a\). The checker verifies
\[
     P_c\mathcal W_{\rm right}=\mathcal W_{\rm left},\qquad
     P_c=X_{\rm left}(c,k)^{-1}X_{\rm right}(c,k).
\]
These three ordered factors give the backward prefix from the left-normalized frame and the forward suffix from the independently right-normalized frame. At an arbitrary interior ordinate of any rod put \(z=k,\ u=v=\varepsilon\), so \(t=\alpha^2\varepsilon^2,\ \lambda_\pm=\pm\alpha\varepsilon\). In (1) the upper rows tend to those of \(T_aX\), and the last row of \(T_aX\) vanishes on the rod. Analyticity in \(t\) makes its divided last row tend to zero. The remaining divided last row tends to \(\pm\alpha(T_aZ)_{2,*}\). Direct substitution gives, on *both* sheets,
\[
 \begin{pmatrix}(T_aX)_{0,*}\\ (T_aX)_{1,*}\\
                  \pm\alpha(T_aZ)_{2,*}\end{pmatrix}_{z=k,\ t=0}
       =\begin{pmatrix}-I_2&b_a\\0&\pm1\end{pmatrix} W_a(k).
 \tag{4}
\]
Similarly, for \(H'\) the upper block of \(T_agT_a^T\), the checker computes \(\lim (T_agT_a^T)_{22}/\varepsilon^2=-\chi^2/\det H'\) and finite \((T_agT_a^T)_{i2}/t\) for \(i=0,1\). Conversion by \(D_a\) gives exactly the metric limit \(\operatorname{diag}(H,-1/\det H)\) for the *measured* physical block \(H\). Multiplying (4) by the corresponding exterior inverse and converting by \(D_a,D\) gives \(\operatorname{sheet}(+1,b_{a,m}) T_{a,m}\operatorname{backward}\) and \(\operatorname{sheet}(-1,b_{a,m}) T_{a,m}\operatorname{forward}\). Thus the two sides of the three cuts use, respectively, left axis/horizon, horizon/finite axis, and finite axis/right axis, throughout the appropriate one-sided intervals. [Exact three-limit interface](../lean/VacuumBlackHoles/RealRodPairing.lean)

**The phantom ordinate.** For both exterior calibrations the fixed weight matrix has
\[
 \det\mathcal W_{\bullet}=-16\chi(k-z_1)(k-z_2)(k-z_3)(k-z_4).
\]
At \(k=z_1\), both \(A\,\operatorname{adj}\mathcal W_\bullet\) and \(B\,\operatorname{adj}\mathcal W_\bullet\) vanish identically over the full bulk field. Polynomial division by the monic factor \(k-z_1\) removes this simple divisor without changing spatial denominators. Consequently each normalized frame continues on both lifts. The raw determinant identity and the displayed exterior determinant give the continued physical determinant \(\lambda/\alpha\), which is nonzero in the open quadrant also at \(k=z_1\). As an independent check at the joint spectral and spatial point \(s=-1/r\) on the left rod, the program differentiates the numerator and determinant in \(k\) at the canceled factor. The two divided physical frames at that exact ordinate give the empty backward prefix and the full three-factor forward suffix in (4). The three true junction ordinates are the endpoints of the open spectral intervals in the record. [Phantom and lifted regularity](bz-regularity.md) · [Direct divided-row calculation](../scripts/check_ring_real_inputs.py)

## Scale, signs, ordering and section

For any other \(\varkappa>0\) write \(\varkappa'=c\varkappa\), \(c>0\). Then \((\rho,z,k,\lambda,\alpha)\) all scale by \(c^2\), and the physical Gram changes by congruence with \(\operatorname{diag}(1,c,c)\). It follows that \(g_m,\widehat\rho,(z-z_2)/\alpha\), the marked dimensionless data and the normalized characteristic equations are identical. The positive-scale result covers every ADM mass in the family. For \(\nu=0\) the checker sets \(w=0\) in the two spin-dependent polarization rows before any Schur elimination, and repeats the entire calculation with \(r,p,q\) free. In particular \(o_2,\ j_2,\ b_A^+\) vanish there, while \(\chi>0\) and the three physical nodes and phantom stay distinct. [Physical scale covariance](ring-dressing-physical-gram.md) · [Singly spinning exterior](https://arxiv.org/abs/0807.2309)

An independent angular reflection acts in the fixed physical frame by \(K=\operatorname{diag}(1,\sigma_1,\sigma_2)\), \(\sigma_i=\pm1\). Conjugating the metric and both frames by \(K\) preserves the exterior normalizations and multiplies each physical pair \((\omega_i,j_i)\) by \(\sigma_i\). A change of sign of the finite primitive representative also changes the sign of its last adapted row. The checker transforms its potential by the corresponding signed adapted change. It recomputes the endpoint jumps, the cut equations and the ordinary slopes for these choices.

For Weyl reversal take \(z'=z_2+z_4-z,\ k'=z_2+z_4-k,\ \lambda'=-\lambda\), and let \(P\) exchange the angular slots. Then \(u'=v,\ v'=u\), and the physical fixed-basis frames become \(P Y_{R,m}P^T D_L,\ P Y_{L,m}P^T D_R\), with \(D_L=\operatorname{diag}(1,1,-1)\), \(D_R=\operatorname{diag}(1,-1,1)\). They give \(D_R P C^T P^T D_L=C\). On a finite interval the new zero is the **old upper** endpoint. If the adapted change is \(\operatorname{diag}(K_2,c_*)\), its reversed column is \(K_2(b_{\rm old}^+-b_{\rm old}(s))/c_*\), with the old infinity zero used on an exterior. This shear is included when recomputing the corner factors. All sixteen combinations of Weyl order, spin signs and finite primitive sign are checked with the shape parameters free. [Native order reversal](../scripts/ring_native_reversal.py) · [Full-frame marking checks](../scripts/check_ring_real_inputs.py)

The measured section lies over \(q=-1,\ 0\le p\le\infty\), with image the closed horizon interval. Its regular cross-section has a torus above the interior and the same primitive \(m_2\) circle collapsing at both ends. The other angular circle remains free, giving \(S^1\times S^2\). Thus the adjacent lattice determinant is zero. The section has infinite cyclic fundamental group, whereas a lens space of positive order has finite fundamental group, giving the record's *LensIndexIdentification*. The two primitive axes at the ordinary junction have determinant of absolute value one. The physical horizon identification and regular horizon section are supplied in §5.6 of Chruściel–Cortier–García-Parrado and, on the singly spinning edge, the Emparan–Reall extension. Combining these geometric identifications with the symbolically checked Gram, native datum, bulk frames, end records and slopes gives the record for the actual spacetime. [Doubly spinning horizon and topology, §5.6](https://arxiv.org/pdf/0911.0802#page=68) · [Singly spinning horizon and topology](https://arxiv.org/abs/0807.2309) · [CHT rod directions and balance](https://arxiv.org/pdf/1108.1849#page=12)

Run <code>.venv/bin/python scripts/check_ring_real_inputs.py</code> from the repository root.

## Independent adversarial review

**Verdict (hand check and exact controls).** Smoothness of the metric at the extra seed location does not by itself justify inverting the raw generating matrix there. From the seed (2.4) and the three dressing factors the reviewer obtains
\[
  \det\Psi_{\rm raw}=2\lambda\,(k-z_1)(k-z_2)(k-z_3)/(k-z_4)^2 .
\]
Thus \(k=z_1\) really is singular for the raw frame even at an ordinary bulk point. The calibrated numerator is divisible by this factor as a **matrix**, and the checker evaluates both divided rows there after cancellation. Independently, normalizing against the value of the same frame at a regular nonzero-root exterior anchor gives interior parallel transport smooth in real \(k\). At the open-rod point itself the two transverse estimates then give the signed divided limits. Both steps are required. At the three *physical* junctions the six records use a one-sided determinant limit and the transport on the incident open interval. The endpoint matrices at their own spectral poles are never inverted.

In the balanced CHT chart \(c=(\mu-\nu)/(1-\mu\nu)\) gives \(z_2-z_1=2\varkappa^2c(1+c)/(1-c)>0\). The reviewer obtained \(\alpha_{\rm CHT}=1\), \(\beta_{\rm CHT}=\nu(1-\mu^2)/(\mu(1-\nu^2))\) directly from (2.17)–(2.18). These have regular values at \(\nu=0\) even though the unbalanced expression (2.11) becomes indeterminate there. The separate one-spin run uses the regular balanced values before dressing. The reviewer independently recovered the exterior sign matrices under Weyl reversal, the re-zeroing of each finite rod at its new lower end, and \(D_RP C^T P^T D_L=C\). All pertain to the pairing of the two independently normalized real frames. [CHT (2.4), (2.6), (2.11), (2.17)–(2.18)](https://arxiv.org/pdf/1108.1849v2#page=5) · [LT (89), (95)–(106), (202)](https://arxiv.org/pdf/2008.12761v2#page=20)
