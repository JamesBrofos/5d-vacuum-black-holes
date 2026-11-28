# From five-rod spectral products to endpoint and charge equations

**Statement for review.** For positive \(h,d,e\), the common-endpoint products of the same-side five-rod system give eight explicit rank-one residue contractions. The two gauge entries at the lower end of each finite rod are given by the same product. At infinity two equations in the first two transfer coefficients express the time Ernst charges. The statements use (106), (119), (143)–(147), (205)–(214) of Lucietti–Tomlinson (2020) with the convention just before (24) of their 2021 paper. [Frames and potentials](five-rod-system.md)

Use \(y=2k\), \(Z=(0,h,h+d,h+d+e)\). At endpoint \(Z_i\) write \(s_i=y-Z_i\). The block on either side is \(X=L\operatorname{core}(b,s_i)L^{-1}\), where the upper left of the core is \(-I_2\), its upper right is \(b\), and its last row is \((0,0,s_i)\). Multiplying its inverse by \(s_i\) replaces the upper left by \(-s_i I_2\) and the bottom right by 1. Let \(P_i=X_a^{-1}X_b\) use the adjacent endpoint potentials. Clearing its denominator gives the polynomial matrix \(T_i=s_iP_i\); reversing the sides gives \(V_i=s_iP_i^{-1}\).

For the adapted matrix on rod \(q\), substitute \(T_i,V_i\) into the forward and reverse products in (119), including the two exterior frame factors, to obtain a polynomial matrix \(H_q(y)\). Its common denominator is \(D(y)=\prod_i(y-Z_i)\). On multiplication by \(k-Z_i/2\), the adapted matrix tends to \(H_q(Z_i)/(2\prod_{j\ne i}(Z_i-Z_j))\). All other factors are nonzero on positive lengths. Independently, the singular forward factor can be replaced by
\[
\tfrac12 c_a[-u_a+(u_a c_b)u_b],\qquad c_a=L_a(b^+_a,1)^T,\quad u_a=e_3^TL_a^{-1}.
\]
Here \(c_b\) uses the lower potential at the corner. This follows by multiplying the cleared inverse at zero by the ordinary block at zero. The inverse transition uses the same expression with the sides exchanged. The other transitions are ordinary nonsingular matrices at the endpoint. Taking the last adapted diagonal gives the two residues at each of the four endpoints. This formula applies even when a residue is zero.

For \(q=H,D,E\) the lower twist or Ernst pair in the transposed convention is the last-row pair divided by the last diagonal. When the diagonal residue is nonzero the two lower limits vanish precisely when the two off-diagonal entries of the rank-one product vanish. Keeping the gauge reconstructed from the matrix distinct from the zero input to \(X_q\) is essential.

For the two charge equations, put \(R(y)=\prod_{q=H,D,E}(I+U_q/(y-Z_{q,+}))\), with \(U_q=L_q(-b_0,-b_1,\lambda_q)^T e_3^TL_q^{-1}\) and endpoints in their given order. Define
\[
 S=\sum_q U_q,\qquad T=\sum_q Z_{q,+}U_q+\sum_{q<r}U_qU_r.
\]
Then \(R=I+S/y+T/y^2+O(y^{-3})\), and \(R^{-1}=I-S/y+(S^2-T)/y^2+O(y^{-3})\). In zero-based indices the semi-infinite time Ernst quotients from \(Q=X_L^{-1}R X_R\) are
\[
 b_0^L=f_0^L-yR_{02}/R_{22},\qquad
 b_0^R=f_0^R-(y-Z_4)(R^{-1})_{01}/(R^{-1})_{11}.
\]
The denominators of the respective transfer quotients tend to 1. The constants cancel because the prescribed exterior potentials obey \(f_0^L=S_{02},\ f_0^R=-S_{01}\). Thus the limits of \(z b_0^L(z),z b_0^R(z)\) have the prescribed values \(-j_2/2,-j_1/2\) exactly when
\[
 T_{02}-S_{02}S_{22}=j_2,\qquad
 (S^2-T)_{01}-S_{01}S_{11}+Z_4S_{01}=j_1.
\]
No symmetry hypothesis is required to compute these off-shell charge equations in the mixed convention. Equality to the assigned angular momenta is imposed by the physical asymptotics.

The positive-length rational control is \(n=2,h=d=e=1,f_1^D=-1/2\), with both angular velocities, both spins, and all other finite potentials zero. Its residues are \((-1/3,-1/2,1/2,4,-1,1/2,-3/2,1/4)\), both charges and all six gauges vanish. A control with \(n=0,d=e=j_1=1\) and all other free inputs zero violates the right charge equation. The balanced four-rod ring tests each deletion with vanishing length and jumps. The merged pole must be canceled before taking limits there. [Charge checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_charge.py) · [Matrix controls](../scripts/five_rod_system.py)
