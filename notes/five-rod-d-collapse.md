# Inner gap at a finite D-collapse

**Exact computation and limit argument.** Consider a sequence in the signed, symmetric five-rod system of the 2020 paper, (106), (119), (143)–(147), with winding fixed and both spins allowed to vary. Suppose all parameters have finite limits, \(d=\lambda_D\to0\), both jumps \(f^D_\mu\to0\), and \(h=\lambda_H,e=\lambda_E\) have positive limits. A subscript zero denotes the limit. If
\[
 \kappa=1+(j_2 f_0^L)_0/h_0>0,
\]
then \(b_{DE}\to1\). This covers every singly spinning finite geometric D-collapse with these hypotheses. It also covers every such two-spin approach to the reference balanced black ring at winding one. [Corner product and spatial block](five-rod-joint-identity.md) · [Exact algebra](../scripts/five_rod_d_collapse.py)

Use row vectors \(D=(n,1),E=(n-1,1),R=(1,0)\), \(t=f_1^E\), \(Y=h+d\), \(\sigma=R+(t/e)E\), and the matrix \(M(y)\) defined in the corner product note. From the upper D residue and the inner product,
\[
 A=-2d r_D^+=DM(Y)\sigma^T>0,\qquad A(2r_E^-)=dP(d)\longrightarrow\kappa.
\]
The matrix expression for \(A\) is continuous in the parameters at the collapse. Set \(M_0=M(h_0)\) for the limiting data. The block determinant gives \(\det M_0=e_0\kappa\).

At any fixed spectral parameter away from the limiting poles, the D inverse transfer tends to the identity. The limiting spatial block \((I-c_E E/(y-h_0))M(y)\) is therefore symmetric, where \(c_E=(-t_0,e_0+(n-1)t_0)^T\). Its residue at \(h_0\) is \(-c_E E M_0\). Its upper-right entry minus its lower-left entry equals \(e_0 E M_0\sigma_0^T\), so \(E M_0\sigma_0^T=0\). If \(A_0=D M_0\sigma_0^T=0\), the independent rows \(D,E\) would annihilate \(M_0\sigma_0^T\). But \(M_0\) is invertible and \(\sigma_0\ne0\), since \(R,E\) are independent. Consequently \(A_0>0\). We obtain \(2r_E^-\to\kappa/A_0>0\), whereas \(-2r_D^+\sim A_0/d\). The definition of the relative gap now gives \(b_{DE}\to1\). The proof imposes no rate on the disappearing jumps or on either spin.

At the reference ring \(n=1\), \(h_0=3/7,e_0=9/7,j_1=8/7,\omega_1=1/2\) and \(j_2=t_0=0\). Here \(A_0=3\), \(2r_E^-\to1/3\), and the right residue and the outer product give \(b_{ER}\to0\). At the winding-two static control \(h_0=e_0=1,t_0=-1/3\) the corresponding values are \(1/3,3,7/11\). The right contraction has a continuous limit at both controls because its denominators involve \(e,d+e,h+d+e\). When E disappears at winding zero, the balanced ring instead lies at \(e_0=0\). The five-rod theorem requires \(e_0>0\), and the remaining four-rod corner is exactly balanced at the ring. When both rods and the horizon shrink together, \(h_0=e_0=0\) and the relative gaps can tend to zero. [Four single-rod controls](five-rod-collision.md) · [Extremal families](five-rod-extremal-surfaces.md)
