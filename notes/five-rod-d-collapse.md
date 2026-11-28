# Inner gap at a finite D-collapse

**Exact computation and limit argument.** Consider a sequence in the signed, symmetric five-rod system of the 2020 paper, (106), (119), (143)–(147), with winding fixed and both spins allowed to vary. Suppose all parameters have finite limits, \(d=\lambda_D\to0\), both jumps \(f^D_\mu\to0\), and \(h=\lambda_H,e=\lambda_E\) have positive limits. A subscript zero denotes the limit. If
\[
 \kappa=1+(j_2 f_0^L)_0/h_0>0,
\]
then \(b_{DE}\to1\). This covers every singly spinning finite geometric D-collapse with these hypotheses. It also covers every such two-spin approach to the reference balanced black ring at winding one. [Corner product and spatial block](five-rod-joint-identity.md) · [Exact algebra](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_d_collapse.py)

Use row vectors \(D=(n,1),E=(n-1,1),R=(1,0)\), \(t=f_1^E\), \(Y=h+d\), \(\sigma=R+(t/e)E\), and the matrix \(M(y)\) defined in the corner product note. From the upper D residue and the inner product,
\[
 A=-2d r_D^+=DM(Y)\sigma^T>0,\qquad A(2r_E^-)=dP(d)\longrightarrow\kappa.
\]
The matrix expression for \(A\) is continuous in the parameters at the collapse. Set \(M_0=M(h_0)\) for the limiting data. The block determinant gives \(\det M_0=e_0\kappa\).

At any fixed spectral parameter away from the limiting poles, the D inverse transfer tends to the identity. The limiting spatial block \((I-c_E E/(y-h_0))M(y)\) is therefore symmetric, where \(c_E=(-t_0,e_0+(n-1)t_0)^T\). Its residue at \(h_0\) is \(-c_E E M_0\). Its upper-right entry minus its lower-left entry equals \(e_0 E M_0\sigma_0^T\), so \(E M_0\sigma_0^T=0\). If \(A_0=D M_0\sigma_0^T=0\), the independent rows \(D,E\) would annihilate \(M_0\sigma_0^T\). But \(M_0\) is invertible and \(\sigma_0\ne0\), since \(R,E\) are independent. Consequently \(A_0>0\). We obtain \(2r_E^-\to\kappa/A_0>0\), whereas \(-2r_D^+\sim A_0/d\). The definition of the relative gap now gives \(b_{DE}\to1\). The proof imposes no rate on the disappearing jumps or on either spin.

At the reference ring \(n=1\), \(h_0=3/7,e_0=9/7,j_1=8/7,\omega_1=1/2\) and \(j_2=t_0=0\). Here \(A_0=3\), \(2r_E^-\to1/3\), and the right residue and the outer product give \(b_{ER}\to0\). At the winding-two static control \(h_0=e_0=1,t_0=-1/3\) the corresponding values are \(1/3,3,7/11\). The right contraction has a continuous limit at both controls because its denominators involve \(e,d+e,h+d+e\). When E disappears at winding zero, the balanced ring instead lies at \(e_0=0\). The five-rod theorem requires \(e_0>0\), and the remaining four-rod corner is exactly balanced at the ring. When both rods and the horizon shrink together, \(h_0=e_0=0\) and the relative gaps can tend to zero. [Four single-rod controls](five-rod-collision.md) · [Extremal families](five-rod-extremal-surfaces.md)

## All admissible finite four-rod limits

**Exact computation and limit argument.** Suppose a signed, spectrally symmetric five-rod sequence with one finite rod collapsing has a nondegenerate limiting four-rod solution of (25)–(28) with the strict axis signs (19), positive horizon length and positive surviving axis length. The disappearing rod's two jumps vanish and all ten parameters converge. For every winding the larger absolute relative five-rod gap stays bounded away from zero along this sequence. At an E-collapse its limiting inferior is at least \(3/5\). At a D-collapse with \(n=1\) the inner gap tends to one. In other D-collapses the outer gap tends to the nonzero reduced four-rod gap. [Four-rod nonexistence](statement.md) · [Exact cofactor and reduced endpoint checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_finite_boundaries.py)

First write \(m\) for the reduced winding, \(s>0\) for its finite length, \(V=(m,1)\) for its axis and \(t\) for its spatial jump. Set \(\sigma=R+(t/s)V\), \(Z=h+s\), and use columns \(p=p(Z), q=M(Z)(0,1)^T\) as in the corner product note. At \(Z\) the spatial symmetric block equals \((1,-m)^T\sigma M(Z)\), with the first column zero. Symmetry gives \(\sigma q=0\). The two endpoint contractions are \(-2r_V^+=Vq/s\) and \(2r_R^-=\sigma p\). Since \(\det(\sigma;V)=1\) and \(\det[p,q]=sP(s)\), their product is \(P(s)>0\). This applies to the reduced system of an E-collapse, so positivity of the limiting product in the \(3/5\) theorem follows from the reduced strict signs alone. [Finite E-collapse argument](five-rod-joint-identity.md)

For a D-collapse the outer corner is separated from the two merging endpoints. Regularizing its two diagonal entries commutes with deleting D, because the D transfer tends to the identity at that endpoint. Thus its relative gap converges to the reduced relative gap. If \(m=n-1\ne0\), the four-rod theorem gives \(C>0\). The reduced adjacent residues have strict opposite signs, so their relative gap is nonzero.

It remains to rule out \(\kappa=0\) at \(m=0\). Write \(w=\omega_1,j=j_1,k=j_2,g=f_0^V,t=f_1^V,B=\omega_2-g,q=1-wj\) and \(x=s/D>0\) with \(D=2hsr_V^->0\) from (28). Let \(K=h+kB=q-kg\). Equation (27) reads \(g=xk(1-w^2), t=-sxkw\), and (26) reads \(j=w(1+s-kB), k=-g+qB-tw\). Set \(p=q+xk^2w^2\). Substitution in the two charges and (28) gives
\[
 pB=k(1+xq),\qquad D=q^2-xqk^2-k^2w^2+xk^3w^2B,\qquad
 Dp=(q^2-k^2w^2)K .
\]
The script checks each equality by polynomial cofactors in the equations and also checks \(p-K=xk^2\). If \(K=0\), then \(Dp=0\) implies \(p=0\), hence \(k=0\), \(q=0\) and \(h=q-k\omega_2=0\), contrary to the positive horizon length. Thus \(K\ne0\). Along the original five-rod sequence, the signed inner product makes \(dP(d)>0\), so \(\kappa=K/h\ge0\). We conclude \(\kappa>0\), and the preceding D-collapse argument applies, including when the limiting ring has two spins. At the reference balanced ring itself \(K=3/7\) and the surviving four-rod gap is zero.
