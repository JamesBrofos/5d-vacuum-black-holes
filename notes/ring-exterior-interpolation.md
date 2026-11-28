# Interpolating one right exterior pairing at the two horizon endpoints

Consider a signed one-sided index-zero diagram \(L,H,A_1,\dots,A_k,R\) with \(v_{A_1}=L\) after orienting the generator. Use \((0,h)\) for the horizon, \(x_i=h+s_i\) for the ordinary coordinates and \(\gamma=j_2 f_0^L\). Let \(V=R+\omega_1t_R\) in the right reference. At each ordinary pole let \(u_i\) and \(m_i\) be the lower residues of the pairings \(M_{V,V}\) and \(M_{R,V}\), respectively. The lower pole is a positive square, so \(u_i\ge0\). All lengths and both spins may vary. Define \(\ell=-2r_L^+,\ H_-=-2r_H^-,\ H_+=2r_H^+,\ R_-=2r_{A_1}^-\).

The horizon poles of the \(V\) row vanish. At zero the lower directional reading of \(R\) cancels \(\omega_1t_R\); the pole at \(h\) vanishes by the [cofactor identity](ring-exterior-duality.md) for \(M_{A_1,A_1}\). Equivalently, that identity gives \(M_{V,V}=(\omega_1^2-M_{A_1,A_1})/P\) with \(P=1+1/(y-h)+\gamma/[y(y-h)]\). For \(\gamma>0\), its simple poles at both endpoints cancel those of the numerator. The constant at infinity is \(\omega_1^2\) in these conventions. Its ordinary residues therefore give
\[
   M_{V,V}(y)=\omega_1^2+\sum_i\frac{u_i}{y-x_i}.
\]
The coefficient of \(1/y\) in the angular and time Gram matrix gives \(\sum u_i=1-\omega_1^2\), \(\sum m_i=1\). Put
\[
     a=\sum_i(1+1/x_i)u_i-1,\qquad b=\sum_i(1+1/s_i)u_i-1 .
\]
Evaluating the quotient at zero and \(h\) gives \(a=\ell H_-\) for both spins, and \(b=H_+R_-\). At zero the residue of \(M_{A_1,A_1}\) is \(-H_-j_2^2/h^2\), and \(j_2^2=h\ell\gamma\). At \(h\) that residue is \(R_-\), while \(H_+=h/(h+\gamma)\). Hence at full balance, with \(T=\ell H_+=H_-R_-\), there is an interpolation constraint \(ab=T^2\). Since \(b-a=h\sum u_i/(x_i s_i)>0\) whenever any \(u_i>0\), this also gives \(H_-<H_+\) at full balance. The premises for a nonzero ordinary weight hold because \(\sum m_i=1\) and each ordinary pole is a positive square. This constraint also holds when only the total conical product is one.

There is a separate first-moment equation that does not require balance:
\[
  j_1\omega_1=\omega_1^2(1-h-\gamma)+\sum_i x_i(m_i-u_i).
\]
Expand \(M_{R,V}-M_{V,V}=-\omega_1M_{t_R,R}-\omega_1^2 M_{t_R,t_R}\). At the horizon endpoints \(M_{t_R,V}\) has zero residue by the same projected-pole cancellation. The right exterior time/axis first moment is \(-j_1\); the right time first moment is \(1-h-\gamma\), by the two native time moments. The displayed identity follows with exactly these signs. The [exact and interval checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_exterior_interpolation.py) evaluates the identities at all four spin signs of a two-spin ring, the singly spinning balanced ring, and three signed rotating six-rod controls. Independent review checked both endpoint expansions, including the vanishing-spin cases.

For the last step at \(\gamma=0\), the native time skew gives \(j_2=\beta=0\) and \(H_+=1\). Then \(P=1+1/(y-h)\), \(F(t,L)=0\), and \(A_1=yL/(y-h)\). At zero the two expressions for the residue of \(M_{RR}=-P M_{LL}\) give \(\ell P(0)=-\omega_1^2/H_-\). For \(h<1\), evaluating the cofactor identity for \(M_{A_1,A_1}\) gives \(a=-\omega_1^2/P(0)=\ell H_-\). For \(h=1\), the same residue forces \(\omega_1=0\), the mass sum gives \(H_-=1\), and \(M_{V,V}=-P M_{LL}\) has value \(-\ell\) at zero.

## Two spatial endpoint moments

Let \(c_i\) be the ordinary upper amplitude on the left exterior spatial row, with the negative pole sign removed. Its self-pairing has residues \(-\ell,\ell-T\) at \(0,h\), residues \(-c_i^2\) at the ordinary nodes, and zero constant at infinity. Here \(T=\ell H_+\) at any balance state. The first cofactor relation is \(M_{RR}=F(t,L)^2-P M_{LL}\). Its endpoint residues are
\[
  \ell-T/h+(\gamma/h)\sum_i c_i^2/x_i,\qquad
  T(1-\gamma)/h-(1+\gamma/h)\sum_i c_i^2/s_i .
\]
The right exterior row \(V\) annihilates both horizon poles. The right time pivots thus identify these residues with \(-\omega_1^2/H_-\) and \(\omega_1^2j_2^2/(h^2R_-)\). In particular
\[
 \gamma\sum_i c_i^2/x_i=T-h\ell-h\omega_1^2/H_-,\qquad
 (h+\gamma)\sum_i c_i^2/s_i=T-\gamma T-\omega_1^2j_2^2/(hR_-).
\]
Positive horizon length suffices in both expansions. They apply at arbitrary conical defects. Independent review and the matrix checker confirm the two signs and both endpoint factors.
