# Reconstructing the returning six-rod diagram from its exterior masses

In the one-sided order \(L,H,A=L,D=(1,1),E=L,R\), take complementary generators \(R,L,R\) on \(A,D,E\). Let \(h,d,b,e\) be the four positive finite lengths, \(s=d+b, S=s+e, Y=h+s, Z=h+S\), \(\gamma=j_2 f_0^L\), \(z=f_1^E/e,\ t=f_1^D/b\). Write \(p_i,l_i>0\) for the outgoing and incoming ordinary residue magnitudes, with doubled coordinate \(y\). At each ordinary node \(x_i\), put \(u_i=\operatorname{Res}M_{V,V}\), \(m_i=\operatorname{Res}M_{R,V}\), \(V=R+\omega_1 t_R\). Assume both momenta nonzero and \(z\omega_1\ne0\); full balance implies these last two nonvanishings at this winding.

Put \(A_*= [e-b(1-z)t]/(b+e)\), \(B_*=1+zt-A_*\). The native spatial mixed upper readings, expressed at the three ordinary poles in order, are \((m_i)=(B_*,-zt,A_*)\). The squared left angular amplitudes and right shifted amplitudes are
\[
 (c_i^2)=(B_*^2/p_1,z^2/p_2,1/p_3),\qquad
 (u_i)=(1/l_1,t^2/l_2,A_*^2/l_3).
\]
The first follows by using the outgoing finite axis as pivot at each pole. For the second, the first incoming \(D,V\) mixed residue is one, the middle equality follows from \(t=-l_2(\delta z+\omega_1f_0^E)\), and the last from \(A_*=l_3\delta\). Here \(\delta=1-\omega_1\alpha\) and \(\alpha=-f_0^R\). [Transported spatial rows](ring-six-second-spin.md) · [Exterior duality](ring-exterior-duality.md)

In particular \(T=1-\sum c_i^2=\ell H_+\), \(w=1-\sum u_i=\omega_1^2\), and
\[
 j_2^2=T\gamma(h+\gamma),\qquad
 j_1\omega_1=w(1-h-\gamma)+\sum x_i(m_i-u_i).
\]
Choose the signs of \(j_2,\omega_1\). The mass normalization fixes \(\omega_2=(1-h-j_1\omega_1)/j_2\); also \(\beta=\gamma/j_2\), \(\delta=A_*/l_3\), and \(\alpha=(1-\delta)/\omega_1\). The three time jumps are then fixed:
\[
 f_0^E=(-t/l_2-\delta z)/\omega_1,\qquad
 f_0^D=\omega_1-\alpha,\qquad f_0^A=\omega_2-\beta-f_0^D-f_0^E .
\]
The last two follow by reading the spatial directions in the first row of the total jump. Finally the affine time recurrence gives
\[
  f_1^R-f_1^L=\{\alpha[Z(1+S)+\gamma]-j_1 Z\}/j_2 .
\]
The spatial entries of the original jump sum give \(f_1^R-f_1^L=j_2\omega_1+j_1\omega_2+f_1^A-b+f_1^E\). This recovers \(f_1^A\), hence every parameter of the original diagram. The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_returning_reconstruction.py) recovers thirteen parameters on three sign-certified rotating native solutions without imposing balance.

At full balance, both magnitudes at each node are fixed by the pressure: \(p_i=l_i=\sqrt{1+1/s_i+\gamma/(x_i s_i)}\), \(s_i=x_i-h\). Thus any fully balanced solution is reconstructed from the seven real numbers \((h,d,b,e,\gamma,z,t)\) and the spin signs. The native matrix equations still have to be tested on the reconstruction. A sign reversal of both asymptotic angular coordinates allows one to take \(\omega_1>0\) and to test both signs of \(j_2\). The reflected slope \(-1\) is obtained by reversing one angular coordinate with the corresponding rod orientations. The genuine four-rod ring has a single finite axis and supplies no middle spatial jump \(t\).
