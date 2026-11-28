# Reconstructing a one-sided ring at arbitrary rod count

**Hand derivation.** Give the primitive one-sided index-zero list the orientation \(L,H,A_1,\ldots,A_k,R\), \(v_1=v_k=L=(0,1)\), using \(R=(1,0)\) as complement at these two ends. Interior vectors and complementary generators can be any admissible integer frames. On the chart \(j_2\omega_1\ne0\), the normalized horizon and axis lengths, \(\gamma=j_2 f_0^L\), the \(k-1\) spatial jumps \(f_1^{A_2},\ldots,f_1^{A_k}\), the ordinary incoming/outgoing residue magnitudes and the signs of \(j_2,\omega_1\) determine *all* native boundary data. At full balance the ordinary magnitudes are functions of the lengths and \(\gamma\). Thus the necessary system for any fixed list can be evaluated in \(2k+1\) real variables and two signs. Other native equations and the full signatures can be checked after reconstruction. The pressure and balance statements assume primitive axes with unit determinant at every ordinary junction, as required by smoothness.

Write \(\ell_i=\lambda_{A_i}\), \(s_i=\sum_{j\le i}\ell_j\), \(x_i=h+s_i\), \(S=s_k,Z=x_k\). Let \(B_i\) be the inverse of the two-row lattice frame (complement, generator \(v_i\)), and \(c_i=B_i(-f_1^{A_i},\ell_i)^T\). The spatial transfer collected on axis \(i\) is \(K_i(y)=I+c_i v_i/(y-x_i)\), in doubled spectral coordinate. Define two dimensionless angular readings at every ordinary node by
\[
 g_i=v_i K_{i+1}(x_i)\cdots K_k(x_i)L^T,\qquad
 n_1=1,\qquad n_i=\frac{v_1 K_2(x_i)\cdots K_{i-1}(x_i)c_i}{x_i-x_1}\quad(i>1).
\]
All products use the displayed physical ordering. None uses \(c_1\). The mixed upper reading of \(L\) with the native axis \(A_i\) at \(x_i\), after removing the common upper minus sign, is \(g_i\). Indeed the pivot row times its inverse final frame pole gives \(v_i\) and all suffix spatial transfers are the matrices \(K_j\). The right exterior factor takes \(L^T\) to \(-L^T\). For the projection of \(A_1\) relative to the upper pivot on \(A_i\), the first inverse row contributes \(v_1/(x_i-x_1)\), and the last lower frame applied to its upper potential column has spatial part \(c_i\). This gives \(n_i\), including at a vanishing mixed reading. The mixed upper mass of \(L,A_1\) is \(m_i=g_i n_i\). [Collected transfers and pole convention](general-corner-products.md) · [Two exterior pairings at the pole](ring-exterior-duality.md)

Let \(p_i,l_i\) be the outgoing and incoming doubled magnitudes. The upper pivot is \(p_i\), \(p_i l_i=P_i=1+1/s_i+\gamma/(s_i x_i)\). Consequently the left ordinary angular weight is \(g_i^2/p_i\), and the lower shifted-right weight is \(u_i=n_i^2/l_i\) by the exterior cofactor. Put
\[
 T=1-\sum_i g_i^2/p_i,\quad w=1-\sum_i u_i,\quad
 j_1\omega_1=w(1-h-\gamma)+\sum_i x_i(m_i-u_i).
\]
Recover \(\omega_1\) and \(j_2\) with their supplied signs from \(\omega_1^2=w\), \(j_2^2=T\gamma(h+\gamma)\). The time normalization now gives \(\omega_2=(1-h-j_1\omega_1)/j_2\); the outer projections give \(\beta=\gamma/j_2,\ \alpha=(1-m_k/l_k)/\omega_1\). These are the [native interpolation and first-moment identities](ring-exterior-interpolation.md).

Finally put \(D(y)=y(y+1-h)+\gamma\). The two native total jump readings give
\[
 f_1^{A_1}=\frac{\alpha D(Z)-j_1 Z}{j_2}-j_2\omega_1-j_1\omega_2+
       \sum_{i\ge2}[(c_i)_2(v_i)_1+(c_i)_1(v_i)_2].
\]
Here \(f_1^R-f_1^L=(\alpha D(Z)-j_1 Z)/j_2\), and the first-axis column is now \(c_1=(-f_1^{A_1},\ell_1)^T\). Starting with \(W_k(y)=(\alpha(y+1+S)-j_1,j_2)\), recover every time jump backwards. At each lower endpoint \(x_{i-1}\) (\(x_0=h\)) set
\[
 f_0^{A_i}=\frac{W_i(x_{i-1})c_i}{D(x_{i-1})},\qquad
 W_{i-1}(y)=W_i(y)+\frac{D(y)f_0^{A_i}-W_i(y)c_i}{y-x_{i-1}}v_i .
\]
The denominator \(D(x_{i-1})>0\), including \(D(h)=h+\gamma\). These equations are the inverse of the affine time-row recurrence, since \(K_i^{-1}=I-c_i v_i/(y-x_{i-1})\). The numerator polynomial vanishes at the lower endpoint, so each \(W_{i-1}\) is affine. At full balance use \(p_i=l_i=\sqrt{P_i}\). The genuine two-spin four-rod family satisfies this recovery; its singly spinning endpoint is covered independently by the native one-spin theorem. [Time recurrence](ring-two-spin-time-recurrence.md) · [Full native rebuilds at four, six and seven rods](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_one_sided_reconstruction.py)
