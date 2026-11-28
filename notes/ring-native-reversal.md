# Reversing the normalized native diagram

Set \(y'=Z-y\), with \(Z\) the uppermost original node, and let \(S\) fix the time coordinate and interchange the two angular coordinates. Reverse and exchange the two finite-axis lists. On each finite axis with basis \(B\), inverse \(V\), and canonical lower gauge zero, use \(B'=SB\), \(V'=VS\), with original length and original upper gauge \((f_0,f_1)\). On the horizon simultaneously swap the two angular momenta and the two angular velocities. Its first two local coordinates are permuted by a separate local permutation \(U\) fixing its third coordinate, so \(B'=SBU\) and \(V'=UVS\). The horizon length and all finite lengths are preserved. The transformed total jump satisfies \(J'=SJS\) because each forward jump is conjugated by \(S\), with the order reversed inside the sum. Therefore the reflected left exterior uses minus the original right lower gauge, and the reflected right exterior uses minus the original left upper gauge. These sign changes come from the original exterior normalization.

The following calculation works at the nodes as well as away from them. For a finite rod in its original frame let
\[
 K=\begin{pmatrix}1&0&-f_0\\0&1&-f_1\\0&0&-1\end{pmatrix},
 \qquad H_a=B K V .
\]
Use the horizon upper gauges \((j_1,j_2)\) on the horizon and put \(f_0=f_1=0\) in this expression on both semi-infinite axes. Then \(H_a^2=I\) and the last native row obeys \(v_a H_a=-v_a\). At corresponding endpoints the mirrored block and its cleared adjugate are
\[
   X'_a= S X_a H_a S,qquad {\rm adj}'_a=-S H_a {\rm adj}_a S .
\]
Indeed \({\rm core}(f-b,-u)={\rm core}(b,u)K\), with \(b=0\) or \(f\) on finite rods, and \({\rm adjCore}(f-b,-u)=-K\,{\rm adjCore}(b,u)\). Permuting the local coordinates on the horizon cancels in these matrix identities. At an old corner \(a|b\), the mirrored forward factor thus equals \(-S H_b\,({\rm old\ backward})\,H_a S\); the mirrored backward factor similarly uses the old forward one. Along a path the involutions telescope. The factor for a path of \(n\) junctions is \((-1)^n\).

At any rod the two cleared native axial rows of its prefix and suffix are therefore exchanged up to their path signs, a sign from \(v_aH_a=-v_a\), and the exterior right factors. For the old exteriors \(H_L=\mathrm{diag}(1,1,-1)\), \(H_R=\mathrm{diag}(1,-1,1)\). The central contraction obeys \(H_R S(-C)S H_L=-C\), where \(C=\mathrm{diag}(-1,1,-1)\). This gives \(N'_{22}=(-1)^N N_{22}\) at reflected arguments, for \(N\) total junctions, at either side of every corner. It also covers a zero-length path because its native end row is a minus eigenvector of its own involution. The product of the other \(N-1\) node differences changes by \((-1)^{N-1}\), so each reflected upper residue is the negative of the corresponding old lower residue, and vice versa. The balance equations and strict endpoint signatures transfer accordingly, with the two horizon endpoints interchanged.

For global symmetry, the full reflected forward product is \((-1)^N S H_R\,G\,H_L S\), where \(G\) is the old cleared backward product. Away from the nodes \(G C\) is symmetric, by inversion of the symmetric forward spectral matrix and the forward/backward cancellation. The identity extends to all nodes by continuity of the cleared product. Writing \(A=C S H_R\), one has \(C A^T=H_L S\); hence the reflected spectral matrix is \((-1)^N A(G C)A^T\) and is symmetric everywhere. The lattice periods swap coordinates, which changes the sign of their determinant. Reversing the adjacent labels changes it again. Primitive periods and absolute corner determinants one survive. This identifies the two one-sided charts directly for signed and balanced native data.

The checker uses the original matrices on and off the signed equations, including the single- and two-spin four-rod rings and mixed frame choices on both sides. [Exact reversal checks](../scripts/ring_native_reversal.py)
