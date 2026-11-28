# Exterior duality at every ordinary corner of a one-sided ring

Let the signed one-sided index-zero diagram be \(L,H,A_1,\ldots,A_k,R\), with \(v_{A_1}=L=(0,1)\) after orientation, \(v_R=(1,0)\) and horizon \((0,h)\). Both angular momenta may be nonzero. Denote by \(F\) the full, symmetric left exterior spectral form in the fixed \((t,R,L)\) order. At any non-node, the right form in this same order is \(F_R=C_0 F^{-1} C_0\), where \(C_0=\mathrm{diag}(-1,1,-1)\) and \(\det F=-1\). These equations follow directly from the inverse forward and reverse products and symmetry of \(C_0Q\). Define \(a=t+\omega_1R\) in the left reference and \(V=R+\omega_1 t_R\) in the right reference. Put \(P=F(t,t)=1+1/(y-h)+j_2 f_0^L/[y(y-h)]\), and use the native mixed functions \(M_{ij}\).

The native transported row of the first finite axis in the left reference is exactly
\[
 A_1(y)=F(t,a)L-F(t,L)a .
\]
Indeed \((y-h)A_1=yL+j_2 H\), with \(yH=(-1,-\omega_1,f_0^L+\omega_1 f_1^L+y\omega_2)\). The first column of \(F\), obtained by cancelling time columns of all axial factors, is
\[
  (P,(-j_1 y+f_1^L j_2)/[y(y-h)],j_2/[y(y-h)])^T .
\]
Use \(1-h=j_1\omega_1+j_2\omega_2\) to obtain the row identity. Under left transport, native self- and mixed pairings are contractions with \(F\) at every non-node.

For any symmetric invertible three-dimensional matrix the mixed two-by-two determinant for ordered pairs \((p,q),(u,v)\) equals \((p\times q)^T\operatorname{adj}(F)(u\times v)\). Here \(t\times L=-C_0 R\), \(a\times L=-C_0 V\). The three-row determinant on \((t,a,L)\) is \(-\omega_1^2\), including \(\omega_1=0\). Thus
\[
 \begin{aligned}
 P M_{LL} &= F(t,L)^2 - M_{RR},\\
 M_{L,A_1} &= -M_{R,V},\\
 M_{A_1,A_1} &= \omega_1^2-P M_{V,V}.
 \end{aligned}
\]
The last identity follows by expanding the three-row determinant along its time row. At each ordinary coordinate \(x_i=h+s_i\), let \(c_i,d_i\) be the signed upper square-root amplitudes of \(L,A_1\), and \(R_i,V_i\) the lower amplitudes of \(R,V\). The mutually consistent products are
\[
         P(s_i)c_i^2=R_i^2,\qquad
         c_i d_i=R_i V_i,\qquad d_i^2=P(s_i) V_i^2.
\]
They hold even when one amplitude vanishes. In these residue formulas the pressure argument is a finite length: \(P(s_i)=F(t,t)(h+s_i)\). The published four-rod ring satisfies the equalities with one term, for arbitrary signs of both spins.

In the one-sided six-rod returning winding \(L,H,L,(1,a),E=L,R\) use canonical complements \(R,L,R\). At the final two corners \(Y,Z\) take the signed lower pivots on \(E,R\), of squared lengths \(r,u\). Put \(z=f_1^E/e,\ \alpha=-f_0^R,\ \delta=1-\omega_1\alpha\). The two mixed upper masses from the native angular suffix are \(-z f_1^D/b\) and \([e-(a-z)f_1^D]/(b+e)\). On the right these same quantities are \(rz(\delta z+\omega_1 f_0^E)\) at \(Y\) and \(u\delta\) at \(Z\). In particular
\[
    z\,[f_1^D/b+r(\delta z+\omega_1 f_0^E)]=0,\qquad
    u\delta=(e-(a-z)f_1^D)/(b+e).
\]
The identities compare both spins directly, before any balance is imposed. A sign or exclusion at full balance needs additional inequalities.

Independent review rederived the three cofactor identities with both spins and checked their signs on the two terminal lower columns. The [original-matrix checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_exterior_duality.py) evaluates them as spectral identities on rational controls and encloses the comparisons on three interval-certified rotating six-rod solutions.
