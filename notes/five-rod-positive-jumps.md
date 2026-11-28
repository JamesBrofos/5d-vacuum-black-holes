# Necessary jump signs for positive winding on the single-spin slice

**Exact computation.** Let \(n\ge2\) be real and \(j_2=0\) in the same-side five-rod system. Assume positive rod lengths, full spectral symmetry, the finite spatial gauges and the signs \(r_D^-,r_E^-,r_R^->0\). If both corners balance, then
\[
  0<(n-1)f_1^E<d,\qquad -d/n<f_1^D<0.
\]
On this putative jointly balanced locus the left axis residue has the short formula \(2r_L^+=a z^2+b-1\), where \(z=f_1^E/e\), \(a=\sqrt{d/(1+d)}\) and \(b=\sqrt{(d+e)/(1+d+e)}\). Thus the usual endpoint condition \(r_L^+<0\) further requires \(az^2<1-b\). The finite spatial gauges and endpoint residues here are those of the common-endpoint matrices in Lucietti and Tomlinson (2020), (106), (119), (143)–(147), with the endpoint and corner conventions of the 2021 paper, (19) and (36). [Five-rod matrices](five-rod-system.md) · [Exact polynomial checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_positive_jumps.py)

Write \(s=d+e,Y=h+d,Z=Y+e,x=f_1^D,t=f_1^E,u=d+nx\). The [corner products](five-rod-joint-identity.md) give \(2r_E^-=1/a\) and \(2r_R^-=1/b\) on joint balance. The lower \(E\) gauge and the outer residue then give
\[
 u=aYz,\qquad e+u(1-z)+(n-1)ez=bZ.
\]
Since \(0<a<b<1\), the denominator \(\Delta=b-az+az^2=a(z-1/2)^2+b-a/4\) is positive. In particular,
\[
 Y=e[1-b+(n-1)z]/\Delta .
\]
Set \(P=nd+(n-1)e+(n^2-1)x+n(n-2)t\), \(K=j_1(f_0^D+f_0^E-h\omega_2)\), \(q_Y=((d+1)P-K)/Y\), and \(q_Z=((s+1)P-K)/Z\). The inner \(E\) residue and the definitions give
\[
 -de/a=u[(n-1)e(d+1)/Y+q_Y]+xY,\qquad Zq_Z=eP+Yq_Y.
\]
The spatial skew at the outer corner requires
\[
 bq_Z+x(1-z)+t=0 .
\]
Indeed, in the notation of the [spatial projection](five-rod-joint-identity.md) the off-diagonal skew of the spatial block at \(Z\) is \(\nu_1q_Z+\nu_2Z\). Its coefficients are \(s\nu_1=e+u(1-z)+(n-1)t=bZ\) and \(s\nu_2=x(1-z)+t\). This equation holds also on \(u=(n-1)e\), where recovering it from the outer \(E\) residue would lose information.

If \(z=0\), then \(u=0,x=-d/n\), and the inner residue requires \(Y=ne/a\). The outer residue gives \(Y=e(1-b)/b\), contradicting \(n/a>(1-b)/b\). If \(z<0\), positivity of \(Y\) requires \(-(1-b)/(n-1)<z<0\). Set \(m=n-2\). Substitute the quantities \(d=a^2/(1-a^2)\), \(s=b^2/(1-b^2)\), \(t=ez\), and the displayed \(Y,u\) into the three equations for \(q_Y,q_Z\) and the outer skew. The inner residue determines \(q_Y\) since \(u\ne0\). The reduced numerator of the remaining outer skew is, up to a constant sign, \(bQ(a,b,z,m)\) with \(Q\) of respective degrees \(3,3,4,3\). Its denominator is, up to sign,
\[
 (m+2)z(b^2-1)(a^2-1)[az^2-az+(m+1)z+1].
\]
The last factor equals \(Z\Delta/e>0\). The script defines \(Q\) by exact factorization with these conventions.

Write \(v=b/(1-b)>0\), \(w=a/(b-a)>0\) and choose \(p>0\) by \(-z=(1-b)p/[(n-1)(1+p)]\). Substitute \(b=v/(1+v)\), \(a=wv/[(1+w)(1+v)]\) and this expression for \(z\) into \(Q\). Clearing the positive denominators gives 811 nonzero integer coefficients, all positive, from 1 to 6757. Terms independent of \(m\) occur, so the endpoint \(n=2\) is included. This excludes \(z<0\).

It follows that \(t>0,u>0\). Put \(L=dt+(d+t)x\). Direct contraction of the original lower \(D\) residue and spatial gauge \(G_D\) gives
\[
 2hLr_D^-+dn(d+e)=h(d+t)G_D.
\]
Thus \(L<0\), forcing \(x<0\), while \(u>0\) gives \(x>-d/n\). Also
\[
 0>nL=(d+t)u+d[(n-1)t-d],
\]
giving the upper bound on \(t\). Finally \(2YZr_L^+=nL+h[n(t+x)-t-Y]\) follows from the first endpoint matrix. Substitution of the two joint-balance equations for \(u\) and \(bZ\) gives the stated left residue.

At \(n=0\) the D-gauge identity sets \(L=0\) for positive \(r_D^-\), and the positive-winding change of variables for the negative \(z\) interval does not apply. The four-rod balanced ring obtained at \(n=0,e=0\) has \(a=b\) and no coordinate \(t/e\). [Zero-winding control](five-rod-nonpositive-winding.md)
