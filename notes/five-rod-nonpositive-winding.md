# No singly spinning joint balance at nonpositive winding

**Exact computation.** In the same-side order, suppose \(j_2=0\), \(d,e,h>0\), the matrix symmetry and finite gauges hold, and \(r_E^-,r_R^->0\). For every integer \(n\le0\), the two corners cannot both balance. The negative-winding certificate in fact applies to real \(n\le-1\). At \(n=0\) the second finite axis has direction \((-1,1)\). The balanced vacuum ring obtained by deleting that rod has only one corner. [Source equations](five-rod-system.md) · [Exact elimination](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_winding_elimination.py)

Put \(s=d+e,Y=h+d,Z=Y+e,x=f_1^D,t=f_1^E,u=d+nx\), and define \(a=\sqrt{d/(1+d)},b=\sqrt{s/(1+s)},z=t/e\). Thus \(0<a<b<1\). The two product identities give \(-2r_D^+=2r_E^-=1/a\) and \(-2r_E^+=2r_R^-=1/b\) under joint balance. The lower E spatial gauge and the right residue from the spatial block then give
\[
 u=aYz,\qquad e+u(1-z)+(n-1)ez=bZ .
\]
These equations allow both signs of \(j_1\), as the calculation never divides by angular momentum. [Corner products from the twelve symmetry equations](five-rod-joint-identity.md)

For the remaining entries set
\[
 P=nd+(n-1)e+(n^2-1)x+((n-1)^2-1)t,\quad
 K=j_1(f_0^D+f_0^E-h\omega_2),\quad q_Y=((d+1)P-K)/Y .
\]
Write \(q_Z=(eP+Yq_Y)/Z\). Directly from the E residues,
\[
 -de/a=u[(n-1)e(d+1)/Y+q_Y]+xY,\qquad
 es/b=[(n-1)e-u]q_Z+(e-x)Z.
\]
The other necessary equation is \(dhsG_D=0\), with \(G_D\) the lower spatial gauge of D. The function `d_gauge` in the script gives its polynomial in \(n,d,e,h,x,t,K\). The script starts by checking this equation and all four reduced gauge and residue formulas identically against the common-endpoint matrices in (106), (119), (143)–(147) of the 2020 paper.

**Negative winding.** Write \(n=-1-m\), \(m\ge0\). If \(z=0\) then \(u=0\) and \(x=-d/n>0\), whereas the inner residue requires \(-de/a=xY\). Thus \(z,u\ne0\). The two equations in the first display determine
\[
 Y= e[1-b+(n-1)z]/\Delta,\quad \Delta=b-az+az^2>0,\qquad
 x=(aYz-d)/n.
\]
Here \(\Delta=a(z-1/2)^2+b-a/4\). The inner residue determines \(q_Y\), hence \(K\) and \(q_Z\), without any other chart division. Substitute in \(dhsG_D\) and the outer E residue equation with \(d=a^2/(1-a^2),s=b^2/(1-b^2)\). After clearing the positive lengths and other nonzero chart denominators, the two numerators have main factors of degrees seven and four in \(z\). Besides factors of fixed sign there is one linear factor \(a(b+m+1)z-(m+2)b\) in the outer equation. If it vanished then \(z>1\) since \(b>a\) and \(m+2>b+m+1\). The numerator of \(Y\) would be negative. This discards the linear factor and leaves two polynomials with a common root.

Over \(\mathbb Z[a,b,m]\) their resultant in \(z\) has 16 distinct factors. To check signs, substitute \(b=v/(1+v), a=ub/ (1+u)\), where here \(u=a/(b-a)>0,v=b/(1-b)>0\) are substitution variables. For each factor the script clears the positive denominator and checks that all its nonzero coefficients have the same sign except for the single factor
\[
 (m+2)^2ab-(m+2)a+1>((m+2)a-1/2)^2+3/4>0.
\]
Every sign-certified factor retains at least one nonzero monomial at \(m=0\). The same test covers the canceled factors independent of \(z\). Thus the resultant cannot vanish, including when specializing its coefficients lowers one polynomial’s degree.

**Zero winding.** Now \(u=d\), so \(Y=d/(az)\) and \(z>0\). The D gauge is \(h^2[d(t+x)+tx]=0\), giving \(x=-dt/(d+t)\) with \(d+t>0\). Use the right residue equation \(s(1-z)=bZ\) in place of the solved D gauge. After substituting in this and the outer E residue, the main polynomial degrees are two and three. All eight distinct resultant factors have fixed strict sign under the same positive change of variables. This excludes both balances for positive lengths. On the zero-length boundary the coordinate \(z=t/e\), strict inequality \(a<b\) and the two separate corner residues cease to apply. The remaining ring has zero reduced gap at \(j_1=8/7,\omega_1=1/2,d=9/7\). [Ring deletion and collision checks](five-rod-collision.md)
