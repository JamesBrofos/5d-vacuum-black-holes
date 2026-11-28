# No singly spinning joint balance at positive winding

**Exact computation.** For every real \(n\ge2\), suppose the same-side five-rod system has \(j_2=0\), positive lengths \(h,d,e\), finite spatial gauge matching, full spectral symmetry and \(r_D^-,r_E^-,r_R^->0\). The two corners cannot both balance. Together with the winding-one and nonpositive-winding proofs, this covers every integer winding on the \(j_2=0\) slice. The matrix and residue conventions are those of Lucietti and Tomlinson (2020), (106), (119), (143)–(147), and the 2021 paper, (19) and (36). [Jump signs and original matrix entries](five-rod-positive-jumps.md) · [Winding one](five-rod-singly-spinning.md) · [Nonpositive winding](five-rod-nonpositive-winding.md)

Assume both corners balance. Use \(x=f_1^D,t=f_1^E,z=t/e,a=\sqrt{d/(1+d)},b=\sqrt{(d+e)/(1+d+e)}\) and \(u=d+nx\). The jump-sign result forces \(z>0\), \(0<u<d\) and \(L=dt+(d+t)x<0\). Normalize all lengths and spatial potentials by \(d\), putting
\[
 H=(h+d)/d,\quad U=u/d,\quad k=t/d,\quad E=e/d=k/z,\quad X=x/d=(U-1)/n,\quad m=n-1 .
\]
In particular \(H>1\) and \(0<U<1\). The joint lower \(E\) gauge and the right residue give
\[
 a=U/(Hz),\qquad b=[E+U(1-z)+mk]/(H+E).
\]
Write \(P_*=n+mE+(n^2-1)X+n(n-2)k\) and \(q=q_Y/d,\ Q=q_Z/d\), with \(q_Y,q_Z\) as in the jump-sign note. The inner residue, the interpolation of the two endpoint values and the outer spatial symmetry give
\[
 q=(-E/a-XH)/U-mE/(a^2H),\quad Q=(EP_*+Hq)/(H+E),\quad bQ+X(1-z)+k=0 .
\]
These formulas use \(d+1=d/a^2\).

Since \(b>a\) and \(L<0\), the following four polynomials are strictly positive:
\[
 A=Hz[k(1+mz)-U(1-z+z^2)]-Uk=(b-a)Hz^2(H+E),
 \qquad G=1-U-(m+U)k=-nL/d^2 ,
\]
\[
 1-U,\qquad 1-mk=G+U(1+k).
\]
Set \(F=-nU^2z(Hz+k)^2[bQ+X(1-z)+k]\). Clearing the fractions verifies that \(F\) is a polynomial. Two positive-coefficient certificates show \(F>0\), contradicting the last symmetry equation. [Verification script](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_positive_balance.py) · [Rational coefficients](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_positive_coefficients.json)

For the certificate put \(M=n-2\ge0,\ V=H-1>0\). On \(0<z<1\) put \(w=z/(1-z)>0\), and substitute \(z=w/(1+w)\). For each polynomial \(p\) multiply its substituted expression by \((1+w)^{\deg_z p}\), a positive factor. On \(z\ge1\) put \(w=z-1\ge0\) and substitute \(z=1+w\). In each chart the transformed \(F\) is an explicit sum of products of the four transformed positive polynomials with monomials in \(M,V,U,k,w\). The tables give the four generator exponents, then the five monomial exponents in that order, then the numerator and denominator of the positive rational coefficient. There are 703 summands in the first chart and 744 in the second. In each chart a summand has zero exponents of both \(M\) and \(w\), so strict positivity includes \(n=2\) and \(z=1\). Linear programming supplied the supports. The final checker clears the common denominator and verifies both polynomial identities in exact integer arithmetic.

At \(n=2,\ h=d=e=1,\ x=-1/2,\ t=0\), set both spins, angular velocities and time jumps to zero. The six lower gauges and twelve skew residues vanish. The eight residues in rod order are \((-1/3,-1/2,1/2,4,-1,1/2,-3/2,1/4)\), and the two gaps are \(1/2,5/4\). This gives interior signed data for the hypotheses of the theorem. [Static control](five-rod-joint-identity.md)

At \(n=0\), \(M=-2\) invalidates the nonnegative-monomial argument and the original gauge gives \(L=0\). At the four-rod ring reached by deleting \(E\), \(z=t/e\) is undefined and \(a=b\). The surviving ring corner can balance. [Ring control](five-rod-collision.md)
