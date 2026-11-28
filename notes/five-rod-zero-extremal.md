# Inner-corner balance at the winding-zero extremal boundary

**Exact computation and the analytic implicit function theorem.** At \(n=0,j_2=0\) there is a positive-length, fully symmetric branch satisfying the five open-rod signatures and \(B_{DE}=0\) on which \(B_{ER}\to2\) while \(b_{ER}\to0\). Thus the infimum of \(|b_{ER}|\) on the winding-zero inner-balanced surface is zero. Both finite rods and the horizon collapse on this branch. The nondegenerate four-rod balanced ring instead arises by deleting \(E\) at finite \(d,h>0\). [Exact calculation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_extremal_zero.py) · [Four-rod control](five-rod-system.md)

Put \(s=\sqrt{\lambda_H}\), abbreviate \(h=\lambda_H,d=\lambda_D,e=\lambda_E,j=j_1\), and impose \(e=h=s^2\). Define the remaining seven coordinates by
\[
 d=bs^4,\quad j=1-cs^2,\quad \omega_1=(1-s^2)/j,\quad \omega_2=vs^2,\quad
 f_1^D=-d+Fs^6,\quad f_0^D=-f_1^D+Us^6,\quad
 f_1^E=s^2-Gs^3,\quad f_0^E=-f_1^E+Vs^4.
\]
Here the rod vectors are \((0,1),(-1,1)\) on \(D,E\). Use \(S_{i,ab}\) for the skew spectral residues, with pole index starting at 1 and matrix indices starting at 0. Take the first five skew combinations from the [winding-one construction](five-rod-extremal-surfaces.md), in the same order, divided respectively by \(s^2,s^2,s^2,s^2,s^4\). For the sixth equation use
\[
 {1\over s^2}\left[
 \frac{j S_{3,02}-S_{3,12}}{hd}+
 \frac{2(S_{1,12}-j S_{1,02})}{h^2}+
 \frac{S_{2,02}}h\right].
\]
On the zero set of the first five this last expression is \(-S_{3,12}/(s^2 hd)\). Its subtraction cancels two lower orders in \(s\) before setting \(s=0\). Use \(s^2B_{DE}=0\) as the seventh equation.

After cancellation all seven fractions have nonzero denominators at
\[
 (v,c,U,V,F,G,b)=(-1,1/2,-3/2,3/2,1,2,1),\qquad s=0.
\]
Their numerators vanish, with Jacobian determinant \(-32\) in the indicated seven variables. Thus an analytic solution through the centre exists for all sufficiently small \(s\). At positive \(s\) the original selected residues vanish. The four diagonal pivots have leading terms \(1,-1,s^2,s\); they complete all twelve symmetry conditions using the rank-one poles and the two exact sum identities. The regularized equations, rational Jacobian, and the following coefficients are checked directly from the same five-rod matrices as the general survey.

The leading endpoint residues in axis order are
\[
 -\tfrac12,\quad-\tfrac12s^2,\quad\tfrac12,\quad
 \tfrac1{2s^2},\quad-\tfrac1{2s^2},\quad\tfrac1{2s^2},\quad
 -\tfrac1{2s},\quad\tfrac1{2s}.
\]
The remaining gap is \(2+O(s)\), so \(b_{ER}=2s+O(s^2)\). The signed determinant cubics for (17)–(18) have the following four leading Bernstein coefficients on each compactified rod, using the exact rational Taylor expansion provided by the implicit equations. Each is positive for sufficiently small \(s>0\).

| Rod | Four leading Bernstein coefficients |
| --- | --- |
| \(L\) | \(2s^6,\ (5/3)s^4,\ (4/3)s^2,\ 1\) |
| \(H\) | \(2s^8,\ (2/3)s^6,\ (1/3)s^6,\ s^8\) |
| \(D\) | \(s^6,\ s^6,\ s^6,\ s^6\) |
| \(E\) | \(s^6,\ (1/3)s^4,\ (1/3)s^4,\ 2s^5\) |
| \(R\) | \(2s^5,\ (1/3)s^2,\ 1/3,\ 1\) |

Here \(d/h\to0,\ e/h=1,\ j_1,\omega_1\to1,\ \omega_2\to0\), and both finite jumps vanish. These are the extremal singly spinning Myers–Perry angular limiting data at a zero-length horizon. On the finite-\(h,d\) \(E\)-collapse ring control, the two relative gaps are jointly bounded away from zero. [Finite-\(h,d\) collapse estimate](five-rod-joint-identity.md)

**Finite rational check.** At \(s=1/4000,1/12500,10^{-9}\), the verifier encloses a root of the seven normalized equations by an outward-rounded dyadic contraction of radius \(2^{-490}\). It directly verifies the pivots, every endpoint sign and all twenty Bernstein coefficients on each box. Throughout all three boxes \(1.99<B_{ER}<2.01\). At the smallest point \(B_{DE}=0\) and
\[
  \frac{19999999975000}{10^{22}}<b_{ER}<
  \frac{19999999975001}{10^{22}} .
\]
Thus both relative thresholds can be met there while the raw second gap is positive. All three contraction norms are below \(1.1\times10^{-146}\). Run the interval script with \(\texttt{enclose --winding 0 --surface DE --s 0.00025 0.00008 0.000000001}\). [Rational verifier](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_extremal_point.py) · [Saved numerical data](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/five-rod-surfaces/extremal.csv)
