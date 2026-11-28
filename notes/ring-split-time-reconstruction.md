# Reconstructing the time masses and spins from six-rod corner magnitudes

**Independently reviewed hand reduction.** Consider the remaining order \(L,A,D,H,E,R\), where \(A=R=(1,0)\) and \(D=E=(b,1)\), \(b\ne0\). At full balance the four lengths \(s,l,h,e>0\) and three common doubled corner magnitudes \(P,r,q>1\) determine all five individual exterior time masses uniquely. Up to simultaneous reversal of both spins there are at most two choices for \(j_1\) on this reconstruction, and \(j_2^2\) is determined by each. The unsigned normalized spatial jump \(|z|=|f_1^A|/s\) is also determined for each choice, including the high-winding large-jump branch. These are necessary reductions of the signed native system. Roots may still fail the full angular, gauge, or signature conditions.

Write \(d=s+l,\ Y=d+h,\ W=e+h,\ Z=Y+e\). Let \(E_0,V,X\) be the left time masses at \(0,s,d\), and \(B,U\) the right time masses at \(Y,Z\), respectively. The following gives direct arithmetic tests for all branches.

## Five masses from three pressures and the repeated row

The exterior and interior left [corner pressures](general-corner-products.md) give
\[
 d(P^2-1)-1=B/Y+U/Z,\qquad l(r^2-1)-1=B/(l+h)+U/(Z-s).
\]
The determinant of this two-by-two system is \(-se/[YZ(l+h)(Z-s)]\). Thus rejecting a nonpositive \(U\) or negative \(B\) uses no numerical root selection. In the surviving nonzero-\(J\) case \(B>0\) by the [horizon time identity](ring-split-repeated-axis.md). Put \(K=U/W,\ A_0=1+K\), so \(\alpha^2=K/q\), \(N^2=B(B+hA_0)>0\). Here \(N=|J|/\sqrt T\).

Set \(M=1-h-U-B\), \(D_0=e(q^2-1)-1\) and \(V_0=Z(Z-s)(D_0-M/Z)/s\). The mass sum and the right pressure give
\[
 V=V_0-\frac{d(Z-s)}{sW}X,\qquad
 E_0=M-V_0+\frac{lZ}{sW}X .
\]
Consequently the left [repeated-row radical](ring-split-repeated-axis.md) is the quadratic
\[
 X[H_0+\lambda X]=N^2,\quad
 H_0=h[1+(M-V_0)/Y+V_0/(l+h)],\quad
 \lambda=\frac{e l d}{W(l+h)Y}>0.
\]
The coefficient follows by substitution into \(X+h[1+E_0/Y+V/(l+h)]\). Since \(N^2>0\), the quadratic has exactly one positive root, independent of the sign of \(H_0\); reject any resulting negative time masses. The left exterior time reading satisfies \(\beta^2=E_0/(Y P)\).

## The two right exterior equations

Choose \(\alpha>0\) by common spin reversal, set \(F=1-1/P-q/A_0\), and define the centered measured momentum
\[
           u=j_1-Wq\alpha-Bq\alpha/A_0 .
\]
The opposite ordinary squared weights of the right angular row are \(1/P,z^2/r\) at \(0,s\). The first follows from the terminal cofactor. For the second use the mixed \((D,R)\) moment: its infinity coefficient is \(b\); the lower product at zero is \(b-z\) from the native \((A,D)\) kernel and the \(A,R\) unit product. At \(s\), the lower \(D\) pivot is \(\sqrt r\), so the right amplitude is \(z/\sqrt r\).

The terminal right time/angular square is \(q(\alpha,1)^{\otimes2}\) in the signed orientation with mixed position moment \(j_1\); the other time square is \(B/h\) at \(Y\). Its angular component has square \((j_1-W q\alpha)^2/(hB)\). Eliminating the horizon column from the right angular moment and completing its square gives
\[
                   z^2/r=F-A_0u^2/N^2 .                     \tag{1}
\]
The [weighted shifted-time estimate](ring-split-spin-cancellation.md) is an *equality* on this side. Indeed after dropping the outer pole with zero shifted component, the single time pole at \(Y\) is at distance \(e\) from the rightmost endpoint. In the reflected coordinate its weight \(W/e-1\) is \(h/e\). There are just two remote square contributions. Therefore
\[
 (E_R-\alpha j_1)^2=eB\biggl[1-\alpha^2-W(1-q^{-2})
                   +\alpha^2\left(\frac{d}{ZP}+\frac{l z^2}{(Z-s)r}\right)\biggr].
\]
Here \(E_R=U+B\). Substituting (1), the spin solves the strictly convex quadratic
\[
 (B/A_0-\alpha u)^2+\frac{e B\alpha^2 l A_0}{(Z-s)N^2}u^2
   = e B\,[1-\alpha^2-W(1-q^{-2})+\alpha^2(d/(ZP)+lF/(Z-s))] .       \tag{2}
\]
Its right side must exceed or meet the minimum of the left side,
\[
 (B/A_0)^2\,\frac{c}{1+c},\qquad c=\frac{e l A_0}{(Z-s)(B+hA_0)} .
\]
For each real root, recover \(j_1\) and use (1) for \(z^2\). Then the [third exterior time moment](ring-exterior-third-moment.md) fixes
\[
  j_2^2=j_1^2+(1+d)E_0+(1+l)V+X-(1+e)U-B .
\]
The [spin cancellation inequality](ring-split-spin-cancellation.md) requires \(bj_1 j_2<0\), which fixes the other sign. Test the remaining [effective spin and spatial readings](ring-split-shifted-spins.md) for both signs of \(z\) and \(\beta\), and the six-rod angular kernel for the single distant mixed residue. The reconstruction does not set the horizon or either spin to zero.

## Control away from equal residues

For spectra with ordinary gaps, this reconstruction uses the rotating chart with positive right masses \(B,U>0\). In particular \(J\ne0\) and \(\alpha\ne0\) there. The divisions by \(B\), \(N^2\) and the spin sign choice in (1)–(2) require this chart; signed off-balance points can instead have either right mass zero. Write \((P_0,P),(r_0,r),(q,u_R)\) for the outgoing/incoming pairs. Use \(P_0P,r_0r,qu_R\) in the three pressures and the right shifted-time corner value. In the terminal angular square, the right exterior magnitude is \(u_R\), and the left time reading uses \(P_0\). Retain the same far weights \(1/P,z^2/r\). In the left quadratic only, multiply the right side \(N^2\) by \((P_0/P)(r_0/r)(q/u_R)\), because the [common determinant identity](general-exterior-equality.md) gives that ratio for \(T_R^0/T_L^0\). Equations (1)–(2) use \(N^2=B(B+h A_0)\) from the right without this multiplier.

The [native checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_time_reconstruction.py) reconstructs the five masses and both right scalar equations on two interval-certified signed six-rod spectra with nonzero projected angular momentum. These controls have unequal residues. A balanced four-rod ring lacks the left interior node and therefore supplies no such reconstruction.
