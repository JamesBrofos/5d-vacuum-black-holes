# The middle angular kernel on a returning six-rod diagram

Use the returning primitive diagram \(L,H,A=L,D=(1,a),E=L,R\) with complements \(R,L,R\) on its finite axes. Their lengths are \(d,b,e>0\), with ordinary nodes \(X=h+d,Y=h+s,Z=h+S\), \(s=d+b,\ S=s+e\). Write \(t=f_1^D/b,\ z=f_1^E/e\), and \(m=[e-b(a-z)t]/(b+e)\). At full balance put \(p=\sqrt{P(d)},r=\sqrt{P(s)},q=\sqrt{P(S)}\). The exterior mixed mass at the last ordinary node is \(m=q(1-\alpha\omega_1)\). The following equations supply finite-length constraints throughout the remaining positive-horizon region. [Six-rod native mass amplitudes](ring-returning-reconstruction.md)

Transport the angular rows \(A,D,E\) to the middle frame. Omitting the time slot the rows are
\[
 (-1/(y-X),0),\qquad (0,1),\qquad (-1/(y-Y),bt/(y-Y)).
\]
The kernel is \(v(y)=(y-X,bt,Y-y)^T\). Write \(w^{\otimes2}=ww^T\). The coefficient at infinity of this three-row pairing is \((0,1,0)^{\otimes2}-(1,a,1)^{\otimes2}\). Subtract the three ordinary residues to obtain the sum \(A_{0h}\) at the two horizon endpoints:
\[
 \begin{split}
 A_{0h}={}& (0,1,0)^{\otimes2}-(1,a,1)^{\otimes2}
  +p[(1,0,0)^{\otimes2}-(0,1,-t)^{\otimes2}]\\
  &+r[(-t,1,0)^{\otimes2}-(0,0,1)^{\otimes2}]
  +q(m,a-z,1)^{\otimes2}.
 \end{split}
\]
At the first two ordinary nodes the incident rows have their native opposite-sign diagonal residues and zero cross residue; the transported row relation fixes the third component. At \(Z\) all three rows lie on the upper side, and their projections on the upper \(E\) pivot are \((m,a-z,1)\), obtained by the finite angular transfers. At \(0,h\) the matrices are respectively a negative and a positive square, with kernels containing \(v(0),v(h)\).

In particular \(\det A_{0h}=0\). For \(\Phi(i,j)=v(i)^T A_{0h}v(j)\), the rank and signs give \(\Phi(0,h)=0,\ \Phi(h,h)\le0\). Direct contraction yields
\[
 \Phi(i,j)=b^2[t^2-(1+a t)^2]+(1-t^2)
 [p(i-X)(j-X)-r(i-Y)(j-Y)]+q(1-m)^2(i-Z)(j-Z).
\]
Orient the reflected case as \(a=1\), with \(1/2<z<1\). Thus
\[
 b^2(1+2t)=(1-t^2)(dXp-sYr)+SZq(1-m)^2,\qquad
 Sq(1-m)^2\ge(1-t^2)(sr-dp).
\]
The inequality follows by subtracting the first contraction from \(\Phi(h,h)\). The arguments do not require either angular velocity to vanish. [Raw matrix checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_six_middle_kernel.py)

There is a stronger upper bound on the absolute middle jump than the norm alone. Let \(u_i\) be the three projected lower weights, \(w=\omega_1^2\), and let \(A,B\) be the two interpolants before their constant \(w\) is subtracted. Since the first pole has product \((u_1/X)(u_1/d)=1/D_1>4\), one must have \(\sum_{i>1}u_i/X_i<w\). Otherwise both \(A-w,B-w\) would exceed or equal their first-pole contributions, contradicting \((A-w)(B-w)=T^2<1\). Therefore with \(x=1/r,\ y=1/q\) one has
\[
 x(1+1/Y)t^2+y(1+1/Z)m^2<1-1/p,
 \qquad t^2<Yr/(1+Y)<1/2 .
\]
The complete terminal time/angular determinant also restricts the sign of \(t\). Set \(k=(q-1)/r\), \(B_z=1-z^2\), and \(A_m=1-m>0\). Substitute the exact time jump \(\omega_1 f_0^E=-t/r-ymz\) into the three-row inequality at the terminal axis. Since \(w[1-q(1-\alpha^2)]=A_m^2+(q-1)/p+k t^2\), expansion gives
\[
 (1-k)A_m^2-2zk A_m t+k B_z t^2\le (k-B_z)(q-1)/p .
\]
All quantities here are finite, with \(B_z>0, 0<k<1\). In particular negative or zero \(t\) requires \((1-k)(1-m)^2\le(k-B_z)(q-1)/p\). The inequalities have not excluded both signs throughout the compact positive-length region. [Terminal determinant before substitution](ring-terminal-time-value.md) · [Exact algebra](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_six_middle_kernel.py)

## The two separate horizon squares

Put \(T=\ell H_+\), \(\kappa=H_-/H_+\), with \(\ell=-2r_L^+\), \(H_-= -2r_H^-\), \(H_+=2r_H^+\), and let \(A=1-m\), \(B=1-t^2\) in the orientation \(a=1\). The two signs at the horizon in fact determine the contractions with the first spatial axis separately. Define
\[
 \begin{array}{ll}
 P_0=B(pX-rY)+q ZA^2,& P_h=B(pd-rs)+qSA^2,\\
 L_0=-b(1+t)-pX-rt^2Y+qmAZ,&
 L_h=-b(1+t)-pd-rt^2s+qmAS .
 \end{array}
\]
Then
\[
   L_0^2=\frac{T(h+\gamma)}\kappa P_0,\qquad
   L_h^2=T\kappa\gamma P_h .
\]
In fact \(\Phi(0,0)=h P_0\), \(\Phi(h,h)=-hP_h\), after using \(\Phi(0,h)=0\). At zero and \(h\) the own-pole angular vector annihilates its native square. Thus \(L_0=e_A^TA_{0h}v(0)\) has square \(R_-\Phi(0,0)\), where \(R_-\) is the first finite lower pivot. Likewise \(L_h^2=(-H_-j_2^2/h^2)\Phi(h,h)\). The lower horizon projection of \(A\) follows from \((y-h)A=yL+j_2 H\). Finally \(R_-h=T(h+\gamma)/\kappa\) by balance, and \(H_-j_2^2/h=T\kappa\gamma\). [Endpoint pivots](ring-exterior-interpolation.md)

If \(t\le0\), write
\[
 L_h=-P_h-D,\qquad D=sr-SqA+b(1+t)+dp t^2>0 .
\]
Indeed \(A=b[1+(1-z)t]/(b+e)\le b/(b+e)<s/S\). Thus \(sr-SqA>0\), and \(1+t>0\) by the previous jump bound. Necessarily \(P_h>0\), since its zero would give \(L_h=0\). The second horizon square yields
\[
  4[sr-SqA+b(1+t)+dp t^2]\le T\kappa\gamma .
\]
For example \(B_{\rm ext}=w+T/\kappa\ge1/(dp)\) implies \(T\kappa\le dp/(1-dp)\), and \(dp<1/2\) by \(d\sqrt{P(d)}<s\sqrt{P(s)}<1/2\). It follows that \(t^2<\gamma/2\) on this sign branch. These are strict restrictions even if two spins are substantially nonzero. They do not give the sign of \(t\) on every putative balanced diagram.
