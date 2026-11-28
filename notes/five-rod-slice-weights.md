# Positive corner weights at winding one

**Exact computation, statement for review.** In the five-rod system at \(n=1,j_2=0\), take \(d=\lambda_D,e=\lambda_E,h=\lambda_H>0\) with \(d,e>0\), and write \(u=d+h,s=d+e,p=s+h,X=d+f_1^D,t=f_1^E\). Suppose the lower spatial gauges on \(D,E\) vanish, as do \(S_{4,02},S_{4,12}\), the two indicated skew residues in the doubled spectral coordinate. If \(r_D^-,r_E^-,r_R^->0\), then
\[
 0<t<e,\qquad 0<X<\frac{u^2}{2u+e-t}<\frac u2 .
\]
In particular both \(X\) and \(X+t\), the weights in the joint identity, are strictly positive on the full admissible slice. The polynomial \(N\) can still be negative there, as the certified rotating example demonstrates. [Boundary system](five-rod-system.md) · [Joint obstruction and controls](five-rod-singly-spinning.md)

Define
\[
 Y=e^2+X(e-t),\qquad
 W=X(e-t)^2+2tue+2Xu(e-t)+(t-e)u^2 .
\]
The common-endpoint transfers from the 2020 paper, (143)–(147), give an identity in the original variables:
\[
 s\,[2hXYr_D^-+dW]
 =hsY G_D+dep\,[j_1 S_{4,02}-(s+1)S_{4,12}].
\]
Here \(G_D\) is the spatial entry of the lower \(D\) gauge in the doubled spectral coordinate. Together with the \(E\) gauge and the right residue, the equations therefore give
\[
 2hXYr_D^-+dW=0,\qquad
 2t r_E^-du=X(d+1)e,\qquad
 2esp r_R^-=(s+1)Y .
\]
The script checks the cofactor and the other two identities as polynomial equalities after clearing positive length denominators. They hold without any division by \(X,t\), or the spin. [Symbolic check](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_slice_weights.py)

The right equation gives \(Y>0\). If \(X\le0\) the middle equation gives \(t\le0\). In the displayed definition of \(W\), the first three summands are then nonpositive and \((t-e)u^2<0\). This makes \(2hXYr_D^-+dW<0\), a contradiction. Thus \(X>0\); the gauge gives \(t>0\), and the first equation gives \(W<0\).

If \(t\ge e\), the identical expression
\[
 W=X(e-t)^2+2u[e(t-e)+Y]+(t-e)u^2
\]
is positive, since \(Y>0\). Therefore \(t<e\). Finally,
\[
 W=2tue-(e-t)[u^2-X(2u+e-t)]<0
\]
implies \(u^2>X(2u+e-t)\). Division by \(2u+e-t>2u>0\) gives both upper bounds.

The rational rotating witness has \(X=2468475/23172616\) and \(t=298125/2896577\), and meets every stated hypothesis. At the certified outer-balanced point \(X\) is just over \(10^{-5}\). The balanced four-rod ring obtained on \(D\)-collapse gives \(d=X=t=0\), where both strict lower bounds fail. At the interior winding-zero control \(d=1/6,e=1/2,f_1^D=-1/12,f_1^E=1/6\) with all time data zero, the gauge and skew entries vanish but the proposed winding-one expression \(2hXYr_D^-+dW\) equals \(25/648\). The original sign-only counterexample has all endpoint signs and gives \(283/64\) for this same expression. [Exact controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_slice_weights.py)
