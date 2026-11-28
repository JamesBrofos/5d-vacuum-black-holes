# Two inner time readings at zero projected angular momentum

**Independently reviewed hand proof with exact and interval controls.** Let a signed index-zero diagram have finite axes on both sides, primitive generators and unimodular ordinary corners. Write the horizon as \((d,Y)\), \(h=Y-d\), put the first and last nodes at \(0,Z\), and suppose both spins are nonzero and the common horizon generator \(v\) satisfies \(v\cdot j=0\). Thus \(j=\sigma(v_2,-v_1)\). Let \(x=d-l\) and \(z=Y+e\) be the two innermost ordinary nodes, and \(V_L=(h+l)a_x\), \(V_R=(h+e)b_z\) their exterior time masses. Write \(r\) for the outgoing doubled pivot at \(x\), \(q\) for the incoming doubled pivot at \(z\), and put \(k_L=(h+l)r,k_R=(h+e)q\), \(D=z-x\). The ratios of the two time amplitudes to their respective ordinary square-root pivots have absolute values \(|\tau_L|=|\sigma|/k_L\) and \(|\tau_R|=|\sigma|/k_R\). At full balance
\[
 \tau_L^2\tau_R^2<
 \frac{V_L+V_R}{1+h/D+(h+l)/V_R+(h+e)/V_L}<1-h .                    \tag{1}
\]
This holds for every number of finite axes and the two innermost intervals may have different lengths.

The [perpendicular spin projection](ring-split-horizon-time-projection.md) gives \(\sigma^2=k_L V_L=k_R V_R\). At \(x\) retain the time atom at \(z\) in the opposite pressure. This gives \(lr^2\ge l+1+V_R/D\) at a balanced node. Since \((h+l)^2/l>h+l\), we have \(k_L^2>(h+l)(1+V_R/D)\) and likewise \(k_R^2>(h+e)(1+V_L/D)\). Divide by \(V_R,V_L\) and add. On the left the sum equals \((V_L+V_R)/(\tau_L^2\tau_R^2)\); on the right \((2h+l+e)/D=1+h/D\). The two positive masses belong to a total of \(1-h\), proving (1). Before ordinary balance the same bound holds with numerator \(V_R/\eta_L+V_L/\eta_R\), where \(\eta_L\) is the outgoing-to-incoming pivot ratio at \(x\) and \(\eta_R\) the incoming-to-outgoing ratio at \(z\). [Native pressure law](general-corner-products.md)

## A diagonal horizon with two finite axes on the smaller-pressure side

No such diagram can balance fully at zero projected spin, however many axes lie on the other side. In particular a seven-rod ring with two finite axes on each side and diagonal horizon direction cannot balance at exact cancellation. The claim concerns positive lengths and arbitrary spin signs.

Reflect to place the smaller exterior doubled pivot \(P\) on the left. The exterior balance comparison forces the first finite axis to be \(A=(1,0)\), and gives \(d>Z-Y+h\). The second and last left axis is the common horizon neighbor \(B=(b,1)\), choosing axial generator signs and asymptotic angular coordinate signs to make \(b>0\). For a diagonal direction \(b=1\). Put \(s=d-l\), \(u=f_1^A/s\) in complement \(L\), and \(\beta=f_0^L\). At \(x=s\) take the sign giving \(\tau=f_0^A-\beta u\). With only two finite left axes, the exterior mixed moments are
\[
   (h+l)r\tau=\sigma,\qquad YP\beta=(u-b)\sigma.                     \tag{2}
\]
Indeed the finite-axis spin moment for \(A\) receives only the time/angle product \(r\tau\) at \(s\), since the lower horizon time weight vanishes when \(v\cdot j=0\). The exterior angular row there has projection \(-u\sqrt r\); its mixed spin at zero is \(P\beta\). This proves (2) without assuming any number of axes on the other side. The [two-corner Schur estimate](ring-arbitrary-interior-time.md) gives \(\beta\tau u<0\), so \(0<u<b\). [Finite axis moment](ring-finite-axis-spin.md) · [Exterior ordering](split-ring-outer-corners.md)

For \(b=1\) this first angular jump satisfies \(1/2<u<1\). Indeed contracting the first three angular rows at both horizon endpoints gives
\[
 [1-(b-u)^2] r l(l+h)\ \ge\ (1-u^2)(P dY-s^2).
\]
This estimate allows an arbitrary number of ordinary nodes to the right of \(s\), by (2) in the finite-axis note. Since \(l r < dP\) by the strictly increasing distance times pressure square root and \(P>1\), one has \(PdY-s^2>rl(l+h)\). Thus \(|b-u|<u\). [Three-row contraction](ring-finite-axis-spin.md)

Let \(E_L,E_R\) denote the full exterior time masses and \(W=h+Z-Y\). First take \(P\ge2\). The left outer time mass satisfies \(E_L\ge YP\beta^2\ge Y(P-1)\ge Y>Z-Y\). Hence the right exterior Cauchy estimate gives \(j_1^2\le E_R(E_R+W)<E_R\), since \(E_R+W=1-E_L+Z-Y\). At zero the left pressure gives \(dP^2\ge d+1+E_R/Z\). Since \(Y/Z>1/2\), \(Y>d\), and \(\beta^2\ge1-1/P\ge1/2\), it follows from (2) that
\[
   (b-u)^2\sigma^2=Y^2P^2\beta^2>E_R/4>\sigma^2/4 .
\]
For the remaining range \(1<P\le2\), the bare pressure gives \(d(P^2-1)\ge1\), so \(E_L\ge Y(P-1)>1/(P+1)\ge1/3\) and \(E_R<2/3\). The larger exterior pivot exceeds seven, and its length estimate gives \(W<1/7\). Thus \(\sigma^2\le E_R(E_R+W)<34/63\). By the same bare pressure,
\[
 4Y^2P^2\beta^2>\frac{4P}{(P+1)^2(P-1)}\ge8/9 .
\]
Here \(P/(P-1)\ge2\) and \((P+1)^2\le9\). This too gives \((b-u)^2>1/4\). [Larger-pivot bound](ring-native-time-moment.md)

In particular \(u<b-1/2\) for every positive integer winding on this two-axis side. For \(b=1\) this contradicts the three-row lower bound. The four-rod balanced ring lacks a finite axis on one side, so (1) and the two-left-axis argument both require a pair of nodes it does not possess. [Exterior upper spin estimate](ring-exterior-third-moment.md) · [Exact control in both orientations](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_inner_spin_product.py) · [Lean balanced two-spin and primitive split witnesses](../lean/VacuumBlackHoles/SplitRingWitness.lean) · [Doubly spinning balanced ring](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
