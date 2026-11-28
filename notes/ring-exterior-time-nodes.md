# Real zeros of the product of the two exterior time functions

**Independently reviewed hand derivation.** In the signed, mass-normalized single-horizon system, let both finite axis lists be populated, with \(k_L,k_R\) rods and \(m=k_L+k_R\). Write \((d,Y)\) for the horizon interval, \(h=Y-d\). Suppose the exterior time residue at each of the \(m\) ordinary nodes and at each of the two adjacent axis/horizon nodes is nonzero in its native supporting exterior time measure. Use the doubled LT coordinate \(y\). These conditions hold on every surviving fully balanced six-rod split point. Both outer readings are nonzero, the [interior time](ring-arbitrary-interior-time.md) is nonzero, and [nonvanishing projected spin](ring-split-projected-zero.md) makes both adjacent horizon time masses positive. Other diagrams can have zero time masses, including some rotating examples.

Let \(Q(y),S(y)\) be the two exterior time–time functions. Their product takes the value one exactly once, with simple crossing, in the interior of each finite axis. When \(j_1^2>j_2^2\) it also takes this value exactly once in the left exterior axis, and when \(j_1^2<j_2^2\) exactly once in the right exterior axis. There are no other finite real or complex zeros of \(G=QS-1\). At equal squared spins there are just the \(m\) finite-axis zeros. Neither regularity throughout an open rod nor balance enters this part of the theorem.

## Native time functions

Translate the exterior nodes to \(0,Z\). Let \(a_x,b_x>0\) denote the left and right exterior time residue magnitudes at \(x\le d\) and \(x\ge Y\), including \(d,Y\), respectively. Normalization gives
\[
 Q=1+\frac1{y-Y}+\sum_{x\le d}\frac{(Y-x)a_x}{(y-x)(y-Y)},\qquad
 S=1-\frac1{y-d}+\sum_{x\ge Y}\frac{(x-d)b_x}{(y-x)(y-d)}.
\]
Consequently \(S>1\) everywhere to the left of \(d\), and \(Q>1\) everywhere to the right of \(Y\). On the open horizon \(Q\le1-1/(Y-y)<0\) and \(S\le1-1/(y-d)<0\); the limits are strict because positive mass gives \(h<1\). There \(QS\ge1+(1-h)/[(Y-y)(y-d)]>1\). At each ordinary left pole the residue of \(G\) is negative; at each ordinary right pole it is positive. At the two horizon endpoints \(G\) has a double pole with positive leading coefficient. These signs give opposite divergent limits on each individual finite axis. The mass and [third exterior moment](ring-exterior-third-moment.md) give \(G=(j_1^2-j_2^2)/y^3+O(y^{-4})\). With \(m+4\) poles counted with multiplicity, the numerator therefore has degree at most \(m+1\), or at most \(m\) when the spin squares agree. In the unequal case the sign of this leading term forces one more crossing in the stated semi-infinite axis. Degree counting proves simplicity, uniqueness and the complete list.

## Finite reconstruction of the two mixed functions at arbitrary count

The normalized exterior time functions come directly from the two positive measures and the endpoint coordinates. Write \(L(y),R(y)\) for the native exterior time–axis functions, reversing the conventional sign on the right when convenient, and \(A_L(y),A_R(y)\) for the two exterior axis diagonals. The cofactor of the time/axis block in either exterior, using \(\det F=-1\) and \(F_R=C_0F^{-1}C_0\), gives
\[
 Q A_L+A_R=L^2,\qquad S A_R+A_L=R^2 .
\]
This first cofactor identity depends only on the exterior frames and applies on either side of any rod list. Hence at every zero \(t\) just described, \(R(t)^2=S(t)L(t)^2\), with \(S(t)>0\). At other \(y\), \(A_L=(SL^2-R^2)/G\) and \(A_R=(QR^2-L^2)/G\). These are rational identities. [Exterior cofactor calculation](ring-exterior-duality.md)

Assume that both exterior spins are nonzero and that the pivot magnitude at the first ordinary corner is prescribed, for example by balancing that corner. Then the two time measures and the ordered lengths leave only finitely many pairs \((L,R)\), and consequently finitely many pairs of exterior spins and exterior axial diagonals. No further angular winding or horizon velocity is an input to this finite enumeration. The statement describes necessary readings and does not assert a boundary solution for any choice of masses.

Write \(L=U/D_L,R=V/D_R\), with \(D_L=(y-Y)\prod_{x\le d}(y-x)\) and \(D_R=(y-d)\prod_{x\ge Y}(y-x)\). Both are monic. The mixed time-column supports and vanishing \(1/y\) coefficients give \(\deg U=k_L,\ \deg V=k_R\), with leading coefficients the nonzero spins up to the fixed exterior signs. At the finitely many simple zeros choose signs \(R(t)=\pm\sqrt{S(t)}L(t)\). Any two polynomial pairs satisfying the same choices have \(U_1 V_2-U_2 V_1=0\) at each of those nodes, including simultaneous zeros. This polynomial has degree at most \(m\). With \(m+1\) nodes it vanishes identically. At equal squared spins also choose the sign of the leading-coefficient ratio, yielding degree at most \(m-1\) and the same conclusion from the \(m\) finite nodes. Thus each sign choice determines at most one rational ratio \(U/V\).

To recover the possible common polynomial factor, use the time/time entry of the product of the forward and reverse LT matrices. In the physical \((t,R,L)\) order it gives \(G=Q_{10} S_{10}-Q_{20} S_{20}\), where \(Q_{20},S_{10}\) are the two mixed functions up to the above signs. Both forward time-column entries are supported only at the zeros of \(D_L\) and both reverse time-column entries are supported only at the zeros of \(D_R\). All these poles are at most simple by the native transfers. Multiplying by \(D_L D_R\) thus exhibits the polynomial \(G D_L D_R\) as a polynomial linear combination of \(U,V\). Its degree and simple real zeros were determined above, and it does not vanish at a pole because the time masses are positive. Thus the monic common factor divides this squarefree, known polynomial. There are finitely many candidate factors. Finally if the prescribed doubled magnitude is \(P_0\), then \(|\operatorname{Res}_0 L|=\sqrt{a_0 P_0}\). It is nonzero and fixes the scale up to simultaneous sign. This proves finite determination without a full-rank assumption on an interpolation matrix. [Native first columns and spin coefficient](general-exterior-spin.md) · [Time/time product](ring-exterior-third-moment.md)

## A linear test on the six-rod split

In the remaining order \(L,A=R,D=(b,1),H,E=(b,1),R\), write the ordinary nodes \(0,s,Z\), with \(d=s+l,\ Y=d+h,\ W=Z-d,\ e=Z-Y\). Use \(\beta=f_0^L,\alpha=-f_0^R\) and the balanced outer magnitudes \(P,q\). Use the right mixed sign for which its leading spin coefficient is \(j_1\). Then
\[
 U(y)=s dY P\beta+u_1 y+j_2 y^2,\qquad V(y)=eWq\alpha+j_1(y-Z).
\]
The constants follow by multiplying the native mixed residues at \(0,Z\) by their monic denominator derivatives. At each root the preceding test becomes
\[
 \frac{s dY P\beta}{t}+u_1+j_2t
 =\pm\frac{t-s}{\sqrt{S(t)}}\left(j_1+\frac{eWq\alpha}{t-Z}\right).
\]
Both outer reading magnitudes are fixed by the time masses and their pivots. After fixing their signs, the four equations at unequal spins constrain only the three real unknowns \(u_1,j_1,j_2\), before any winding is specified. At equal squared spins the fourth equation is the signed leading-coefficient equality. In fact each fully balanced six-rod split has four time nodes. If \(|j_2|/|j_1|\) were any positive integer, then [spin cancellation](ring-split-spin-cancellation.md) would force this integer to be \(|b|\) and \(J=0\), which the native six-rod equations exclude. In particular equality of the two squared spins is impossible. For \(|b|\ge2\) the ratio exceeds \(|b|-1\ge1\), so the fourth node belongs to the right exterior. Native candidates must also pass pressure, mixed-spin and balance tests. In particular this supplies a constraint on the masses alone, and has not excluded every positive sextuple of masses and lengths.

The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_exterior_time_nodes.py) verifies the two cofactor identities in the original matrices, the counting of roots on certified examples, the six-rod coefficient reconstruction, and the squarefree divisibility identity. The balanced singly and doubly spinning four-rod rings lack a populated side. The identities remain valid there when a node cancels. [Lean controls](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)
