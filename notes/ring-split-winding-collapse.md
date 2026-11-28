# No total collapse at winding two, even with arbitrarily small relative conical gaps

**Independently reviewed hand proof.** Fix the six-rod smooth ring order \(L,A=R,D=(b,1),H,E=(b,1),R\) in the signed mass-normalized system. There is no sequence at \(|b|=2\) along which the total length and all three relative ordinary corner gaps tend to zero. At every fixed \(|b|\ge3\), such a sequence must have positive first spatial jump in the complement \(L\) on \(A\) after winding orientation, with \(\limsup z<b-1\) for \(b>0\). The horizon length and individual finite lengths can approach zero at different rates; the absolute differences of paired residues may be unbounded. This does not exclude fixed positive lengths at higher winding.

## What survives relative balance

Use the [time masses and lengths](ring-split-time-reconstruction.md), and let \(P_0,P\), \(r_0,r\), and \(q,q_R\) be the measured outgoing and incoming positive doubled magnitudes at \(0,s,Z\). Their paired ratios tend to one. The [third exterior moment](ring-exterior-third-moment.md) and [two pressure limits](ring-split-diagonal-collapse.md) give, on a convergent subsequence,
\[
 j_1\to M=\lim E_R,\quad j_2\to-(1-M),\quad
 j:=\lim|J|=|(b+1)M-1|\le\min(M,1-M).
\]
Here \(b>0,j_1>0\) by orientation. Both masses have positive limits, since otherwise the larger spin would violate the last bound for a noncoordinate horizon. The same bound excludes same-sign spins. In particular \(1/(b+2)\le M\le1/b\). Write \(R_*=\lim Y/Z, W_*=\lim W/Z\); their sum is at least one. The right pressure limit gives
\[
 W_*\le(M-j)^2/(1-M)\le1/[b(b+1)].
\]
Indeed the last quotient increases up to \(M=1/(b+1)\), where it takes the displayed value, and decreases thereafter. Its two numerators are \(((b+2)M-1)^2\) and \((1-bM)^2\). Thus \(d/Z\to1-W_*\ge5/6\).

The exterior time readings satisfy \(\alpha\to1,\ \beta\to-1\). In fact the two shifted-time bounds give \(E_R-\alpha j_1\to0, E_L-\beta j_2\to0\) as both exterior lengths vanish. Their unequal-magnitude form uses the original pressure product and outgoing time pivot at the near node. The shifted time norm is bounded by one there, since every ordinary pressure exceeds one and the retained remote sum is below one. The angular minimizer \(k_L\) that kills the upper horizon column then tends to \(-1\), by \(P_0(1-k_L\beta)^2\le1\). The native residual at \(s\) gives \(|z+k_L\tau|\le1/\sqrt{r_0}\to0\). All three measured ordinary magnitudes diverge by their pressures and the relative gap assumption. [Shifted-time comparison](ring-split-spin-cancellation.md) · [Interior angular value](ring-arbitrary-interior-time.md)

One has \(\liminf |z|\ge1\). Otherwise take a convergent subsequence with limit \(|z_*|<1\). The off-balance spatial kernel at \((d,Y)\) is
\[
 0\le s^2(1-z^2)+(Pz^2-P_0)dY+[r-r_0(b-z)^2]l(l+h).
\]
Dividing by \(PdY\), the first term vanishes, the second tends to \(z_*^2-1<0\) and the last is eventually nonpositive. Also \(m_0=-YP_0\beta\) and \(E_0=YP_0\beta^2\) have the same limit \(A_0\). The first pressure is \(d(P_0P-1)=1+B/Y+U/Z\), so
\[
 \liminf dP\ge\sqrt{(1-W_*)M},\qquad A_0\ge\sqrt{R_*M}\ge\sqrt{(1-W_*)M}>M .
\]
For the middle inequality use \(Y^2\ge dY\) and the equality of outgoing and incoming magnitudes in ratio. [Off-balance kernel](ring-split-diagonal-collapse.md)

## Negative spatial jump at every fixed higher winding

If \(z=-w<0\) on a subsequence, the [signed angular combination](ring-split-negative-windings.md) holds with the actual incoming magnitudes at \(0,s\) and outgoing one at \(Z\), giving
\[
 Q_d\ge dP[(b+w)^2-b^2(1+W/d)^2]-2s(1+bw)+lr+Wq+2W(b^2-1).
\]
The two terms involving \(w\) increase together for all \(w\ge0\) once \(P>1\). Thus evaluate their limiting lower bound at \(w=1\), even if the original jumps are unbounded. Since \(W/d\) has limit at most \(1/(b^2+b-1)\le1/b^2\),
\[
 \liminf Q_d\ge\sqrt{5/[6(b+2)]}\,[2b-5/4]>1 .
\]
The squared comparison is strict at \(b=2\) and the expression increases with \(b\). Yet the [horizon angular moment](ring-split-horizon-energy.md) before balance is exactly
\[
 Q_d=T_R(h C_R+B)+T_L X\le (1+o(1))(h+U+B+X)\le1+o(1),
\]
where \(T_R=R_-H_-,T_L=D_+H_+\) are each at most \(1+o(1)\) because their ordinary ratio products tend to one and the [common normalized determinant](general-exterior-equality.md) is at most one. This follows from \(hR_-=T_R(hC_R+B)\), \(H_+J^2/h=T_L X\), and \(C_R=1+U/W\). Only the normalized determinant identity is used here; the two raw horizon products can differ. This excludes negative jumps on any collapsing subsequence.

## The positive jump at winding two

The interior time reading has the sign of \(z>0\) eventually, and \(m_s=(l+h)r_0\tau=V/\tau\). The first mixed pole before balance gives
\[
 (b-z)[(s/d)j_1+(l/d)m_s]=m_0+(s/d)J .
\]
Since \(A_0>M\ge j\), its right side is positive eventually; hence \(z<b\). Pass to a limit \(1\le z_*\le b\). Then \(\tau\to z_*\). Rewrite the same identity as a convex combination of \(-j_2-zj_1\) and \((b-z)m_s\), with weights \(s/d,l/d\), equal to \(m_0\).

At \(b=2\), \(A_0\ge\sqrt{5/24}>3/8\), \(M\ge1/4\), and \(\limsup V\le1-M-A_0<A_0\). Since \((2-z_*)/z_*\le1\), the second entry of the convex combination has limit strictly below \(A_0\). Its first entry must therefore have limit at least \(A_0\). This shows \(1-2M\ge A_0\ge\sqrt{R_*M}\), even if the inner rod is much shorter than the outer one. Together with the bound on \(W_*\) and \(R_*+W_*\ge1\), it gives
\[
 (1-2M)^2/M+(M-|3M-1|)^2/(1-M)\ge1.
\]
Subtract one and multiply by \(M(1-M)\). On \([1/4,1/3]\) the result is \((4M-1)(3M^2+M-1)\), strictly negative above \(1/4\). On \([1/3,1/2]\) it is \(5M^2-5M+1<0\). Therefore \(M=j=1/4\). But the exact right horizon radical satisfies \(J^2=T_R B(B+hC_R)\le (1+o(1))B(E_R+h)\), so \(B\to M\) and \(U\to0\). The opposite inner pressure gives \(X<(Wq_R)^2(q/q_R)\), whence \(X\to0\) as \(U=Wq_R\alpha^2\). The left radical now gives \(J^2=T_L X(X+hC_L)\le (1+o(1))X(E_L+h)\to0\), contradicting \(j=1/4\).

## Larger fixed windings

For \(b\ge3\), suppose \(z_*\ge b-1\). Then \((b-z_*)/z_*\le1/(b-1)\). Here \(A_0>1/b\) because \(A_0^2\ge5/[6(b+2)]>1/b^2\). Again the second entry has limit strictly less than \(A_0\), since \(\limsup V\le1-A_0\). We obtain \(\sqrt{R_*M}\le1-bM\) and so
\[
 R_*+W_*\le (1-bM)^2/M+1/[b(b+1)]\le4/(b+2)+1/[b(b+1)]<1 .
\]
The middle bound uses monotonicity of \((1-bM)^2/M\) on the allowed interval. This contradiction proves the strict upper limit on \(z\).

The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_winding_collapse.py) verifies the two polynomial comparisons and the off-balance endpoint energy on signed rotating winding-two native controls of both projected-spin signs. The single-corner balanced ring has no doubleton-side mixed pole. [Native balanced controls](../scripts/ring_family.py)

The products $(dP)$ stay bounded by $(1+o(1))YP_0$ in the limiting energy comparison. Thus replacing $w≥1-o(1)$ by one in the limiting lower bound costs $o(1)$; equivalently take $w≥1-ε$ first and send $ε$ to zero. Independent review checked both signs of the projected momentum on the original off-balance matrix controls.
