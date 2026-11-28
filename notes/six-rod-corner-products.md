# Corner products for any number of finite axes on one side

**Exact algebra, independently reviewed.** Consider \(L,H,A_1,\ldots,A_k,R\), with \(k\ge1\), in the mass normalization \(8M/(3\pi)=1,\ z_1=0,\ y=2k_{\rm spectral}\). Here \(L=(0,1)\), \(R=(1,0)\), each finite axis has rod vector \((m_i,1)\), and \(A_{k+1}=R\). Set \(h=\lambda_H>0,\ s_i=\sum_{j=1}^i\lambda_{A_j}>0,\ Y_i=h+s_i,\ b=f_0^L\). For the signed, symmetric general-solution matrices with positive finite lengths and the standard asymptotic and endpoint gauges, every axis–axis corner obeys
\[
 (-2r_{A_i}^{+})(2r_{A_{i+1}}^{-})
   =\det(v_{A_i},v_{A_{i+1}})^2 P(s_i),\qquad
 P(s)=1+\frac1s+\frac{j_2 b}{s(h+s)} .
\]
The determinant has magnitude one at a smooth corner. For six rods with slopes \(n,n-1,n-2\), the three products are precisely \(P(d),P(d+e),P(d+e+g)\), where \(d,e,g\) are the successive finite lengths. Both angular momenta remain free in these identities. [General solution, (106), (119), (143)–(147), (203)–(204)](https://arxiv.org/abs/2008.12761) · [Exact six-rod checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/six_rod_corner_products.py)

## The mixed matrix is regular at its own corner

At the junction of axes \(A,B\), write the complete forward transfer as \(Q=UPV\), where \(P=X_A^{-1}X_B\) is the shared-endpoint transition. Only \(P\) has a pole at this corner in this expression. Let \(T=L_A^{-1}PL_B\) be the same transition in adapted bases. Formula (119) gives \(\widetilde F_A=T\widetilde F_BT^T\) and
\[
 T\widetilde F_B=-L_A^{-1}U^{-1} C_0 V^T L_B^{-T}.
\]
Every factor on the right is regular there. Thus the mixed pairing between the last rows of \(A\) and \(B\) is regular, and symmetry gives the same fact for its transpose. The \(2\times2\) pairing matrix of these two rows in the \(B\) frame has the two physical self-pairings on its diagonal.

Both rows are spatial. At an internal corner, with \(\tau=y-Y_i\), they are \((-(m_i-m_{i+1})/\tau,1)\) and \((0,1)\) in the two spatial slots. At the final corner they are \((-1/\tau,m_k+f_1^R/\tau)\) and \((0,1)\) in the right frame. These formulas follow directly from \(X_A^{-1}X_B\) with the zero lower finite gauge; the final expression uses the prescribed lower right potential. In each case their determinant squared is \(\det(v_A,v_B)^2/\tau^2\).

## The spatial determinant

The spatial block of each finite-to-finite adapted transition has determinant one. At the right transition it has determinant minus one. Since its spatial rows have zero time component, congruence transports the determinant of the spatial principal block unchanged along all the axes after \(H\). We may thus use the right exterior matrix. Each complete transition has determinant one and \(\det\widetilde F_R=-1\). The inverse time entry \((\widetilde F_R^{-1})_{00}=Q_{00}\), by (119), the right basis, and \(C_0=\operatorname{diag}(-1,1,-1)\). Hence its spatial principal determinant equals \(-Q_{00}\).

Compute this one entry from the collected finite transfers. The first column of the right exterior factor is \(-e_0\), and every finite axis transfer fixes \(e_0=(1,0,0)^T\). The horizon transfer is \(I+(1,-j_1,-j_2)^T(1,\omega_1,\omega_2)/(y-h)\). The first row of \(X_L^{-1}\) is \((-1,0,b/y)\). Thus the spatial determinant on every axis after \(H\) is exactly
\[
 -Q_{00}=-\frac{y^2+(1-h)y+j_2b}{y(y-h)} .
\]
At \(y=Y_i\) this is \(-P(s_i)\). On the other hand the mixed entry is regular, so the double-pole coefficient of the determinant of the two physical axial rows is \(4r_A^+r_B^-\), in the 2021 (19) convention. Equating the two expressions proves the product formula. This calculation is independent of how many finite transfers occur before or after the pair. [Five-rod specialization](five-rod-joint-identity.md)

## A nonzero final slope excludes outer balance

**Exact algebra.** Put \(m=m_k,\ S=s_k,\ Z=h+S,\ q=-2r_{A_k}^+,\ u=2r_R^-,\ a=-f_0^R\). The [outer Gram inequality](five-rod-outer-gram.md) and [horizon-length bound](five-rod-winding-gap.md) hold for any \(k\). In particular if \(m\ne0\) is integral, then
\[
 \frac q u \ \ge\
 \left(|m|+\sqrt{\frac{h+S}{1+S}}\right)^2\ \ge\ (|m|+\sqrt h)^2>1 .
\]
Thus the outer corner already excludes joint balance. For the chain \(m_i=n-i+1\) this leaves only \(n=k-1\), for example \(n=2\) with three finite axes.

Use the three rows of the right exterior matrix from the five-rod Gram calculation: the time row plus \(a\) times the right axis row, the right axis row, and the adjacent finite axis row. At \(Z\) their residue matrix is \(\operatorname{diag}(0,u,-q)\). Indeed the two axis rows have regular mixed pairing by the cancellation just proved. The time row equals the adjacent time row minus \(f_0^{A_k}\) times that axis; in either frame it annihilates the prescribed endpoint residue column. The \(1/y\) coefficient at infinity is \((a,1,m)^T(a,1,m)-\operatorname{diag}(1,0,1)\), using the normalized right asymptotics (203)–(204).

All the remaining poles, in increasing order, have residue matrices \(C_x\) which are rank-one real symmetric terms of signs \(-,+,\ldots,+\). At the pole \(x=0\) use the lower horizon sign. At each \(x=h,Y_1,\ldots,Y_{k-1}\) use the lower sign of the finite axis beginning there. The required transitions and the right Gram frame are regular and invertible at each such pole. Subtracting the final residue from the coefficient at infinity gives
\[
 A=\sum_{x<Z} C_x=(a,1,m)^T(a,1,m)+\operatorname{diag}(-1,-u,q-1).
\]
On the plane perpendicular to the one negative residue column the quadratic form of \(A\) is nonnegative. The value of \(A\) on \((1,-a,0)\) is \(-1-ua^2<0\). Thus \(A\) has exactly one negative eigenvalue and \(\det A\le0\) even for \(k\ge3\). The upper-left two-by-two block also has a negative direction and at most one, giving \(F=1-u(1-a^2)\ge0\). Expanding \(\det A\) gives \((q-1)F\ge um^2\).

The time self-pairing \(G_{00}\) is regular at \(Z\). As in the five-rod computation, \(\det G=-1/(y-Z)^2\) gives \(G_{00}(Z)=1/(uq)=1/P(S)\). Its partial fractions summed at \(Z\) and at infinity yield
\[
 1-a^2=Z(1-1/P(S))+\sum_{0<x<Z}\frac{x}{Z-x}(C_x)_{00}.
\]
The left time skew \(j_2=-2h r_L^+b\) follows for any \(k\) from the same first-pole row, since every finite axis transfer fixes the time column. Hence \(j_2b\ge0,\ P(S)\ge1+1/S\), and \(1\ge1-a^2\ge(h+S)/(1+S)>0\). For \(m\ne0\) we now have \(0<F<1\). The same square completion as for five rods gives \(q/u\ge(|m|+\sqrt{1-a^2})^2\), which proves the claim. [Left time skew](five-rod-time-pressure.md) · [Square completion](five-rod-winding-gap.md)

## Positive-length witness and controls

**Exact computation.** A six-rod signed winding-zero witness has \(h=1\), slopes \(0,-1,-2\), lengths \((5,8,8)/67\), and spatial jumps \((-2/67,8/335,2/67)\). Both spins, angular velocities and all time jumps vanish. The fifteen pole skew entries and eight lower gauges vanish. The ten physical residues, doubled and in increasing endpoint order, are
\[
 -737/900,\ -1,\ 1,\ 1675/273,\ -18/5,\ 4,\
 -25/13,\ 16/5,\ -160/21,\ 11/20 .
\]
All six open rods satisfy the determinant signature condition, including both semi-infinite axes. The checker proves this by counting real roots of the signed spectral numerators on each rod and evaluating at one rational interior point. The three products are \(72/5,80/13,88/21\). The final ratio is \(3200/231>9\); the outer Gram determinant is \(-109/140\).

With a single surviving finite axis at \(n=0\), the reference balanced ring has \(m=0\) and \(q=u=4/3\); its product \(16/9\) obeys the same formula. The checker also tests two nonzero spins at a six-rod off-shell point. Its spatial determinant still has the displayed rational form, whereas a physical corner product fails when matrix symmetry and the gauges are dropped. Joint balance for the six-rod sequence \(2,1,0\) remains an open case of this argument. [Exact checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/six_rod_corner_products.py)
