# The shrinking-circle spin must be smaller than both exterior spins on a balanced split ring

**Hand proof independently reviewed.** Use the signed, mass-normalized single-horizon rod system with primitive generators, unit determinant at every ordinary corner, positive lengths and at least one finite axis on each side. Let \(v=(m,n)\) be an oriented primitive horizon-neighbor direction, common to both sides at index zero. If every ordinary corner balances, then
\[
              |J|<\min(|j_1|,|j_2|),\qquad J=m j_1+n j_2 .
\]
Consequently the common horizon axis cannot be parallel to either exterior axis, at any rod count. If both \(m,n\) are nonzero, then \(m j_1\) and \(n j_2\) must have opposite signs. With a solitary right axis \(v=(b,1)\), only the interval
\[
 (|b|-1)|j_1|<|j_2|<(|b|+1)|j_1|,\qquad |b|\,|j_1|<2|j_2|
\]
survives. This permits cancellation in a nonparallel horizon direction and does not exclude every split ring. The four-rod black ring has no finite axis on one side.

## The weighted shifted-time bound with all distant poles

Put the four end coordinates at \(0,d,Y=d+h,Z=d+h+e\) as in the [solitary-axis obstruction](ring-split-solitary-parallel.md). Denote the positive balanced doubled end magnitudes by \(P,q\), the left exterior time reading by \(\beta=f_0^L\), and the common exterior determinant by \(T\). Write \(u_x,c_x\) for the left exterior time and angular real residue amplitudes, with \(u_x=0\) on \(x>Y\). At the first node \((u_0,c_0)=\sqrt P(\beta,1)\). Set \(K=P\beta^2\), \(E=\sum_{x\le d}(Y-x)u_x^2\) and \(U=E-YK\). The [shifted-time value](split-ring-outer-corners.md) now retains every far angular weight:
\[
 G:=\sum_{0<x\le d}(Y/x-1)(u_x-\beta c_x)^2
 =1-\beta^2+\beta^2\sum_{x>Y}(1-Y/x)c_x^2-Y(1-P^{-2}).
\]
The native [Gram inequality](ring-interior-split.md) gives \(T+\sum_{x>Y}c_x^2\le1\). Hence \(0\le G<1-C^2\), where \(C=|\beta|\sqrt T<1\). Strictness follows from \(Y>0,P>1\). Since \(E-\beta j_2\) is the sum of \((Y-x)u_x(u_x-\beta c_x)\) over \(0<x\le d\), weighted Cauchy gives
\[
                  |E-\beta j_2|\le\sqrt{d U G}.
\]
The [exterior spin moment](general-exterior-spin.md) fixes the sign of the mixed sum. Other than \(P^2\) at the first node and \(P\) in \(K\), these identities hold off balance using the measured pressure product and outgoing magnitude in those places.

## Comparison with either exterior angular momentum

Suppose \(|j_2|\le |J|\). Write \(N=|J|/\sqrt T\). The [repeated-row budget](ring-split-repeated-axis.md) gives \(N\le1/2\). The reflected [terminal determinant inequality](ring-interior-split.md) gives \(T<1-1/P\). The [exterior spin lower bound](general-exterior-spin.md) then implies
\[
       Y^2(P-1)\le j_2^2\le J^2\le T/4<(P-1)/(4P).
\]
The left corner pressure gives \(d(P^2-1)\ge1\), so \(P^2-1>2\sqrt P\). In particular \(P>3/2\), since on \(1<P\le3/2\) the left side is at most \(5/4\) and the right side exceeds two. The left exterior angular estimate gives \(K\ge P-1>1/2\). In fact \(C^2=(K/P)T<K(P-1)/P^2\le K^2/P^2\), so \(C<K\).

Write \(x_*=h u_d^2\), and \(S=U-x_*\ge0\). Then \(N^2=x_*(x_*+h C_L)\), with \(h C_L\le h(1+K)+S\). Arithmetic–geometric mean gives \(N\le U+h(1+K)/2\). Now \(|\beta j_2|\le C N\), and \(2K>C(1+K)\): for \(K\le1\) this uses \(C<K\), while for \(K\ge1\) it uses \(C<1\). Consequently
\[
        E-|\beta j_2|\ >\ dK+(1-C)U .
\]
If \(U=0\), this contradicts the preceding Cauchy upper bound. If \(U>0\), the square of the right side is at least \(4dK(1-C)U>d(1-C^2)U>dGU\), since \(4K>2>1+C\). This proves \(|j_2|>|J|\). Reflect the argument to prove \(|j_1|>|J|\). The sign and interval conclusions follow by primitive integer arithmetic.

The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_spin_cancellation.py) reconstructs the two reflected shifted-time budgets, their entire remote sums, the weighted mixed-spin Cauchy inequality and the measured horizon-root bounds on signed split controls. It includes a seven-rod control with two nonzero remote squares in one angular row, and the signed rotating six-rod interval control.
