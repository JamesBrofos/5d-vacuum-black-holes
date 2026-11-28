# An obstruction when a solitary finite axis repeats the opposite exterior axis

**Independently reviewed hand proof.** In the mass-normalized, signed single-horizon rod system assume primitive angular generators, smooth lattice junctions and positive lengths. Suppose that there are one or more finite axes on the left of the horizon, exactly one finite axis on the right, and that the right finite axis and the two horizon neighbors have direction \(L=(0,1)\) after orientation. Then the ordinary corners cannot all balance. Both angular momenta and all finite potential jumps are unrestricted. Reflection gives the corresponding exclusion for a solitary left finite axis. This removes the entire zero-winding singleton subclass of the six-rod split diagrams, at every positive horizon length.

Use coordinates \(0,d,Y=d+h,Z=Y+e\) at the two exterior and two horizon endpoints. The common positive residue magnitudes at the exterior corners, under the supposed full balance, are \(P,q\), respectively, in the doubled spectral variable. Write \(\beta=f_0^L\), \(K=P\beta^2\), and let \(T\) be the common normalized exterior determinant. We use three previously established consequences:

* The [two exterior bounds](split-ring-outer-corners.md) give \(|P-q|>1\), \(K\ge P-1+P/(q-1)\). If \(P>q\), then \(P>2\) since \(q>1\). If \(q>P\), the [smaller residue bound for a solitary axis of slope zero or one](ring-split-repeated-axis.md) also gives \(P>2\). Hence \(K>1\) in either case.
* The [exterior determinant bound](ring-interior-split.md) gives \(T<1-1/q\).
* For the left time measure \(u_x^2\) and angular projections \(c_x\), the [exterior mass and spin moments](ring-split-collapse.md) are \(E_L=\sum_{x\le d}(Y-x)u_x^2\) and \(j_2=\sum_{x\le d}(Y-x)u_xc_x\), with \((u_0,c_0)=\sqrt P(\beta,1)\). Only the absolute value of the spin is needed if a row is oriented oppositely.

## The remote pole and the shifted time row

The upper residue of the left angular row at the last corner is \(-1/q\), by the native mixed \((L,E)\) residue there. There are no other ordinary nodes beyond \(Y\). The [shifted left time row](split-ring-outer-corners.md), evaluated at its first corner, therefore gives the nonnegative quantity
\[
 G:=\sum_{0<x\le d}(Y/x-1)(u_x-\beta c_x)^2
  =1-\beta^2(1-e/(Zq))-Y(1-P^{-2}) .
\]
It follows that \(G<1-\beta^2T=1-C^2\), where \(C=|\beta|\sqrt T<1\). Set \(U=E_L-YK\ge0\). In \(E_L-\beta j_2\) the contribution from the first node vanishes. Applying Cauchy–Schwarz to the other time poles gives
\[
           |E_L-\beta j_2|^2\le d U G .
\]
Indeed their remaining time mass is exactly \(U\), and \(Y-x=x(Y/x-1)\le d(Y/x-1)\) at each such pole. This step retains the size of the shifted time row at the horizon-adjacent pole as well as at any intervening ordinary poles.

## The common horizon direction

Let \(x_L=h u_d^2\) and \(S=U-x_L\) be the left interior ordinary time mass. The [native repeated-row identity](ring-split-repeated-axis.md) under full balance gives
\[
 N=|j_2|/\sqrt T,\quad N^2=x_L(x_L+h C_L),\qquad
 C_L=1+K+\sum_{0<x<d}u_x^2 .
\]
Since every interior distance \(Y-x\) is at least \(h\), \(h C_L\le h(1+K)+S\). Thus
\[
     N\le x_L+[h(1+K)+S]/2\le U+h(1+K)/2 .
\]
The first inequality is the arithmetic–geometric mean applied to the two factors of \(N^2\). As \(K>1\), \(C<1\),
\[
 E_L-|\beta j_2|\ge (1-C)U+dK+h[K-C(1+K)/2]\ge (1-C)U+dK .
\]
If \(U=0\), this contradicts the shifted-time bound immediately. Otherwise arithmetic–geometric mean gives
\[
  |E_L-\beta j_2|^2\ge 4(1-C)U dK
              >(1-C^2)Ud > G U d,
\]
as \(4K>1+C\). This is the required contradiction. The solitary right axis is used to read the entire remote squared angular weight as \(1/q\); the parallelism is used to identify the repeated-row momentum with \(j_2\). The balanced four-rod ring has no first ordinary node on the left and so supplies no \(K\) of the stipulated kind.

The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_solitary_parallel.py) reconstructs the solitary remote weight, the full shifted-time identity and the weighted Cauchy bound from the signed matrices. It checks static six-rod and rotating five-rod split controls and the genuine four-rod balanced family. It also checks the normalized radical majorant at repeated horizon generators and the scalar contradiction.

## No collapse at any spin when the solitary axis repeats the left exterior

**Independently reviewed hand proof.** Suppose the common horizon generator and the solitary right axis are \(L=(0,1)\). No sequence of signed data with all ordinary relative mismatches tending to zero can have \(Z\to0\). The finite left list can have any fixed positive size.

In fact the left shifted-time value has just one remote axial square whenever the right list is a singleton, of any slope. Its weight in the left angular row is \(c_Z^2=1/q\), with \(q=-2r_E^+\), even before balance. The [shifted time identity](split-ring-outer-corners.md) then reads
\[
 Y(1-1/\pi^2)+\sum_{0<x<Y}(Y/x-1)(u_x-\beta c_x)^2
 =1-t\left(1-\frac e{Zq}\right).
\]
In particular for a near-balanced collapse we have \(q/u\to1\), \(qu\ge1+1/e\), so \(q\to\infty\) and \(t\le1+o(1)\). The exterior angular lower bound gives \(t\to1\). The spin projection gives \(E_L-|j_2|\to0\).

Now impose \(b=0\). The left budget has \(N_L\ge|j_2|-o(1)\), so \(Y\ell t\to0\) and \(Y\pi\to0\). Retain the right horizon atom in the left corner pressure:
\[
 d(\pi^2-1)=1+\frac{x_R}{Y}+\frac{Wus}{Z}.
\]
In particular \(x_R\le dY\pi^2\le(Y\pi)^2\to0\). By the concentration argument \(h/W\to0\), whence \(h C_R=h(1+us)\to0\) as \(Wus\le1\). Thus \(N_R^2=x_R(x_R+hC_R)\to0\), and \(|j_2|\le(1+o(1))N_R\to0\). This contradicts the already established \(\liminf E_L\ge1/4\).

Independent review also replayed the signed rotating six-rod control in [the smaller-side data](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/ring-scalar-smaller-side.json) at \(h=10^{-5}\). The native shifted-time identity, mixed spin moment, distant angular weight, two off-balance horizon radicals and short-side pressure have residual enclosures inside \(\pm 10^{-35}\). The weighted Cauchy inequality has positive slack between \(7.92546\times10^{-9}\) and \(7.92547\times10^{-9}\).
