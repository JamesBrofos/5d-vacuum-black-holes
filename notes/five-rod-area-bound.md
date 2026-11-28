# Horizon area required by left-end matching

**Exact original-matrix and limiting argument, independently reviewed.** Write \(h=\lambda_H,d=\lambda_D,e=\lambda_E,Y=h+d,Z=h+d+e\) and use the signed residue normalizations \(\ell=-2r_L^+\), \(H_-=-2r_H^-\), \(p=-2r_D^+\), \(q=-2r_E^+\). Set \(b=f_0^L, c_L=f_1^L, z=f_1^E/e,\gamma=j_2 b\). Throughout assume positive lengths, full spectral symmetry and all eight strict signs. For \(\omega_1\ne0\) the area required by smooth left-end matching satisfies
\[
 0<\omega_1^2\left(\frac{\mathcal A}{2\pi^2}\right)^2
 \le h\ell\le h+\gamma .                                             \tag{1}
\]
At any fixed winding the inferred area therefore tends to zero whenever \(h,d,e\), the four finite jumps and \(j_2\) tend to zero and \(j_1,\omega_1\to1\). This requires neither balance of a corner nor a bound on the second velocity. At winding zero or one, suppose further that both relative mismatches tend to zero and \(\omega_2\to v\), with \(|v|<1\). Then
\[
 \frac{H_-}{h}\to1,\qquad
 \frac{\kappa}{\sqrt h}\to\sqrt{1-v^2},\qquad
 \frac{\mathcal A}{2\pi^2\sqrt h}\to\frac1{\sqrt{1-v^2}}.             \tag{2}
\]
The normalization is \(8M/(3\pi)=1\). These are statements about the area and surface gravity fixed by (41), (295) of the 2020 paper at the left endpoint. [Matching convention and exterior limit](five-rod-extremal-exterior.md)

## The endpoint determinant

In the left adapted frame of (106), (119), (143)–(147) let \(a=(1,0,-b)\), \(l=(0,0,1)\), \(g(y)=a\widetilde F_L(y)a^T\). The first endpoint is at \(y=2k=0\). With \(L_H\) the horizon basis, \(P=X_L^{-1}X_H\), the third row of \((P L_H)^{-1}\) is
\[
  v_H=(-1/y,-\omega_1/y,\omega_2+(b+\omega_1 c_L)/y).
\]
The Gram matrix of \(a,l,v_H\) with respect to \(\widetilde F_L\) has determinant \(-\omega_1^2/y^2\). Indeed the row matrix has determinant \(\omega_1/y\), while the determinant of \(\widetilde F_L\) is −1 since each transition has determinant one. The self-pairings of \(l,v_H\) have residues \(-\ell,-H_-\). Their mixed pairing is regular. In fact \(\widetilde F_L(PL_H)^{-T}=-C Q_{>0}^{T}L_H^{-T}\), where \(Q_{>0}\) is the product of the three remaining transitions, all regular at zero. This also proves regularity of the pairing of \(a\) with \(v_H\). The residue of \(\widetilde F_L\) at zero is \(-\ell(b,c_L,1)^{\otimes2}\), so \(g\) and the pairing of \(a\) with \(l\) are regular. Equating the double-pole coefficients gives
\[
                    \ell H_-g(0)=-\omega_1^2.                        \tag{3}
\]

The [left reciprocal moment](five-rod-extremal-velocity.md) gives \(L=\ell/(1+\ell b^2)=1-z^2/p-1/q\), with \(0<L<1\). The constant polynomial part of \(g\) at infinity is one. Its residue at \(h\) is \(1/(1+\ell b^2)\), by its rank-one time and left-axis components. Its residues at \(Y,Z\) are \(-b^2z^2/p,-b^2/q\), since the time components at these poles vanish. Hence
\[
    g(0)=1-\frac1{h(1+\ell b^2)}+\frac{b^2z^2}{pY}+\frac{b^2}{qZ}. \tag{4}
\]
By (3), \(h^2\ell/H_-=-h^2\ell^2 g(0)/\omega_1^2\), which is the square of the area in (1). The last two terms of (4) are nonnegative, so that \(-hg(0)\le L/\ell\). Finally \(\ell(1-b^2)\le1\) and \(h\ell b^2=\gamma\) by the first time skew. This proves (1). The mass relation gives \(\gamma=1-h-j_1\omega_1-j_2(f_0^D+f_0^E)\to0\).

## The rate on almost balanced data

If both gaps tend to zero, the two corner products diverge with the reciprocal lengths. The signed ratios tend to one, so \(p,q,u=2r_R^-\to\infty\), with \(u/q\to1\). For winding one use the [winding-one contraction](five-rod-one-uniform-rate.md). Writing \(S=d+e\) and \(m=n-1\), the [three-axis contraction](five-rod-zero-sharp-rate.md) gives
\[
 S(u-qz^2)\ge e\{(1+mz)^2-z^2\}\ge-ez^2 .
\]
Thus \(z^2\le u/(q-e/S)\) eventually and \(L\to1\). Since \(b\to v\) and \(1/\ell=1/L-b^2\), one gets \(\ell\to1/(1-v^2)\). Multiplying (4) by \(h\), use \(h/Y,h/Z\le1\) to obtain \(-hg(0)\to1-v^2\). Formula (3), \(\kappa^2=H_-/\ell\) and the matching area now give (2).

The signed winding-zero and winding-one extremal sequences at zero limiting velocity attain (2). [Signed winding-zero branch](five-rod-zero-sharp-rate.md) · [Winding-one Lean sequences](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/lean/BlackLens/FiveRodExtremalSequences.lean) On the three-rod equally rotating Myers–Perry control the area tends instead to \(\pi^2\), because the second spin persists. On the balanced winding-zero ring at \(h=3/7\) the matching formula gives \((\mathcal A/2\pi^2)^2=3/49\). These comparisons test the scope of the collapse and the time normalization. [Exact original-matrix checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_area_bound.py)

An independent Taylor calculation around the positive-length winding-zero control, with \(j_1=j_2=s\), checks the mixed time contributions. It gives \(b'(0)=35/24\), \(\omega_1'(0)=9/14\) and \(g(0)=-135s^2/224+O(s^4)\). The residues of \(g\) at \(Y,Z\) have second-order coefficients \(-175/1728,-245/432\). At the balanced ring the 2020 paper's (257), (260) and (41) independently give the quoted normalization.
