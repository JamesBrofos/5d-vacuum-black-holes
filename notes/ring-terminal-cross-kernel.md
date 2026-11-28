# Pairing the first finite axis with the last three spatial rows

Consider any signed, one-sided index-zero diagram with at least two finite axes. Orient the horizon neighbor as \(A_1=L=(0,1)\). Suppose the last two corners balance, so that their finite directions can be written \(D=(1,1), E=L\) after an angular reflection. The complementary axis on \(E\) is \(R=(1,0)\). Use the cumulative lengths \(s,S=s+e\), nodes \(Y=h+s,Z=h+S\), and balanced residue magnitudes \(r=\sqrt{P(s)},q=\sqrt{P(S)}\). Set \(z=f_1^E/e\in(1/2,1)\), \(B=1-z^2\) and \(J=z(2-z)\). Let \(m_i\) be the mixed \(L,A_1\) upper masses with their negative pole sign removed. Define
\[
      m=m_Z,\qquad t=-m_Y/z,\qquad
      \Lambda_h=sr t+z(Sq m-e),\qquad
      \Lambda_0=Yr t+z(Zq m-e).
\]
The parameter \(t\) is a measured mixed amplitude. For six rods in the returning chart it equals the middle angular jump divided by its length. The following argument does not assume this interpretation for a longer prefix. [Angular transfer and projected masses](ring-exterior-duality.md) The pressure and balance statements assume primitive axes with unit determinant at every ordinary junction, as required by smoothness.

The two terminal balances imply \(\gamma>0\) by the [weighted spin estimate](ring-terminal-weighted-spin.md), so the horizon factors below are nonzero. Write \(T=\ell H_+,\ \kappa=H_-/H_+,\ U=h+\gamma\), with \(\gamma=j_2 f_0^L>0\). At full balance both readings obey
\[
 \begin{aligned}
  \Lambda_h^2&\le T\kappa\gamma\min\{srJ-SqB,\ e(Sq-e)B/Y\},\\
  \Lambda_0^2&\le (TU/\kappa)\min\{YrJ-ZqB,\ e(Zq-e)B/s\}.
 \end{aligned}                                                     \tag{1}
\]
The first inequality continues to hold with only the last two balances. Without total balance replace \(TU/\kappa\) by \(hR_-\) in the second. The quantities on the right are nonnegative. The upper bound \(srJ-SqB\) is strictly less than \(sr(2z-1)\), since \(S q>s r\) by strict increase of \(l^2P(l)=l^2+l+\gamma l/(h+l)\).

## Native contraction

The affine kernel for the terminal rows \((D,E,R)\) is
\(v(y)=(y-Y,ez-(y-Y),Z-y)^T\). For the sum of residues \(A\) strictly below \(Y\), the [terminal three-row identity](six-rod-terminal-zero.md) reads
\[
 \Phi(i,j)=v(i)^T A v(j)
 = rJ(Y-i)(Y-j)+B[e^2-q(Z-i)(Z-j)]
 =\sum_{x<Y}(i-x)(j-x)\beta_x ,
\]
where \(\beta_x=v'^TC_xv'\), \(\beta_0\le0\) and all remaining \(\beta_x\ge0\). The mixed pairing of \(A_1\) with these three later rows has no residue at any ordinary node strictly below \(Y\). At each such node the two rows lie on opposite sides. At infinity its first coefficient is \((-1,-1,0)\). At \(Y\) its three residues are \((rt,0,0)\), using the upper native \(D\) pivot and the left upper projection \(z/\sqrt r\). At \(Z\) they are \(-qm(1-z,1,0)\), from the upper \(E\) pivot. Thus the sum of its earlier residues contracted with \(v(i)\) equals
\[
                   (Y-i)rt+z[(Z-i)qm-e].
\]
At \(i=h\) this kills the native lower square at \(h\); at \(i=0\) it kills the square at zero. The first axis has respective diagonal residues \(-H_-j_2^2/h^2, R_-\) there. Squaring the two cross contractions gives
\[
          -h\beta_0=\Lambda_h^2/(T\kappa\gamma),\qquad
           h\beta_h=\Lambda_0^2/(hR_-).
\]
Indeed \(j_2^2=T\gamma U\), \(H_+=h/U\); at full balance \(hR_-=TU/\kappa\). The bounds in (1) now follow from four sums of nonnegative terms. The two differences \([\Phi(0,h)-\Phi(h,h)]/h\) and \([\Phi(0,0)-\Phi(0,h)]/h\) bound \(-h\beta_0, h\beta_h\) from above because the other ordinary nodes satisfy \(x>h\). The contractions \(-\Phi(h,Y)/Y\) and \(-\Phi(0,Y)/s\) give the other two bounds because those same nodes satisfy \(x<Y\). This proof allows any number of intermediary nodes.

In fact the quadratic kernel
\[
 \Phi(i,j)+\frac{ij\Lambda_h^2}{hT\kappa\gamma}
       -\frac{(i-h)(j-h)\Lambda_0^2}{h^2R_-}
   =\sum_{h<x<Y}(i-x)(j-x)\beta_x
\]
is positive semidefinite. In particular its determinant on \((i,j)\in\{0,h\}^2\) is nonnegative; with a single intervening ordinary node it is zero.

## Reading the same contraction in the time coordinates

Write \(\omega=\omega_1,\ \alpha=-f_0^R,\ \delta=1-\alpha\omega,\ f=f_0^E\). The lower projections give \(t=-r(\omega f+\delta z)\) and \(m=q\delta\), independent of prefix length. Since \(S q^2-s r^2=e(1-\gamma/(YZ))\), they imply exactly
\[
      \Lambda_h=-s r^2\omega f-ez[\alpha\omega+\gamma\delta/(YZ)].
\]
Let \(K_Z=w_Z/c_Z\) for the upper shifted horizon and left axial amplitudes. The [two-spin final time recurrence](ring-terminal-weighted-spin.md) equivalently gives \(\Lambda_h=-(e/Y)j_2(\omega+zK_Z)\). Inserting this reading in (1) bounds the signed correction to the final time jump without estimating any intermediate angular jump. Neither reading alone fixes the sign of \(t\) at more than six rods.

The [exact checker](../scripts/ring_terminal_cross_kernel.py) evaluates the original mixed and diagonal LT matrix residues, the two isolated horizon squares, their remaining positive moments, and the affine time identity with the four end magnitudes kept separate. The rational static controls have six, eight and ten rods, including nonempty earlier ordinary support. There are three interval-certified rotating six-rod controls with both spin components nonzero. Each sign choice of the regular four-rod Pomeransky–Sen’kov data has just one ordinary node, so this terminal triple is absent.

## The replacement for the single earlier mass

Let \(V=R+\omega_1 t_R\) be the shifted right exterior axis, with ordinary lower signed amplitudes \(V_i\). At each earlier ordinary pole \(h<x_i<Y\), let \(d_i\) denote the projection of \(v'\) on its lower square in the terminal triple, so \(d_i^2=\beta_i\). Use the same orientation in both readings and set \(a_i=V_i d_i\). Then
\[
 \sum a_i=m+(1-z)t,\qquad
 \sum (Y-x_i)a_i=e(1-m),\qquad
 \sum (x_i-h)a_i=Sm+s(1-z)t-e .
\]
The \(V\) row kills both horizon poles. Its \(1/y\) coefficients against \(v'\) and \(v(Y)\) are zero and \(e\), respectively, from their first angular components. At \(Y\) the lower \(E,R\) projections, divided by the native \(E\) pivot, are \((1,-z)\); the \(V\) projection is \(t/\sqrt r\). At \(Z\) only the lower \(R\) projection remains, and its mixed \(R,V\) mass is \(m\). These give the first two equations. Taking their difference gives the third. With one earlier ordinary pole \(X=Y-b\) the second equation becomes \(b[m+(1-z)t]=e(1-m)\), the six-rod formula.

The earlier weights can have either sign even on genuine signed, rotating seven-rod input. For the certified \(L,(1,0),(1,1),L\) chain at \(h=1/100\) they lie in \((0.5427,0.5428)\) and \((-0.0661,-0.0660)\), respectively, with \(\sum(x_i-h)a_i<0\). The other certified chain \(L,(1,2),(1,1),L\) at \(h=1/25\) has both weights strictly positive. These controls are unbalanced. [Interval-verified native geometries](../scripts/ring_terminal_cross_kernel.py)

For a sign-independent bound apply Cauchy–Schwarz to \(a_i\) with weights \(x_i-h\) and \(x_i\). Put \(w=\omega_1^2\) and assume full balance. The lower interpolation moments of the [exterior dual pair](ring-exterior-interpolation.md) give
\[
 \begin{aligned}
 [m+(1-z)t]^2 &\le [w+T/\kappa-t^2/(sr)-m^2/(Sq)]
                  [srJ-SqB-\Lambda_h^2/(T\kappa\gamma)],\\
 [m+(1-z)t]^2 &\le [w+T\kappa-t^2/(Yr)-m^2/(Zq)]
                  [YrJ-ZqB-\kappa\Lambda_0^2/(TU)] .
 \end{aligned}
\]
Both factors in each product are nonnegative sums after the two explicit terminal terms and the appropriate horizon square have been removed. With just one earlier ordinary node both inequalities become equalities; no individual mixed-weight sign is required.
