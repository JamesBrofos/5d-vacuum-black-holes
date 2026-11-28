# Repeated horizon generators in a split ring

**Status.** The common-row transport, the two singleton placement estimates, the all-count projected-spin budget and the final smaller-residue exclusion passed independent review. Exact checks include rotating signed data with both singleton-slope signs, the two-spin balanced ring and multiple-axis unbalanced controls.

In the signed native single-horizon system let the two horizon neighbors be \(D,E\), oriented to have the same primitive generator \(v=(v_1,v_2)\). Write \(A<B\) for the horizon endpoints, \(h=B-A\), and \(J=v_1j_1+v_2j_2\). The indices of all rows below refer to the physical rods. The left and right lists can have any length.

**Native mixed moment.** Denote the transported native rows of \(D,H,E\) by \(a_D,a_H,a_E\). They satisfy
\[
 (y-B)a_E-(y-A)a_D=J a_H.
\]
One can take \(D\) as the reference rod. Multiply the two horizon transitions in the inverse direction, as in LT (106), (119), (143)–(147). The canonical horizon generator is \(g=(1,\omega_1,\omega_2)\). The rank-one horizon change has column \((1,-j_1,-j_2)^T\), whose contraction with the spatial row \((0,v_1,v_2)\) is \(-J\). The upper adapted axis matrix on the right and its counterpart at \(D\) supply the factors \(y-B,y-A\). Common preceding transitions multiply every row on the right by the same matrix. Thus the [one-sided row identity](ring-interior-one-side.md) extends to both populated sides and to every primitive common direction.

Write \(D_x,E_x,H_x\) for the real square-root residue components on these rows, with the native sign kept outside. At \(x<A\) all three rows see a common positive lower square, at \(x>B\) a common negative upper square. Their signs within each real column can be chosen together. The mixed \((D,E)\) residues at \(A,B\) vanish since these nodes separate the rods. The coefficient at infinity is \(v_1^2-v_2^2\). Hence
\[
 \sum_{x<A} D_x E_x-\sum_{x>B}D_x E_x =v_1^2-v_2^2,
 \qquad (x-B)E_x-(x-A)D_x=J H_x.
\]
At \(J=0\) the lower product equals \((A-x)D_x^2/(B-x)\), and the upper product equals \((x-B)E_x^2/(x-A)\). Every term in either of these two sums is nonnegative, for both signs of the generator. [Original two-sided mixed residue and infinity moments](general-index-form.md)

## Two nonzero angular momenta and one finite axis on the smaller side

Suppose the right list has exactly one finite axis \(E=L=(0,1)\) and the left list is nonempty. At index zero orient its last finite axis \(D\) as \(L\). Set the outer left node to zero, the lower and upper horizon nodes to \(d,Y=d+h\), and the outer right node to \(Z=Y+e\), where \(e=\lambda_E\). Put \(W=h+e\), \(s=(f_0^R)^2\), \(u=2r_R^-\), \(q=-2r_E^+\), \(R_- =2r_E^-\), and \(H_-=-2r_H^-\).

**Exact short-side time identity.** The lower E residue at the upper horizon endpoint contributes \(j_2^2/(h^2R_-)\) to the right exterior time diagonal. Indeed the mixed \((E,t_R)\) moment can have poles only at \(d,Y\). Earlier ordinary nodes have zero right exterior time component, and the final node separates the two rods. Its coefficient at infinity vanishes. At \(d\), the repeated-row relation gives the lower E component as \(-j_2/h\) times the native H component. The right exterior time component has absolute pivot \(1/H_-\), so the absolute mixed residue there is \(|j_2|/h\). The residue at \(Y\) is its negative. Since the E diagonal there is \(R_-\), the claim follows by rank one. At \(Z\) the right time weight is \(us\). Hence
\[
 H_-^{-1}=1+us+\frac{j_2^2}{h^2R_-},\qquad
 (1+us)R_-H_-+\sum_{x<d}E_x^2=q-1 .
\]
For the second identity, sum the E diagonal. Its lower horizon contribution is \(-H_-j_2^2/h^2\), its upper horizon and terminal contributions are \(R_-,-q\), and its infinity coefficient is \(-1\). On the balanced four-rod ring the sum is empty. [Horizon pivots](../lean/VacuumBlackHoles/GeneralTimePivotNative.lean) · [Time pole support](general-exterior-spin.md)

**Restriction using just the two exterior balances.** Let \(P\) be the common magnitude at the left exterior and assume \(u=q\) at the right. Define
\[
 M=d(P^2-1),\qquad U=M-1-\frac WZ q s.
\]
The left exterior corner pressure is determined by the two right time weights just computed, so \(U=j_2^2/(hYR_-)\). At right balance the common exterior determinant is \(T=R_-H_-\). Substitution of the preceding mass identity gives
\[
 \frac{j_2^2}{Y^2} = T\, U\left[U+\frac hY(1+qs)\right].
\]
Under the left exterior balance the [exterior spin inequality](general-exterior-spin.md) gives \(j_2^2/Y^2\ge P-1>0\). In particular \(U>0\). Since \(YW-hZ=de>0\), the second factor is at most \(M-1+h/Y\), and \(U\le M-1\). The [strict exterior determinant inequality](ring-interior-split.md) gives
\[
 \boxed{\quad P-1 < (1-1/q)(M-1)(M-1+h/Y).\quad}                 \(1\)
\]
The estimate concerns genuine two-spin data. It excludes the scalar comparison point \(P=100,q=2,d=1/3000,h=1/100000,e=1/2\), independently of both angular momenta and all potential jumps. Indeed even the upper bound \((M-1)M<8\) is less than \(99\). The statement concerns the layout with the solitary axis on the smaller-residue side.

Here is a uniform consequence in this layout. If \(P>q\), the [exterior comparison](split-ring-outer-corners.md) gives \(q<P-1\), \(Y(P+1)<e/Z<1\), and \(qs\ge q+q/(P-1)-1\). Write \(u_*=P-1>q>1\). Then \(M<u_*\), \(h/Y<1-M/u_*\) and \(W/Z>M/u_*\). Thus
\[
 U < M-1-(M/u_*)qs < u_*-q,\qquad
 U+h(1+qs)/Y < u_*-1 .
\]
For the first bound, positivity forces \(qs<u_*\), so \(M(1-qs/u_*)<u_*-qs\). Consequently \(u_*<(1-1/q)(u_*-q)(u_*-1)\le(\sqrt{u_*}-1)^2(u_*-1)\), by arithmetic–geometric mean. After division by \(u_*\), the upper bound is \((1-1/\sqrt{u_*})^2(u_*-1)\), increasing on \(u_*>1\) and at most \(3/4\) on \(1<u_*\le4\). Hence \(P>5\).

A rational horizon bound follows directly from (1). Using \(1-1/q<1-1/u_*\) and \(M-1+h/Y<M(1-1/u_*)\) gives
\[
     u_*^3 < (u_*-1)^2 M(M-1).
\]
If \(h\ge 1/18\), \(Y(P+1)<1\) implies \(M<u_*(16-u_*)/18\), with \(4<u_*<16\). As \(M>1\), the last two bounds require negativity of the polynomial
\[
   18^2\,[u_*^3-(u_*-1)^2 m(m-1)]/u_*,\qquad m=u_*(16-u_*)/18 .
\]
It is positive on \([4,16]\), as the accompanying exact rational Sturm count verifies. Thus \(h<1/18\). Both this bound and \(P>5\) require only the two exterior balances and the physical angular lattice. The [independent two-sided time budget](ring-time-budget.md) gives the uniform \(h<1/20\) in every split placement. Retaining both farthest pressure contributions improves this to \(h<1/50\). [Combined exterior bound](ring-split-pressure-budget.md)

**One right finite axis.** Suppose \(E=L=(0,1)\) is the only finite axis on the right, its length is \(e\), and \(j_2=0\). Write \(q=-2r_E^+\) and, if the left list is nonempty, \(l=\lambda_D\) and \(p=2r_D^-\). The last right node and the nearest left ordinary node have native squares \(q,p\) respectively. Therefore
\[
 \frac{e}{e+h}q=1+\sum_{x<A}\frac{A-x}{B-x}D_x^2
    \ \ge\ 1+\frac{l}{l+h}p.
\]
For the singly spinning four-rod ring the sum is empty and \(qe/(h+e)=1\) identically. The genuinely two-spin ring obeys the mixed identities above with its \(JH_x\) term.

This zero-spin specialization describes signed, possibly unbalanced spectra. A split chain with \(j_2=0\) already fails left exterior balance by the [exterior spin obstruction](general-exterior-spin.md). For a near-balance diagnostic, suppose the measured \(p-q+1\) is at least \(c>0\), and the relative mismatch at the corner preceding \(D\) is at most \(\delta<1\). Its unit pressure product gives \(p\ge\theta\sqrt{1+1/l}\), where \(\theta=\sqrt{(1-\delta)/(1+\delta)}\). The mixed estimate gives \(l<(q-1)h/c\) and hence
\[
  \sqrt l<(q-1)\left(1+\frac{q-1}{c}\right)h/\theta .
\]
This estimate requires positive measured separation and holds without exact exterior balance.

The exact checker verifies the transport relation with symbolic velocities, angular momenta and finite jumps, the mixed moment on the balanced singly and doubly spinning four-rod rings, and its split signs and weights on signed, unbalanced six- and eight-rod controls. At the six-rod control the two sides of the single-right formula are \(627/515=1+112/515\). [Original-matrix checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_repeated_axis.py)

## The scalar target with the solitary axis on the other side

The same two-spin calculation can also test a solitary finite axis with *nonzero* slope. Orient the diagram so the solitary right axis and its left horizon neighbor have direction \(v=(b,1)\), and use the same length, residue and time notation as above. Let \(J=bj_1+j_2\). The repeated-row argument gives the same right time weight \(k^2=J^2/(h^2R_-)\) at \(Y\). Under both exterior balances,
\[
 C=1+qs,\quad U=M-1-Wqs/Z,\quad
 N^2=U(U+hC/Y),\quad J^2/Y^2=TN^2.
\]
Here \(N\) is nonnegative. At the terminal node the time–right-axis cross residue is a real \(c_0\) with \(c_0^2=q^2s\). At \(Y\), take the signed right time and right axis projections \(k,c\), respectively. The right exterior time/axis moment eliminates the lower horizon cross term. Earlier ordinary nodes have time component zero and nonnegative spatial squares. The angular moment at infinity therefore gives
\[
 0\le 1-q-c^2+\frac{(c_0+kc)^2}{C+k^2}
    =1-\frac{q}{C}-\frac C{C+k^2}
       \left(c-\frac{k c_0}{C}\right)^2 .
\]
Reflection of the [exterior spin moment](general-exterior-spin.md) gives \(|j_1|=|W c_0+hkc|\), since the only right time weights have distances \(W,h\) from the lower horizon. Completing the square above, using \(hk^2=YU\), yields
\[
 \frac{|j_1|}{Y}\le
 q\sqrt{s}\left(\frac WY+\frac UC\right)
 +N\sqrt{(1-q/C)/C}
 \le\frac{(M-1)(1+e/Y)}{\sqrt{s}}+\frac{N}{2\sqrt q}.
\]
The second inequality uses \(U\ge0\), \(q s W/Z\le M-1\) and \(q(C-q)/C^2\le1/4\). The two exterior angular estimates give \(s\ge s_0=1+1/(P-1)-1/q>0\). Both factors of \(N^2\) decrease with \(s\), as \(YW>hZ\). Put \(U_0=M-1-Wqs_0/Z\); if \(U_0<0\) the datum is excluded. Otherwise put \(N_0=\sqrt{U_0(U_0+(h/Y)(1+qs_0))}\). By \(T<1-1/q\), \(|j_2|\le |J|+|b||j_1|\), and the left exterior spin lower bound,
\[
 \boxed{\quad
 \sqrt{P-1}\le
 \left(\sqrt{1-1/q}+\frac{|b|}{2\sqrt q}\right)N_0+
 \frac{|b|(M-1)(1+e/Y)}{\sqrt{s_0}} .
 \quad}                                                          \tag{2}
\]
There is no restriction on the time jumps in (2).

For the reflected six-rod realization of the scalar point, take \(P=2,q=100,d=1/2,e=1/3000,h=1/100000,|b|=1\). Then \(s_0=199/100\), \(U_0=109109/300206\), \(N_0<3/8\) and \((M-1)(1+e/Y)/\sqrt{s_0}<3/8\). The right side of (2) is less than \((1+1/20)(3/8)+3/8=123/160<1\). Together with (1), this excludes the scalar target with either possible horizon placement on its six-rod path, even if the exterior time readings are allowed to vary. The estimates do not exclude all six-rod lengths.

## Spin in the common horizon direction for any fully balanced ring

Suppose every ordinary corner balances, and orient the two primitive horizon neighbors to agree, with common generator \(v\) and \(J=v\cdot j\). No finite rod count or placement is fixed. Write \(D_+=-2r_D^+\), \(R_-=2r_E^-\), and \(T=D_+H_+=R_-H_->0\), as the products of ordinary corner ratios are both one. For the two nonnegative [exterior time measures](ring-time-budget.md) define
\[
 C_L=1+\sum_{x<A} a_x,\qquad C_R=1+\sum_{x>B} b_x,\qquad
 \mathcal E=\sum_{x<A}(A-x)a_x+\sum_{x>B}(x-B)b_x.
\]
The sums range over ordinary nodes. Then
\[
             \boxed{\quad \mathcal E+\sqrt{h^2+4J^2/T}\ \le\ 1.\quad}        \tag{3}
\]
At split exterior balances, \(\mathcal E\ge dP(f_0^L)^2+e q(f_0^R)^2\), with \(d,e\) the two total finite lengths. In particular every such ring must have \(|v\cdot j|\le\sqrt{T(1-h^2)}/2\). This controls the angular momentum in the shrinking horizon circle rather than the norms of the two momenta separately.

The short-side computation of the horizon-adjacent time poles works in both directions for arbitrary lists: the mixed \((E,t_R)\) entry still has possible poles only at \(A,B\), since \(E\) is the first right rod and \(t_R\) has zero component at every node strictly to the left of \(A\). Thus \(b_B=J^2/(h^2 R_-)\). Applying the row identity to \((D,t_L)\) gives \(a_A=J^2/(h^2 D_+)\) by the same support and sum argument. This includes exterior horizon neighbors. Define \(x_L=h a_A\), \(x_R=h b_B\). The normalized horizon time moments give \(H_+^{-1}=C_L+x_L/h\) and \(H_-^{-1}=C_R+x_R/h\). Full balance consequently gives
\[
        x_L(x_L+hC_L)=J^2/T=x_R(x_R+hC_R).
\]
The time budget reads \(1+h=\mathcal E+(x_L+hC_L)+(x_R+hC_R)\). The two nonnegative roots just determined give \(x_i+hC_i=(hC_i+\sqrt{h^2 C_i^2+4J^2/T})/2\). Each \(C_i\ge1\). Replacing both by one proves (3). If some ordinary time weight is positive, the substitution is strict since \(h>0\). At a split exterior balance both terminal time weights are positive. [Equality of the two exterior determinants](general-exterior-equality.md)

On signed data without full balance the same argument yields the exact mass formula with the distinct products \(T_L^0=D_+H_+\) and \(T_R^0=R_-H_-\) in the respective radicals. The checker verifies that identity on the off-balance six- and eight-rod controls and the singly and doubly spinning balanced four-rod family members. The single-right controls are included in (3).

## A pressure interval excluded for a solitary axis of slope zero or one

Assume full balance, both finite lists nonempty, and one right finite axis with \(v=(b,1)\), \(|b|\le1\). If the right exterior has the larger magnitude \(q>P\), then \(P>2\). This excludes every choice of lengths and both spins whenever the smaller residue is at most two in this placement.

Retain the notation of (2) and put \(u=P-1\), \(V=M-1\), so \(d=(1+V)/[u(u+2)]\). The time budget provides an additional inequality on \(N\). Its left-hand mass is at least \(dP(f_0^L)^2+h(C_L-1)+x_L\). Its right-hand mass is exactly \(Wqs+YU\) because the right list is a singleton. The derivation of (3) gives \(x_L+hC_L\ge |J|/\sqrt T =YN\). Therefore
\[
 1\ge dP(f_0^L)^2+Wqs+YU+YN
    \ge d\,[u+P/(q-1)+V+N] .
\]
The second inequality uses \(Wqs+YU=YV+Wqs e/Z\) and the exterior angular lower bound. Since \(q>P+1\) gives \(qs>1\), \(2(W/Z)qs>(h/Y)(1+qs)\). Arithmetic–geometric mean applied to \(N^2=U(U+hC/Y)\) gives \(N<V\). Write \(S=V+N\). Then
\[
 (1+S/2)[u+(u+1)/(q-1)+S]<u(u+2),\qquad S<u.
\]
Indeed the first bound follows from \(V>S/2\), and substitution of \(S=u\) would violate it.

For a contradiction suppose \(0<u\le1\). By reflection the strict exterior determinant bound also gives \(\sqrt T<\sqrt{u/(u+1)}\). From (2)'s derivation, with the measured \(N\) retained and \(s\ge s_0\),
\[
 \sqrt u\le
 \left(\sqrt{u/(u+1)}+1/(2\sqrt q)\right)N
       +[(1+e/Y)/\sqrt{s_0}] V .
\]
The larger-residue side obeys \(W(q+1)<d/Z\), hence
\[
       (e/Y)(1+e/Y)<u(u+2)/(q+1).
\]
If \(q\ge6\) this gives \(e/Y<1/3\), and \(s_0\ge11/6\); both coefficients of \(N,V\) are strictly below one. This contradicts \(S<u\le\sqrt u\).

If \(q\le6\) then \(q>u+2\), so \(s_0>1+2/[u(u+2)]\ge5/3\), and the length ratio gives \(e/Y<1/2\). Both coefficients are below \(6/5\). On the other hand \((u+1)/(q-1)\ge(u+1)/5\). Inserting \(S=5u/6\) into the left-hand side of the bound on \(S\), minus its right-hand side, gives at least \((-55u^2+42u+72)/360>0\) for \(0<u\le1\). Thus \(S<5u/6\), again contradicting \(\sqrt u\le (6/5)S\). This proves the assertion.
