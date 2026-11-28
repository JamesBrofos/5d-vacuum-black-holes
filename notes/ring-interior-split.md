# Exterior determinant and the opposite ordinary corners

**Hand proof and exact computations.** In the signed native single-horizon system let \(T=T_L=T_R\) be the [normalized exterior determinant](general-exterior-equality.md), and let \(B\) be the upper horizon endpoint. Regard the upper residues of the left exterior axial row as real signed squares. At an ordinary node \(x>B\), put \(c_x^2=-\operatorname{Res}_{x}(K_L)_{22}\) in doubled coordinates \(y=2k\), with the axial slot numbered from zero. The following estimate includes the contribution of every ordinary node on the opposite side:
\[
 T+\sum_{x>B}c_x^2\le1.
\]
It is an equality whenever there are no finite axes on the left. It is strict whenever there is a smooth outer left corner. The reflected statement interchanges the two sides. If there is a smooth outer right corner, write \(q=-2r_E^+\) for its finite-axis upper magnitude. Then its contribution to the sum is \(1/q\). Thus the balanced four-rod ring saturates \(T+1/q=1\). Every admissible split chain with finite axes on both sides satisfies \(T+1/q<1\) before imposing any corner balances.

## Proof

Use the [native Gram factorizations](general-index-form.md) on the left rows (exterior time, exterior axis \(L\), successive left finite axes). Write \(G\) for the full principal block and \(G_0\) for the retained triangular Gram, so \(T=\det G_0/\det G\), \(G_0>0\) and \(G-G_0\succeq0\). The omitted terms are the angular square \(mm^T\) and the upper axis squares from the right finite axes. On the first two rows the angular column vanishes. Every right upper column has first time component zero by the vacuum time-column support. The other Gram factorization has just the upper horizon column and the primitive angular column on these first two rows. Choose the row \(w=(k,1,0,\ldots,0)\) with \(k\) killing the upper horizon column; its first component is nonzero by the time pivot. The primitive angular column reads one on \(w\). Consequently \(w^TGw=1\) and \(w^TG_0w=1-\sum_{x>B}c_x^2\).

For positive definite \(0<D\preceq G\), the eigenvalues of \(G^{-1/2}DG^{-1/2}\) belong to \((0,1]\). Their product is at most their minimum and hence at most the Rayleigh quotient on \(G^{1/2}w\). This yields \(\det D/\det G\le w^TDw/(w^TGw)\). Apply this with \(D=G_0+mm^T\). A smooth outer left corner gives \(|m_2|=1\), so the determinant lemma makes \(\det D>\det G_0\), while \(w^TDw=w^TG_0w\). When the left exterior meets the horizon, the block has size two and every omitted column is supported on its axial slot. In the basis consisting of the time row and \(w\), the two basis rows are \(G\)-orthogonal because \(w\) kills the horizon column and the time row kills the angular column. The determinant ratio is exactly the second diagonal ratio. At the last ordinary node the mixed residue of \(L\) and the upper finite native row is \(-1\) up to orientation, and that finite row has diagonal residue \(-q\), giving \(c_x^2=1/q\). [Native time support](general-exterior-spin.md) · [Far-end mixed residue](split-ring-outer-corners.md)

## Two-spin saturation

Use the four-rod order \(L,H,E,R\) with \(v_E=L\). Put \(x=\omega_1^2\), and write \(t\) for Lucietti–Tomlinson's (261). In their (262), (266)–(269) the left exterior time jump is \(\beta=f_0^L=\omega_2(t-1+x)/t\). The left time skew and mass moment give \(\ell=j_2/(h\beta)\) and \(T=\ell/(1+\ell\beta^2)\) for two nonzero spins. The corner law gives \(q^2=1+1/e+j_2\beta/[e(h+e)]\), with \(e=\lambda_E\) and \(h=\lambda_H\). Direct substitution yields
\[
 T=x,\qquad q=\frac1{1-x},\qquad
 1-\frac{q}{1+q(f_0^R)^2}=0 .
\]
Here \(f_0^R=-\omega_1\). The last equality saturates the two-row angular estimate (3) at the populated right end; (1) of the exterior-corner note assumes a nonzero slope and does not apply. The singly spinning case follows from (253)–(259), or continuity in (266)–(269) at the upper endpoint in (270) with positive lengths. The sign choices of both momenta leave the identities intact. At \(\omega_1=1/2,j_2=0\) these give \(T=1/4,q=4/3\). The exact two-spin point \((\omega_1,\omega_2,t)=(2/3,17/12,17/9)\) gives \(T=4/9,q=9/5\). [LT §5.6](../references/lucietti-tomlinson-2020/paper.pdf) · [Native ring family](../scripts/ring_family.py)

A nonzero defect in this determinant saturation is compatible with the known necessary balance conditions for longer chains. To conclude Target R one would need, for instance, an independent lower bound \(T+1/q\ge1\) from all the ordinary corner balances, or a contradictory consequence of the defect for an interior corner.

## The next ordinary corner

Suppose the last finite axis \(E\) is parallel to \(L\), and has a finite axis \(D\) as its neighbor on the horizon side. Orient \(v_E=(0,1)\), \(v_D=(1,m)\); choose complement \((1,0)\) on \(E\). Let its length be \(l\), its upper spatial jump \(f_1^E\), its lower node \(X\), and its upper node \(Z=X+l\). Write \(z=f_1^E/l\). The coefficient of the mixed \((L,D)\) pairing at \(X\) is \(-z\). Indeed the exterior left row has empty prefix and the mixed pairing retains only the last two transitions on the right. On the angular rows its rational expression is
\[
                    (L,D)(y)=\frac{f_1^E-m(y-X)}{(y-X)(y-Z)} .
\]
For example this follows by applying the native upper inverse first to \(v_D\), which gives \(v_D/(y-X)\), then applying the collected \(E\) transfer \(I+B_E/(y-Z)\) and the right exterior block. Since \(-s_L C_0=(0,0,1)\), time components do not enter. If the preceding corner balances with common doubled residue \(r\), its exact additional contribution is \(c_X^2=z^2/r\).

Suppose the last corner balances as well with common residue \(q\). In the standard increasing coordinate, the \((E,R)\) spatial moment at infinity is \(\operatorname{diag}(-1,1)\). Subtract the terminal residue \(\operatorname{diag}(-q,q)\) and the next lower residue \(r(1,-z)^{\otimes2}\). The remainder has at most one negative direction, since both rows see only the single negative lower horizon pole and positive axial squares at every remaining node. Its second diagonal entry is strictly negative because \(q>1\), so its two-dimensional determinant is nonpositive. Expansion gives
\[
  (q-1)\big[r(1-z^2)-(q-1)\big]\le0 .
\]
The native pressure strictly decreases outwards, hence \(r>q>1\) and \(z^2\ge1-(q-1)/r>0\). The two balanced ordinary corners force the quantitative defect
\[
       T+1/q\le 1-\frac{r-q+1}{r^2}<1 .
\]
The derivation allows any number of rods on either side of the horizon. The four-rod ring has no such preceding ordinary corner. When all finite axes lie on one side, the existing terminal obstruction forces the last vector to be parallel to the opposite exterior at balance; the estimate therefore applies to the surviving one-sided rings with extra axes. [Corner product and strict pressure monotonicity](general-corner-products.md) · [Terminal obstruction from original data](../lean/VacuumBlackHoles/SameSideChainTerminal.lean)

## The horizon determinant on the balanced ring

Set \(A=0,B=h,Z=h+e\), \(\tau=y/h\) and \(F(y)=\det G(y)/[\tau(1-\tau)]\) for the [twist-interpolated horizon matrix](general-horizon-form.md). On a balanced four-rod ring
\[
 F(y)=1-\frac{Ze}{(Z+e)(Z-y)},\qquad F(0)+F(h)=1 ,
\]
where the endpoint values are continuous limits. In fact there is one remote rank-one residue, so \(\det K=0\) in the [angular interpolation identity](ring-horizon-residues.md). Put \(c_A=1/(\ell H_-)\), \(c_B=1/(R_-H_+)\). It gives \(F\) proportional to \([(1-\tau)c_A+\tau c_B]/(Z-y)\). Balance gives \(c_B/c_A=(H_-/H_+)^2\). The right exterior time moment has lower horizon weight \(H_-^{-1}=1+q\omega_1^2+R_-(f_0^E-\omega_1 f_1^E/e)^2\), from the lower E and rightmost residues. In (262) the square is \(\omega_2^2/t^2\), and \(R_-H_-=T\). Using the expressions above yields \(H_-/H_+=1/(t-1+x)=e/Z\). Finally \(F(\infty)=1\) by the horizon quadratic coefficient, fixing the overall factor. The determinant upper estimate is strict at every interior horizon point; the rank-one kernel term vanishes identically.

The [exact checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_interior_split.py) reconstruct the twists and boundary matrices at the singly and doubly spinning ring controls and at signed six- and seven-rod rings. Both static six-rod controls give \(F(y)=1\); the one-sided control satisfies the remote-weight identity and the split case gives a strict determinant inequality. The seven-rod diagram has finite vectors \((1,0),(1,1)\) to the left and \((1,1),(0,1)\) to the right, all lengths equal to one and zero angular momenta. In reflected complementary frames the spatial jumps are \((u,v,v,u)\). The script eliminates the native gauge and symmetry equations and isolates a real root \(-0.489918<v<-0.489917\) of the degree-six polynomial with coefficients \((375,-7925,-74055,-152642,-89107,2595,8747)\) in descending order. It verifies all twelve strict endpoint signs, all four ordinary mismatches, \(F(y)=1\) and the strictly positive two far weights by exact rational polynomial arithmetic. Thus the new bounds distinguish the regular four-rod ring from explicit index-zero spectra with extra rods. A universal sign in the opposite direction under full balance remains open. [Four-rod Lean witness](../lean/VacuumBlackHoles/GeneralRodWitness.lean)

**Lean.** The arbitrary-list Gram estimate and its equality when the left list is empty are `remote_exterior_bound` and `remote_exterior_eq_of_left_empty`. For a nonempty list on each side, `split_terminal_strict` reads the last residue in the original normalized frame and proves strictness for the physical angular lattice. Its proof uses the mixed exterior infinity moment and the disjoint supports at all earlier poles. [Native bound](../lean/VacuumBlackHoles/RingExteriorNative.lean) · [Strict terminal inequality](../lean/VacuumBlackHoles/RingExteriorTerminal.lean)
