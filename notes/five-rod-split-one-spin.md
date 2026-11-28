# The opposite-side five-rod family with one vanishing angular momentum

**Exact original-matrix argument, independently reviewed.** In the order \(L,D,H,E,R\), set \(v_D=(1,a)\), \(v_E=(b,1)\) for arbitrary integer slopes. For positive-length symmetric data with the eight signed endpoint residues, \(j_2=0\) implies \(-2r_L^+<1\le 2r_D^-\), and therefore \(b_{LD}<0\). For \(j_1=0\) the reflected statement gives \(b_{ER}>0\). Neither singly spinning slice can balance both corners. This includes all opposite-side lens windings \(|1-ab|\ge2\). The proof uses the general-solution matrices (106), (119), (143)–(147), the asymptotic coefficient (203) and the endpoint conventions (19)–(20). [Split bases and charges](five-rod-split.md) · [Checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_split_one_spin.py)

## The signed horizon column in the left exterior frame

Use doubled endpoints \(0,d,Y=d+h,Z=Y+e\) and write \(\ell=-2r_L^+\), \(s=2r_D^-\), \(D_+=-2r_D^+\), \(H_+=2r_H^+\), \(q=-2r_E^+\), all positive. Write \(\beta=f_0^L=\omega_2-a f_0^D-f_0^E\), \(f=f_0^D\), \(x=f_1^D\), \(t=f_1^E\), and \(J=j_1+a j_2\). Consider the two rows for the time and the vanishing L generator in the adapted left matrix \(K_L\). Their \(1/y\) coefficient at infinity is \(\operatorname{diag}(1,-1)\). Their four pole residues in order are
\[
 -\ell(\beta,1)^{\otimes2},\quad -D_+ v_D^{\otimes2},\quad H_+ v_H^{\otimes2},\quad -q v_E^{\otimes2}.
\]
Here each upper-end residue is transported from the rod on the lower-index side to L, excluding its own singular transition. With components ordered as time and L axis, write \(v_H=(T,V)\). Direct multiplication gives
\[
 (v_D)_L=-x/d,\qquad
 V=\frac{Jx-hj_2}{hY},\qquad T=\beta V-1-fJ/h .
\]
The first-pole time skew gives \(\ell\beta=(d j_2+Jx)/(dY)\); hence \(h V=d\ell\beta-j_2\).

The time projection has a definite sign. In fact \(K_{L,tt}=Q_{00}\), where \(Q=X_L^{-1}T_D T_H T_E X_R\). In the canonical frame the finite axis transfers fix the time column and the two exterior factors give a first row \((-1,0,\beta/y)\) and first column \(-e_0\). The finite horizon transfer is \(I+(1,-j_1,-j_2)^T(1,\omega_1,\omega_2)/(y-Y)\). Thus
\[
 K_{L,tt}(y)=1+\frac{1+\beta j_2/y}{y-Y}+
       \frac{J(f-\beta x/y)}{(y-d)(y-Y)} .
\]
Its residue at \(Y\) is \(-T\). The signed-square representation also gives this residue as \(H_+T^2\). Since the time moment at infinity is 1 and the other three time residues are nonpositive, \(H_+T^2\ge1\). It follows that \(T=-1/H_+<0\).

Put \(c=-V/T=H_+(d\ell\beta-j_2)/h\). The normalized linear combination of the two rows with coefficients \((c,1)\) kills the H pole. Summing its three negative residues gives
\[
 c^2+\ell(1+c\beta)^2+
 D_+\big((c,1)v_D\big)^2+q\big((c,1)v_E\big)^2=1 . \tag{1}
\]
On \(j_2=0\), \(c\beta=H_+d\ell\beta^2/h\ge0\), so \(\ell\le1\).

Equality would give \(c=0\), then \(\beta=0\), \((v_D)_L=0\) and \((v_E)_L=0\). The first axial projection forces \(x=0\). For \(j_2=x=0\) the second projection is \((v_E)_L=(e+bt)/Z\), so \(e+bt=0\). This is impossible if \(b=0\). For any \(b\), the finite D, H and E transfer columns paired with the canonical row \((0,0,1)\) now all vanish. Equivalently, the right-axis lower residue computed from the inverse product at \(Z\) has an overall factor \(e+bt\) when \(j_2=x=0\). This would make \(r_R^-=0\), contradicting its strict sign. Hence \(\ell<1\).

For the reversed order set \(y'=Z-y\), exchange the two angular coordinates, swap \(D,E\), and swap their two pairs of jumps. In the notation of the split checker the transformed parameters are \((b,a,e,d,j_2,j_1,\omega_2,\omega_1,g,t,f,x)\), with \(g=f_0^E\). One way to verify the reversal is to put \(S\) equal to the permutation of the angular coordinates and \(B_i=L_i\left(\begin{smallmatrix}I_2&-c_i\\0&-1\end{smallmatrix}\right)L_i^{-1}\), where \(c_i\) is the finite-rod jump pair, zero for either exterior rod. The reversed local block is \(S X_i B_i S^T\) at the reflected endpoint. Since \(B_R S^T C_0 S B_L^T=C_0\), the reversed canonical matrix on the reflected rod is \(S B_i F_i^T B_i^T S^T\). Its adapted axial diagonal is the original diagonal at \(Z-y'\). Thus the residues reverse order and change sign. The reversal exchanges the lower and upper gauge conditions with their additive endpoint constants and preserves spectral symmetry. This gives the other vanishing-spin statement in the original algebraic system.

## The left-corner determinant

Use the three left rows for time minus \(\beta\) times the L axis, the L axis, and the D axis. The last is the lower D row transported to the L frame. In the variable \(-y\), the endpoint at zero has diagonal residue \(\operatorname{diag}(0,\ell,-s)\); cancellation of the single L/D transition makes the mixed axial entry regular. The other three residues have signs \(+,-,+\), coming from the upper D,H,E poles. The coefficient at infinity after subtracting the zero-end residue is
\[
 A=( -\beta,1,a)^T( -\beta,1,a)+\operatorname{diag}(-1,-\ell,s-1).
\]
A simultaneous change of sign for a spatial row leaves the determinants used here invariant. This is the reflected [outer Gram construction](five-rod-outer-gram.md). Since \(A\) is the sum of two positive squares and one negative square, \(\det A\le0\). Expanding gives
\[
 (s-1)\,[1-\ell(1-\beta^2)]\ge\ell a^2 .
\]
As \(\ell<1\), the bracket is strictly positive. This yields \(s\ge1\) and the asserted strict sign of the left relative gap. The scalar identity (1) also shows on two-spin data that \(\ell>1\) demands \(j_2\beta>d\ell\beta^2\). In particular, balancing a corner with \(a\ne0\) requires nonzero \(j_2\) and \(|\beta|>1\). The last inequality follows by setting \(s=\ell\) in the determinant bound and using \(a^2\ge1\) and \(1-\ell(1-\beta^2)\ge0\), the latter from the leading principal minor and its negative direction.

At \((a,b)=(1,-1)\) the rational static data \(h=1,d=e=5/7, x=-1/7,t=1/7\) have the ordered residues \((-3/10,2,-15/8,-1/2,1/2,15/8,-2,3/10)\). The algebraic cubic solution at \(a=b=0\) balances the right corner while \(j_2=0\); its reflection has \(j_1=0\) and balances the left corner, so the choice of vanishing spin matters. With D removed the winding-zero regular four-rod ring has no L/D corner and its right corner balances. [Exact split controls](five-rod-split.md) · [Independent geometric argument at zero slopes](five-rod-split-reflection.md)
