# The first diagonal spin identity with arbitrary intervening axes

**Independently reviewed hand proof with exact and interval controls.** A first-turn identity that is exact for a two-axis left list has a signed error for a longer list. The squared error is bounded by a product of two nonnegative sums. One sums the intervening ordinary time masses, with their distances from the horizon. The other is the three-axis spatial form at the two horizon endpoints after subtracting every opposite ordinary contribution. Neither horizon time residue appears. The estimate applies for arbitrary spin projection, horizon length and numbers of axes.

Use the original split signed single-horizon data in doubled coordinates. Suppose the first finite axis is $A=R=(1,0)$, with complement $L=(0,1)$, and the next is $C=(c,1)$, oriented by its unimodular junction with $A$. Place the first two ordinary nodes at $0,s$ and the horizon at $(d,Y)$. Put $l=d-s$, $z=f_1^A/s$, $w=c-z$, $\beta=f_0^L$ and $\tau=f_0^A-\beta z$. At zero write $P_0,P$ for the outgoing and incoming doubled magnitudes, and at $s$ write $r_0,r$ in the same order. Set $m_s=(Y-s)r_0\tau$. Full balance gives $P_0=P,\ r_0=r$. By the reviewed three-corner result the smaller side has these directions and $c=\pm1$, with $1/2<|z|<|\tau|<1$. [First two finite axes](ring-split-first-time.md)

At the ordinary poles strictly after $s$ use the upper angular amplitudes of $L,A,C$ with their common column sign, and put $D_x=L_x+cA_x-C_x$. Write $u_x$ for the left exterior time amplitude on the same square. For the ordinary nodes strictly between $s$ and $d$, set
\[
 M=\sum_{s<x<d}(d-x)(Y-x)u_x^2,\qquad
 N=\sum_{s<x<d}(d-x)(Y-x)D_x^2 .
\]
The opposite ordinary contribution is $Q=\sum_{x>Y}(d-x)(Y-x)D_x^2\ge0$. Define
\[
 \Phi=s^2(1-z^2)+(Pz^2-P_0)dY+(r-r_0 w^2)l(Y-s).
\]
Then
\[
 \begin{split}
 N&=\Phi-Q,\\
 dYP_0\beta-s(j_2+zj_1)+l w m_s
   &=-\sum_{s<x<d}(d-x)(Y-x)u_xD_x,\\
 [dYP_0\beta-s(j_2+zj_1)+l w m_s]^2&\le M(\Phi-Q).
 \end{split}                                                     \tag{1}
\]
The unscaled sum on the right of the second line generally does not vanish. On a doubleton it is an empty sum, recovering the first mixed identity exactly.

The spatial identity follows by contracting the affine angular kernel at $d,Y$. The native kernel has coefficients $(x,c(x-s)+sz,s-x)$, with derivative $(1,c,-1)$. Its contractions with the first two residue matrices and the infinity coefficient give the displayed polynomial $\Phi$. At every remaining ordinary or horizon node the residue kills the affine kernel at that node. Both horizon contributions therefore vanish, and the ordinary contributions are exactly $N+Q$. This is the contraction from the [three-row spatial moment](ring-split-six-kernel.md) with the two unequal pairs of native magnitudes retained.

For the mixed identity at any $x>s$, use the upper readings, including at the lower horizon endpoint. The affine relation gives $D_x=-s(C_x-wA_x)/x$. The native spin on each row is the sum of $(Y-x)u_x$ times its upper amplitude over its left poles, including $d$. At zero the $L$ reading gives $YP_0\beta$. At $s$ the $L,A$ contributions are $-z m_s,m_s$, respectively. Since $j_C=cj_1+j_2$, the full spin sums cancel in the combination $L+cA-C$, yielding
\[
 YP_0\beta+w m_s=\sum_{s<x\le d}\frac{s}{x}(Y-x)u_x(C_x-wA_x).
\]
In the constant part $s/d$ of $s/x$, use $\sum_{s<x\le d}(Y-x)u_x(C_x-wA_x)=j_2+zj_1+w m_s$. The remainder in the weighted reading is $-(d-x)D_x/d$. Multiplication by $d$ gives (1), including the cancellation of the lower horizon pole. Cauchy–Schwarz gives the last line. Equivalently the unused part $MN-(\sum (d-x)(Y-x)u_xD_x)^2$ is a sum of squares indexed by pairs of intervening nodes. [Finite-axis spin moment](ring-finite-axis-spin.md)

There is a version independent of the signed time comparison at $s$. Let $V=(Y-s)r_0\tau^2$ and $S=\sum_{s<x<d}(Y-x)u_x^2$. Then
\[
 [dYP_0\beta-s(j_2+zj_1)]^2
 \le (V+S)\{l^2(Y-s)r_0w^2+l(\Phi-Q)\}.                         \tag{2}
\]
Indeed $m_s^2=(Y-s)r_0 V$, $M\le lS$, and the two unsigned terms on the right in (1) can be combined by Cauchy. After dropping $Q$ and assuming local balance, the angular brace reduces to $l[l(Y-s)r-(PdY-s^2)(1-z^2)]$. The estimates include vanishing ordinary and horizon time residues.

The native checker tests the signed identity and both Cauchy bounds on the winding-two seven-rod diagram at zero and either sign of the projected spin, on an eight-rod interval control with ordinary time mass on both sides after the distinguished corners, and on a ten-rod rational static control. The rotating seven- and eight-rod controls have strictly nonzero error, disproving extension of the doubleton equality. Both balanced four-rod controls have just one ordinary node. The $22/91$ real-frame witness has no finite rods before its horizon and its finite frames fail the native unit-lattice normalization. [Native checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_first_mixed_cost.py) · [Balanced controls](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean) · [Nonprimitive control](../lean/VacuumBlackHoles/RingRealFrameWitness.lean)

(1)–(2) leave the finite-axis spin combination $j_2+zj_1$. When the common horizon generator differs from $C$, its radical for $v_H\cdot j$ alone cannot bound this combination.

Independent interpolation confirmed the sharp cost after subtracting every opposite square. With one intervening ordinary node the first Cauchy bound is an equality. With two such nodes a signed example has slack strictly between 0.00250289 and 0.00250290. [Independent review](ring-split-first-mixed-cost-review.md) · [Exact signed four-plus-one control](ring-split-long-witness.md)
