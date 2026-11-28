# The inner time masses at zero projected angular momentum

**Independently reviewed hand proof, with exact and interval controls.** In a signed primitive split ring with smooth unimodular, fully balanced ordinary corners and nonzero angular momenta satisfying \(v\cdot j=0\), write \(j=\sigma(v_2,-v_1)\) and \(Z=d+h+s_R\) for the full finite span. Let \(l,e\) be the lengths of the two axes adjoining the horizon, and \(V_L,V_R\) the exterior time masses at the *ordinary* ends of these two axes. Then
\[
 \max(l,e)>h/2,\qquad
 \min(V_L,V_R)\ \ge \frac{\sigma^2}{\max\{\sqrt{Z^2+3(Z+1)},\ 3h/2+81/(8\sigma^2)\}}.          \tag{1}
\]
The estimate holds for arbitrary intermediate axis directions and arbitrary counts. It also excludes a fully collapsing, relatively balanced sequence at exact cancellation for a diagonal horizon and any fixed split diagram with at least three finite axes. For the limiting argument the individual finite lengths may tend to zero at different rates. The condition \(v\cdot j=0\) must hold at every member of the sequence.

## The two innermost ordinary nodes

Use time weights \(a_x,b_z\), masses \(E_x=(Y-x)a_x,U_z=(z-d)b_z\), \(C_L,C_R\) and \(D_+,R_-\) from the [horizon cofactor calculation](ring-split-horizon-time-projection.md). Here \(Y=d+h\), \(E_L=\sum E_x,E_R=\sum U_z\), and \(E_L+E_R=1-h\). Set \(x=d-l,z=Y+e\) and \(V_L=E_x,V_R=U_z\). Let \(r\) be the outgoing doubled pivot of the rod immediately before the left horizon neighbor, and \(q\) the incoming doubled pivot of the rod immediately after the right horizon neighbor. The inner time projection gives
\[
   \sigma^2=(h+l)r V_L=(h+e)q V_R.
\]
Define \(T_L^0=D_+/C_L,T_R^0=R_-/C_R\). At balance these are the same \(T\le1\). Equation (4) of the cofactor note, retaining the left innermost time weight, gives
\[
 T_L^0 l r\ \ge\ (h/(h+l))^2 C_R/C_L,
 \qquad T_R^0 e q\ \ge\ (h/(h+e))^2 C_L/C_R.                         \tag{2}
\]
Indeed \(\sigma^2 T_L^0 C_L\ge h^2 C_R a_x/l\), and \(a_x=\sigma^2/[(h+l)^2r]\). These two inequalities do not use ordinary balance.

At balanced inner corners the left pressure gives both
\[
 l r^2\le l+C_R,qquad l^2 r^2\le l^2+l+\frac l{l+h} E_R.               \tag{3}
\]
In fact the opposite contribution to \(l(r^2-1)\) is \(\sum_{z'>Y}(z'-d)b_{z'}/(z'-x)\), bounded by \(C_R-1\) or by \(E_R/(h+l)\). Reflection gives the right analogues.

If \(l,e\le h/2\), (2) forces \((lr)(eq)\ge(2/3)^4\). The two inequalities in (3), arithmetic–geometric mean and the mass identity instead give
\[
 (lr)(eq)\le h^2/4+h/2+(1-h)/6 < (2/3)^4
\]
using the [two-exterior bound](ring-native-time-moment.md) \(h<1/50\). This proves the first assertion. If \(l\ge h/2\) then (3) gives \((h+l)^2r^2\le (h+l)^2+(1+h/l)(h+l+E_R)\le Z^2+3(Z+1)\). The same estimate holds when \(e\ge h/2\) on the right.

Suppose \(l<h/2\). Then \(e>h/2\), and (4) of the cofactor note gives \(T_R^0\le3hC_L/\sigma^2\) because \(\sum b_z/(z-Y)\le C_R/e\). By (2) and \(T_L^0=T_R^0\),
\[
 C_R/(lr)\le (27/4)h C_L^2/\sigma^2.
\]
The first inequality of (3) gives \(r\le1+C_R/(lr)\), since \(r>1\). Using \(hC_L\le h+E_L\le1\) and \(h+l<3h/2\) proves the second bound for \((h+l)r\) in (1). Reflection finishes the mass bound.

## Relative balance and a diagonal collapse

For a fixed diagram let the conical ratios tend to one, with both exterior lists populated. At each innermost ordinary node replace \(r^2\) in (3) by its native product. The ratio of that product to \(r^2\) tends to one, including along arbitrarily small rods. The [native determinant identity](ring-split-collapse.md) gives \(T_L^0/T_R^0\to1\) and \(\max(T_L^0,T_R^0)\le1+o(1)\). Equation (2) holds unchanged. When \(Z\to0\) there remains a strict gap between \((2/3)^4\) and the limiting upper bound \(1/6\). Thus eventually \(\max(l,e)>h/2\). On a side with \(l\ge h/2\), the squared bound for \((h+l)r\) above incurs only a factor tending to one. If \(l<h/2\), then \(T_L^0\le(1+o(1))3hC_L/\sigma^2\), and the first inequality of (3) gives \(r\le(1+o(1))[1+C_R/(lr)]\), since \(r\ge1-o(1)\). Consequently, whenever \(s=\liminf\sigma^2>0\),
\[
 \liminf\min(V_L,V_R)\ \ge\ \min(s/\sqrt3,\ 8s^2/81)>0 .             \tag{4}
\]

For a common primitive direction \(|v_1|=|v_2|=1\), the [diagonal collapse theorem](ring-split-diagonal-collapse.md) requires \(\sigma^2\to1/4\) and concentration of both exterior time masses at their outermost nodes. If either side has two or more finite axes, its innermost and outermost ordinary nodes are distinct. Equation (4) assigns its innermost node a limiting mass at least \(1/162\), contradicting concentration. This excludes the specified diagonal collapse. The known four-rod ring has no pair of inner ordinary nodes, and in its singly spinning extremal limit one exterior time mass does vanish. Near cancellation with nonzero \(v\cdot j\) remains open.

The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_inner_mass_floor.py) reconstructs (2), the off-balance version of (3), and each innermost time reading on native rotating seven-rod controls at exact cancellation. It also checks the strict rational comparison used in the length bound. [Balanced four-rod controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_horizon_time_projection.py)
