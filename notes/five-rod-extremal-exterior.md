# Exterior axis data and horizon area at the extremal collapse

**Exact computation and limiting argument, independently reviewed.** Fix the integer winding \(n\) and choose \(z_1=0,\ 8M/(3\pi)=1\). Suppose \(h=\lambda_H,d=\lambda_D,e=\lambda_E\) and the four finite-axis jumps tend to zero, and \((j_1,j_2,\omega_1,\omega_2)\to(1,0,1,v)\) for finite \(v\). On each exterior rod the entire adapted spectral matrix tends, locally uniformly in \(y=2k\ne0\), to the corresponding axis matrix of the extremal singly spinning Myers–Perry limit. This identification allows unequal rates for all three lengths and both spins. On the three previously certified winding-zero and winding-one balance branches, smooth matching at the left horizon–axis endpoint would require an area asymptotic to \(2\pi^2\sqrt h\). There are also two-spin sequences on each of these surfaces with this inferred area asymptotic. [Matrix calculation and controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_extremal_exterior.py) · [Known extremal branches](five-rod-extremal-surfaces.md) · [Winding zero](five-rod-zero-extremal.md)

## The two exterior matrices

The upper and lower transfers of both finite axes cancel in the limit at fixed \(y\ne0\), since their lengths and jumps tend to zero. Positive distance to \(y=0\) bounds the factors’ denominators uniformly on every compact subset. The remaining horizon transfer retains the twist jump \((1,0)\). Direct substitution into the two exterior adapted matrices of (106), (119), (143)–(147) in Lucietti and Tomlinson gives
\[
 \widetilde F_L(y)=\frac1y
 \begin{pmatrix}y+1&-1&0\\-1&y^2-y+1&0\\0&0&-1\end{pmatrix},
 \qquad
 \widetilde F_R(y)=\frac1{y^2}
 \begin{pmatrix}y^2-y+1&0&-1\\0&-y^3&0\\-1&0&y+1\end{pmatrix}.
\]
All \(v\)-dependence cancels. The same matrices follow by taking \(\omega_1\uparrow1,\omega_2=0\) in the three-rod Myers–Perry family of (243)–(247). The right matrix retains a double pole at the collapsed endpoint. The limiting data specify both exterior axes away from that point. Convergence of the spacetime in its interior and the existence of any separate regular degenerate-horizon solution remain open. A kinematic witness to the collapse assumptions is \(h=d=e=1/(i+1),j_1=1-h,\omega_1=1\) with all other parameters zero, \(i\in\mathbb N\). The established analytic branches additionally supply signed, symmetric positive-length sequences. [Kinematic witness](../lean/VacuumBlackHoles/FiveRodExtremalExteriorWitness.lean) · [Moduli space, §§3 and 5.5](https://arxiv.org/abs/2008.12761)

## Area inferred from the left endpoint

For a geometric realization with a smooth normalized left axis, (295) gives \(\kappa^2\gamma'(z_1)=h_L'(z_1)\), where \(\gamma\) and \(h_L\) are the horizon and exterior-axis determinants. On both sides the determinant equals \(-1/\widetilde F_{33}\), so its derivative with respect to \(z\) at the endpoint is \(-1/r\) in the \(k\)-residue convention. Therefore
\[
 \kappa^2=\frac{r_H^-}{r_L^+},\qquad
 \frac{\mathcal A}{2\pi^2}=h\sqrt{\frac{r_L^+}{r_H^-}} .
\]
The area formula uses \(\ell_H=h/2\) in (41). For algebraic boundary data these define the values required by left-end matching. A conical defect elsewhere on an individual balance surface still prevents a regular five-rod spacetime. [Moduli space, (26), (36)–(41), (295)](https://arxiv.org/abs/2008.12761)

On both winding-one branches and the winding-zero inner branch, the established exact expansions give \(r_L^+=-1/2+O(s)\) and \(r_H^-=-s^2/2+O(s^3)\), with \(s=\sqrt h\). Hence \(\kappa/s\to1\) and \(\mathcal A/(2\pi^2s)\to1\). At every positive fixed \(s\) the two-spin implicit continuation preserves the signs and is continuous in \(j_2\). In choosing either sign of \(j_2\ne0\) for a sequence \(s\downarrow0\), one can additionally demand that \(\mathcal A/(2\pi^2s)\) and \(\kappa/s\) differ from their values at \(j_2=0\) by less than \(s\). This retains the known relative-gap and raw-gap limits. [Two-spin continuations](five-rod-two-spin-branches.md)

As a check, for the three-rod Myers–Perry solution with \((w,v)=(\omega_1,\omega_2)\), direct residues give \(r_L^+=-1/[2(1-v^2)]\) and \(r_H^-=-(1-w^2)/2\). They reproduce (249) and \((\mathcal A/2\pi^2)^2=(1-w^2)(1-v^2)/(1-w^2v^2)^2\). Taking \(v=0,\ w\uparrow1\) gives area tending to zero. The equally spinning path \(v=w\uparrow1\) has \(h\to0\) but \(\mathcal A/(2\pi^2)\to1/2\), a control for the need to keep the residue ratio. At the winding-zero reference balanced ring, \(h=3/7,\kappa^2=3\) give \((\mathcal A/2\pi^2)^2=3/49\). The winding-one positive-length rotating witness has both left-end residues strictly negative in Lean. [Witness](../lean/VacuumBlackHoles/FiveRodSliceWitness.lean) · [Exact controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_extremal_exterior.py)
