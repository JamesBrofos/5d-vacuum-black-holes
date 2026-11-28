# An affine relation along the whole returning chain

Consider signed one-sided data \(L,H,A_1,\ldots,A_k,R\), where \(v_1=v_k=L=(0,1)\), the two end complements are \(R=(1,0)\), and \(k\ge3\). Write \(s_i=\sum_{j\le i}\ell_j,\ x_i=h+s_i,\ s=s_{k-1},\ S=s_k,\ Y=x_{k-1},\ Z=x_k\). Set \(c_i=B_i(-f_1^{A_i},\ell_i)^T\), where \(B_i\) is the inverse spatial lattice frame. In particular \(v_ic_i=\ell_i\). At a node \(x_i<Z\) let \(E_i^2\) denote the residue of the last finite axis paired with itself. This is a lower, nonnegative square. Define
\[
 C=\sum_{i=2}^{k-1}(c_i)_R(v_i)_R,\qquad G=C+\sum_{i<k-1}s_iE_i^2 .
\]
With the native pivots supplied as inputs, neither spatial transfer expression needs the first angular jump. At balance the pivots are fixed by the lengths and pressure. At full balance put \(r=\sqrt{P(s)},\ q=\sqrt{P(S)}\) with \(P(l)=1+1/l+\gamma/[l(h+l)]\), and write \(m\) for the mixed upper mass of \(L,A_1\) at \(Z\). Then
\[
              D= G+sr-Sq(1-m)\le T\kappa\gamma/4.                 \tag{1}
\]
Here \(\gamma=j_2 f_0^L,\ H_-=-2r_H^-,\ H_+=2r_H^+,\ T=(-2r_L^+)H_+,\ \kappa=H_-/H_+\). The native rank-one horizon residues, including their signs, are essential to (1). The pressure and balance statements assume primitive axes with unit determinant at every ordinary junction, as required by smoothness.

## Derivation

Transport all native spatial rows into a common reference frame. A collected spatial transfer is \(K_i(y)=I+c_iv_i/(y-x_i)\). At a non-node the row \((y-x_i)A_i(y)\) is the native generator \(v_i\) times the remaining transfer, including the common exterior factor. Multiplying the prefix successively by \(L\), each change from \(LK_i\) to \(L\) contributes \((Lc_i)A_i(y)\). The last transfer changes the terminal denominator from \(y-Z\) to \(y-Y\), since \(Lc_k=\ell_k\). Telescoping gives the following exact dependence among the finite rows:
\[
 V(y)=(y-x_1,-Lc_2,\ldots,-Lc_{k-1},Y-y)^T,\qquad \sum_i V_i(y)A_i(y)=0 .
\]
Consequently every native Gram residue \(F_x\) annihilates \(V(x)\). This also follows at the nodes by taking the residue of the pairing with a transported row. The coefficient at infinity is \(I=\mathbf v_R\mathbf v_R^T-\mathbf v_L\mathbf v_L^T\), where \((\mathbf v_R)_i=(v_i)_R\) and likewise for \(L\). Subtract the ordinary residues from \(I\) to obtain \(H_0=F_0+F_h\). On the finite axes these are respectively negative and positive squares. Hence \(V(0)^T H_0 V(h)=0\). Put
\[
 P_h=(V(0)-V(h))^T H_0V(h)/h,\qquad L_h=e_1^T H_0 V(h).
\]
We have \(P_h=-V(h)^TF_0V(h)/h\ge0\) and \(L_h^2=(H_-j_2^2/h)P_h\). Indeed the zero-pole amplitude of \(A_1\) has squared magnitude \(H_-j_2^2/h^2\), by the horizon-row identity \((y-h)A_1=yL+j_2H\). At full balance \(j_2^2=T\gamma(h+\gamma)\) and \(H_+=h/(h+\gamma)\). Completing the square in \(\sqrt{P_h}\) gives \(-L_h-P_h\le T\kappa\gamma/4\). [First axial and horizon rows](ring-interior-one-side.md)

Since \(V'=e_1-e_k\), the same quantity is \(-e_k^TH_0V(h)\). The infinity term contributes \(C\), because \(\mathbf v_L^TV(h)=Y-x_1-\sum_{2\le i<k}(v_i)_L(c_i)_L=C\). At every \(x_i<Z\), the first and last rows are on opposite sides of the node. Thus \(e_k^TF_{x_i}V(h)=(h-x_i)e_k^TF_{x_i}V'=s_iE_i^2\). At \(Z\) the mixed upper residue of \(A_1,A_k\) is \(-q m\), since the mixed upper residue of \(L,A_k\) is \(-1\), and the last self residue is \(-q\). The final contribution is therefore \(-Sq(1-m)\). At \(Y\) the native lower pivot is \(E_{k-1}^2=r\). This proves (1). Off balance replace \(r,q\) by the respective actual lower and upper magnitudes and use \(H_-j_2^2/h\) for the horizon constant. [Exterior projection conventions](ring-exterior-duality.md)

An independent reading gives \(C=S-\epsilon+(h+\gamma)T-\sum_i s_i c_{L,i}^2\), where \(\epsilon=h+\omega_2j_2\) and \(c_{L,i}^2\) are the positive ordinary upper squares of the left exterior axis. Indeed the \(y^{-2}\) coefficient of its self pairing at infinity is \(-\sum_i(c_i)_L(v_i)_L\) from the spatial product, with the appropriate horizon transfer included. Equivalently the angular entry of the full transfer has the additional horizon contribution \(-j_2\omega_2\); expanding the simple poles and using \(\sum c_{L,i}^2=1-T\) gives the formula. The [original matrix check](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_returning_global_kernel.py) compares these expressions on signed static six-, eight- and ten-rod systems and interval-certified rotating six- and seven-rod data.

## How a sign would exclude extra axes

Orient the penultimate rod as \((1,1)\). Put \(e=S-s,\ z=f_1^{A_k}/e,\ t_e=-m_{k-1}/z,\ v=q/r\). The earlier mixed moment of the terminal triple is \(M=Sm+s(1-z)t_e-e\), and therefore
\[
 D=G+qM+s(r-q)-v(1-z)sr t_e .
\]
If \(G\ge0\) and \(G+qM\ge0\), both lower comparisons in the [one-sided six-rod exclusion](ring-six-one-sided-exclusion.md) survive unchanged. In detail, \(sr>2\gamma\) and \(s(r-q)>\gamma/4\) force \(t_e>0\) and \(v[1+(1-z)t_e]>7/8\). With \(|t_e|<1/\sqrt2\) from the first distinct ordinary pole and \(1-z^2<v\), this gives \(v>2/3\); the terminal time bound gives \(S<1/4\). Hence \(s(r-q)>\gamma\) as in the six-rod proof. The bound from \(G\ge0\) gives \(m<8/15\). Now \(G+qM\ge0\) requires \(v(1-z)sr t_e>3\gamma/4\), contradicted by the shifted horizon readout at \(Y\). All row and pressure estimates here use just the horizon and terminal nodes, with all earlier lower squares retained as nonnegative terms. No sign assumption on general prefix weights has been established by this argument. The balanced four-rod ring has only one finite row and does not have this affine relation. [Terminal mixed moments](ring-terminal-cross-kernel.md) · [Native rank-one controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_returning_global_kernel.py)
