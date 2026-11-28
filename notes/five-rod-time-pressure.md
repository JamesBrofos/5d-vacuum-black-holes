# The left time skew and the two corner products

**Exact computation, independently reviewed.** Set \(h=\lambda_H,d=\lambda_D,e=\lambda_E\) and \(f_0^L=\omega_2-f_0^D-f_0^E\). At the horizon's left endpoint let \(S_{1,02}\) be the time–space skew residue of \(C_0Q\) in the doubled coordinate \(y=2k\), with indices starting at zero for matrix entries. The unreduced first-pole identity is
\[
 h S_{1,02}=-j_2-2h r_L^+ f_0^L .
\]
Consequently, for a symmetric five-rod solution with positive lengths and \(r_L^+<0\), the pressure in the [corner product theorem](five-rod-joint-identity.md) takes the form
\[
 P(l)=1+\frac1l+\frac{j_2^2}{(-2h r_L^+)l(h+l)}\qquad(l=d,\ d+e).
\]
A nonzero second angular momentum strictly increases both products above their singly spinning values for those lengths. The signed formula also gives \(h+j_2f_0^L\ge h>0\). It does not restrict the relative size of the two incident residues at either corner.

Indeed the left pole in the forward product of (106), (119), (143)–(147) of the 2020 paper is \(c_L v\), with \(c_L=(f_0^L,f_1^L,1)^T\) and
\[
 v=(0,0,1)T_H(0)T_D(0)T_E(0)X_R(-Z),\qquad Z=h+d+e .
\]
At zero, \(T_H=I-(1,-j_1,-j_2)^T(1,\omega_1,\omega_2)/h\). The first entry of the resulting row is \(j_2/h\). Both finite-axis transfers have identity first column. The first column of \(X_R\) is \((-1,0,0)^T\). This gives \(v_0=-j_2/h\). On the left rod its adapted matrix is \(-C_0Q^T\), with \(C_0=\operatorname{diag}(-1,1,-1)\), so \(v_2=2r_L^+\), including the factor converting \(y\)- to \(k\)-residues. Taking the antisymmetric 02 entry of \(C_0c_Lv\) proves the identity. Substituting into the product formula gives the asserted pressure. The derivation uses only this one time skew equation to eliminate \(f_0^L\). Full spectral symmetry supplies the two products.

At \(n=2,h=d=e=1,x=-1/2,t=0\) with zero time data, the lower-order terms give pressures \(2,3/2\), in agreement with the existing [Lean witness](../lean/VacuumBlackHoles/FiveRodCornerControls.lean). At \(n=0\) the static interior control \(d=1/6,e=1/2,x=-1/12,t=1/6\) has zero correction. At the reference balanced ring with E deleted, the surviving product is \(16/9\). For a control with \(j_2\ne0\), the nondegenerate doubly spinning three-rod Myers–Perry data \((j_1,j_2,\omega_1,\omega_2)=(9/35,-16/35,1/3,-1/2)\) have \(h=24/35\), \(f_0^L=-1/2\) and \(r_L^+=-2/3\). The same first-pole calculation survives deletion of the two finite transfers. The [positive-length two-spin branches](five-rod-two-spin-branches.md) give examples with strict increase at both distinct corners. In the original five-rod equations, dropping the time skew allows negative \(j_2 f_0^L\). [Symbolic identity and off-shell control](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_time_pressure.py)
