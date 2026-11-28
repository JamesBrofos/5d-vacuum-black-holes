# Endpoint values fixed by the upper potential jumps

For the common-endpoint products in 2020 (106), (119), consider the rods
\(L,H,D,E,R\) in the order of the five-rod system. Suppose \(h,d,e>0\).
On \(a=L,H,D,E\), as \(y=2k\) tends to the **upper** endpoint of \(a\),
the limits of \(\widetilde F_{a,2\mu}/\widetilde F_{a,22}\) are the prescribed
upper potential pair, for \(\mu=0,1\) in zero-based indices, whenever the
diagonal residue is nonzero. On \(R\), at its lower endpoint the corresponding
limits are those of \(\widetilde F_{R,\mu2}/\widetilde F_{R,22}\) and give
the prescribed right exterior pair. These identities hold before imposing
spectral symmetry. [System and conventions](five-rod-system.md)

Let \(b=(b_0,b_1)\) be the upper potential on \(a\), \(c=(b_0,b_1,1)^T\),
and \(i\) the junction between \(a\) and its successor. At the pole of the
first forward transfer \(P_i\) above \(a\), the cleared inverse block on
the source side has the form \(L_a c e_3^T L_a^{-1}\). Thus the forward
product above the rod, premultiplied by \(L_a^{-1}\) and regularized by
\(y-Z_i\), has the form \(c w^T\) **in the limit**. The vector \(w\) absorbs
the target block and the other nonsingular forward transfers evaluated at
\(Z_i\). In (119) this product occurs transposed on the right. The limit of
the full regularized adapted matrix is therefore \(v c^T\) for some column
\(v\). Its column \(\mu\) is \(b_\mu\) times column 2, including when the
diagonal residue vanishes. The factor of two between \(k\) and \(y\)
multiplies all entries equally.

For the lower end of \(R\), use the first reverse transfer to the left of
that rod. Its source is now \(R\). With \(c=(f_0^R,f_1^R,1)^T\), the
limit of the regularized adapted matrix is \(c v^T\), since this product
occurs on the left of (119). Its row \(\mu\) is \(f_\mu^R\) times row 2.
In both cases, the punctured-neighborhood entry limits and the nonzero
diagonal residue give the claimed potential limit by division.
[Entry limits](../lean/VacuumBlackHoles/FiveRodReductionEndpoints.lean)

The algebra applies also at \(n=0\). One off-shell rational check takes
\((d,e,j_1,j_2,\omega_1,\omega_2,f_0^D,f_1^D,f_0^E,f_1^E)
=(2/3,3/4,5/7,1/3,1/5,-1/8,2/9,-3/7,5/11,1/4)\). Direct evaluation
of the five nonzero diagonal residues and the ten entries in these ratios
gives the stated proportionalities. The rotating \(n=3\) off-shell
control in the charge script satisfies the same ten tests.
[Rod products](../scripts/five_rod_system.py) · [Charge controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_charge.py)

The nonzero diagonal hypothesis is necessary. At \(n=0\) take
\(d=e=j_1=f_1^E=1\), \(\omega_1=1/2\), and all other free entries zero.
At the right endpoint \(Z_4=5/2\) the two relevant entries are regular.
The common-denominator numerators for \((0,2)\) and \((2,2)\) are
\(-(2y-5)(2y-1)/4\) and \((2y-5)(2y-1)(2y+1)/8\), respectively.
The diagonal residue vanishes, and the quotient tends to \(-1/3\)
while \(f_0^R=-1/2\).
