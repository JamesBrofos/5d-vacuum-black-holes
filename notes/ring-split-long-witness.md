# A native signed split control with two intervening ordinary nodes

Use the exact eight-rod static control from the independently reviewed angular period calculation. The axes are \(L,R,L,R,L,H,L,R\), with \(R=(1,0)\) and \(L=(0,1)\). All potentials, angular velocities and spins are zero. Use the opposite coordinate generator as the complementary vector on every finite axis. The four finite lengths before the unit horizon are \(1/6,2/7,3/8,4/9\). The single finite length after the horizon is \(5/11\). Thus both exterior lists are nonempty and the index is zero. The first finite axis equals the right exterior. Its successor is \((c,1)\) with \(c=0\). Two ordinary nodes lie strictly between the first finite axis and the horizon. [Reviewed native period example](ring-split-lattice-moments.md) · [Exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_lattice_moments.py)

Direct multiplication gives the following incident undoubled residues, in increasing axial order:
\[
 \begin{array}{cc}
 -7352961/73634234 & 287185/64218\\
 -28382/8547 & 9068367/63235096\\
 -246411/850072 & 3602/1881\\
 -27824/13761 & 178893/445184\\
 -416009/570368 & -1/2\\
 1/2 & 329989/220688\\
 -5444423/2667908 & 10671632/27222115 .
 \end{array}
\]
The static transfers act separately on the three coordinate lines. Their spectral product satisfies the LT symmetry, and the list gives the strict signed native endpoint conditions. The first two residues have nonzero sum. This shows that signedness, primitive lattice and this multi-axis placement can hold together while ordinary balance fails. The first-angular/time jump window belongs to the full-balance obstruction; both jumps here are zero.

**Lean.** The native theorem verifies the seven residue pairs, diagonal spectral symmetry at every spectral point, the admissible lattice, the index and the failure of first-corner balance. [Signed four-plus-one theorem](../lean/VacuumBlackHoles/RingSplitLongWitness.lean) · [Independent residue calculation](ring-split-first-mixed-cost-review.md)
