# The angular lattice in the single-horizon ring target

**Exact computation.** With just the Lean predicates `GeneralTransfer.Signed` and `Data.Balanced`, the assertion that an index-zero diagram has exactly one finite axis is false. The counterexample below has a positive horizon, three positive finite axes, spectral symmetry and balance at all three ordinary junctions. Its angular rows are nonprimitive in the fixed asymptotic torus. This is why the primitive integral axes and smooth ordinary junctions in the published geometric statement matter. [Raw predicates](../lean/VacuumBlackHoles/GeneralTransferData.lean) · [Balance](../lean/VacuumBlackHoles/GeneralRodStatement.lean) · [Geometric lattice](../lean/VacuumBlackHoles/PublishedGeometricInputs.lean)

Start with the static, diagonal Weyl rods in the order \(L,H,L,R,L,R\), writing \(R=(1,0)\), \(L=(0,1)\). All velocities, spins and jumps vanish. In doubled mass units the four finite lengths in order are \(1,4/165,64/6435,32/585\). These are the partially balanced family at \(u=13/2\). In the native matrices the pairs of incident residues at successive ordinary junctions are
\[
 (-13/4,13/4),\quad (-11/4,11/4),\quad(-637/88,11/26).
\]
The required primitive periods give a strictly positive outer defect. [Signed integral control and family](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/general_balanced_corner_controls.py)

Change each of the three *finite* native angular frames by multiplying its generator row by \(c=22/91\) and its complementary row by \(1/c\). Keep the two exterior frames fixed. This real basis change preserves the spatial frame determinant. On a zero-jump axis each collected transfer involves only the product of the last basis column and the last inverse-frame row. Their scale factors cancel. The slot used for the native axial residue, in contrast, pairs the generator with itself and is multiplied by \(c^2\). Thus the first two ordinary junctions keep equal magnitudes on both sides. The last one balances because \(c^2(637/88)=11/26\). Direct multiplication gives the following original endpoint readings in physical order:
\[
 (-99825/215306,-1/2),\quad(1/2,99825/215306),\quad
 (-121/637,121/637),\quad(-1331/8281,1331/8281),\quad(-11/26,11/26).
\]
The finite rows are now \((0,c),(c,0),(0,c)\). The horizon is incident to \(L\) and \(cL\), so its determinant index is zero. Rational polynomial root counts give the required signature on every one of the six open rods, including the semi-infinite axes. The native transfer and endpoint checks also pass on the ordinary one-axis balanced ring and the two-spin Pomeransky–Sen’kov control. [Exact counterexample and controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_target_lattice.py)

In the physical question the axial fields generate one fixed torus. Its primitive vectors are defined in the two asymptotic \(2\pi\)-periodic fields, and adjacent axes at each ordinary corner have determinant of absolute value one. The new rows violate both requirements. Using the primitive representatives of their lines restores the outer mismatch \(7797/1144\). The geometric inputs already encode the primitive directions, match them to the native directions and impose both chains of unimodular ordinary junctions. Retaining these actual hypotheses yields the remaining geometric classification question without adding a bound on winding, lengths, spins or the number of axes. The exact example has no bearing on the existence of a regular vacuum ring with additional cycles.

**Lean.** `RealFrameWitness.counterexample` proves the original `Signed`, `Balanced`, zero index and three-axis count for the same rational data. Its axiom report contains `propext`, `Classical.choice` and `Quot.sound`. [Native Lean witness](../lean/VacuumBlackHoles/RingRealFrameWitness.lean)
