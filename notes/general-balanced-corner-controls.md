# Exact balanced corners at six and seven rods

Four signed static examples test the square-root law at genuine balanced axis–axis junctions. At each balanced corner the two positive doubled incident residues agree with the positive square root of the pressure evaluated independently from the exterior transfer. Two examples have consecutive balanced corners on the same side of the horizon, at distinct pressures. A seven-rod example has a balanced corner on each side. All four retain an ordinary corner gap. [Exact generator and checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/general_balanced_corner_controls.py) · [General corner product](general-corner-products.md)

Use \(y=2k\), \(\lambda_H=1\), zero spins, velocities and jumps. On each side the primitive axis directions alternate between \((0,1)\) and \((1,0)\), beginning at \(L=(0,1)\) and ending at \(R=(1,0)\). Lengths within each column of the table are in physical left-to-right order. Write \(U=-2r_i^+\), \(L'=2r_{i+1}^-\), \(g=(U-L')/(U+L')\). Gaps are ordered over all ordinary axis corners, including those incident to an exterior axis. An entry \((s,q)\) gives the distance from the horizon on the indicated side and the common doubled residue \(q\).

| Rods | Left lengths | Right lengths | All ordinary gaps | Balanced \((s,q)\) |
|---|---|---|---|---|
| 6 | none | \(1/8,5/24,5/12\) | \(0,0,17/25\) | right \((1/8,3),(1/3,2)\) |
| 6 | \(2/3\) | \(1/3,1\) | \(-37/53,0,29/43\) | right \((1/3,2)\) |
| 7 | \(3/4\) | \(1/3,7/15,119/120\) | \(-329389/451861,0,0,6372/9253\) | right \((1/3,2),(4/5,3/2)\) |
| 7 | \(10/9,1/3\) | \(1/3,10/9\) | \(-5757/8257,0,0,5757/8257\) | left \((1/3,2)\), right \((1/3,2)\) |

For example, in the first row the three finite axes on the right have lengths \(a,b,c\). The original adapted endpoint matrices give \(L'=(b+c)/b\) at the first ordinary corner and \(U=c/b\) at the second. Taking \(c=2b\) gives the readings \(3,2\). The independent static pressure is \(P(s)=1+1/s\). Setting \(a=1/8\) and \(a+b=1/3\) gives \(P=9,4\). Direct evaluation of the other incident residue gives respectively \(3,2\) as well. At the final corner \(U=7/2,L'=2/3\), so its relative gap is \(17/25\).

The program checks spectral symmetry, the lower gauges, every incident endpoint sign, the corner products at all ordinary junctions, and the pressure as a rational function. On each open rod it checks the partial-fraction expansion against the actual adapted last diagonal as a rational identity and counts the numerator roots exactly. The induced axis determinants are negative throughout every open axis, including the semi-infinite ones, and the axial determinant is positive throughout each open horizon. Both six-rod horizon indices are zero and both seven-rod indices are one. The fully balanced winding-zero rotating ring remains an independent control with a common doubled residue \(4/3\). [Original matrix and sign checks](../scripts/general_rod_system.py) · [Equations (126)–(131)](https://arxiv.org/pdf/2008.12761)

An independent reconstruction used the diagonal static transitions directly and recovered all four sets of gaps and the index sequence 0, 0, 1, 1. The last six-rod corner of the first example also tests the role of local balance. The product drops from 4 to 7/3 while its upper magnitude rises from 2 to 7/2. Thus strict outward decrease of each common magnitude uses balance at the compared corners.
