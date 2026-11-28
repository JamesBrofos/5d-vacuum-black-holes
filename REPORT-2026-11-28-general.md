# The single-horizon conjecture · 28 November 2026

**Proved in Lean from the original matrices. Provisional: awaiting user review.** The bound is \(|\det(v_H^-,v_H^+)|\le1\) on signed, symmetric, normalized vacuum data with every axis corner balanced. It includes arbitrary primitive axial vectors, both angular momenta and any number of finite rods on either side of one nondegenerate horizon. [Precise conjecture, assumptions and controls](notes/general-conjecture.md)

| Finite axes | Present status |
|---|---|
| Zero | Index one follows from the asymptotic axial basis. |
| One | Four-rod identity and Lean exclude balance for every nonzero winding; the balanced ring has index zero. [Four rods](notes/statement.md) |
| Two | Original-matrix Lean theorems cover both same-side orientations and the split order, provisional: awaiting user review. [Five rods](notes/five-rod-split-lens.md) |
| Arbitrarily many | Exact, independently reviewed corner products hold on either side and determine both residues at balance. Balancing a populated side requires a nonzero corresponding spin. Two separately reviewed original-matrix inequalities now imply the full bound. [Corner products](notes/general-corner-products.md) · [Exterior spin bound](notes/general-exterior-spin.md) |

**Mechanism.** Let p be the absolute determinant of the two horizon-adjacent vectors. The products ρᴸ and ρᴿ multiply the ordinary upper-to-lower residue ratios on the two sides. For independent horizon generators the native horizon angular matrix gives one positive determinant-one form bounding both. Dependent generators admit such a form by rescaling along their common direction. Two principal minors formed from the axes and exterior time rows bound the endpoint weights in that form. Together they give **p² ≤ ρᴿ/ρᴸ**. Full balance makes this ratio one. With k finite axes and p ≥ 2, at least one absolute normalized residue mismatch is at least tanh(log(p)/k), including on sequences approaching extremality. Lean derives all pole identities from the signed original transfers. [End-to-end Lean theorem](lean/BlackLens/GeneralSingleHorizon.lean) · [Integrated proof](notes/general-index-theorem.md) · [Angular form](notes/general-horizon-form.md) · [Gram minors](notes/general-index-form.md)

**Controls and search.** The index-zero balanced ring passes. Rotating two-spin Myers–Perry attains equality at index one. Six- and seven-rod rational controls verify the corner products, endpoint scales and both inequalities. In additional non-coordinate, mixed-side controls, exact number-field computations give \(4<P<11<50<\rho_R/\rho_L\) for six rods and \(9<P<26<138<\rho_R/\rho_L\) for seven, where \(P=D_+H_-R_-H_+\). All 3,672 numerical trials completed over 18 diagrams with indices 2 through 13 and horizon lengths at least 0.08. None met the discovery threshold. The 981 signed double-spin stage records passed the numerical open-rod checks. The smallest observed maxima of the absolute relative gaps were 0.5247341820 at six rods and 0.5875897933 at seven rods, both at index two. [Exact mixed controls](notes/general-mixed-controls.md) · [Exact system](scripts/general_rod_system.py) · [Search protocol](notes/general-search.md)

The general investigation began at 13:42 UTC on branch `two-spin-2026-11-28`, after the preceding item was committed in `d6218f2`. The original 12:05:01 UTC start and 22:05:01 UTC stop time apply. [Prior run and commits](REPORT-2026-11-28-two-spin.md)


| Task | Wall window through 14:07 UTC | Uncached input | Output | Total including cached input |
|---|---|---:|---:|---:|
| Direction, synthesis and full review | 13:42–14:07 | 247,615 | 96,103 | 24,365,990 |
| Exterior Gram argument and Lean | 13:42–14:07 | 148,746 | 91,772 | 24,963,846 |
| Horizon argument and Lean | 13:42–14:07 | 125,023 | 32,839 | 5,155,366 |
| General raw system and corner products | 13:42–14:07 | 127,318 | 70,359 | 12,717,613 |
| Numerical search and controls | 13:42–14:07 | 58,406 | 24,164 | 4,702,730 |
| **General work to checkpoint** | **25 minutes elapsed** | **707,108** | **315,237** | **71,905,545** |

Tasks overlap. Token counts use the repository's session counter. The search specialist's subsequent horizon formalization is charged to the horizon row.
