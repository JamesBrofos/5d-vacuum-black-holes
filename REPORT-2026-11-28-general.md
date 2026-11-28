# The single-horizon conjecture · 28 November 2026

**Proved from the original matrices by an independently reviewed exact argument.** The bound is \(|\det(v_H^-,v_H^+)|\le1\) on signed, symmetric, normalized vacuum data with every axis corner balanced. It includes arbitrary primitive axial vectors, both angular momenta and any number of finite rods on either side of one nondegenerate horizon. [Precise conjecture, assumptions and controls](notes/general-conjecture.md)

| Finite axes | Present status |
|---|---|
| Zero | Index one follows from the asymptotic axial basis. |
| One | Four-rod identity and Lean exclude balance for every nonzero winding; the balanced ring has index zero. [Four rods](notes/statement.md) |
| Two | Original-matrix Lean theorems cover both same-side orientations and the split order, provisional: awaiting user review. [Five rods](notes/five-rod-split-lens.md) |
| Arbitrarily many | Exact, independently reviewed corner products hold on either side and determine both residues at balance. A populated side requires a nonzero corresponding spin. Two separately reviewed original-matrix inequalities now imply the full bound. [Corner products](notes/general-corner-products.md) · [Exterior spin bound](notes/general-exterior-spin.md) |

**Mechanism.** Write (p=|det(v_H^-,v_H^+)|), and let (
ho_L,
ho_R) be the products of the ordinary upper-to-lower residue ratios on the left and right. The native horizon angular matrix gives a determinant-one form controlling both horizon generators. The principal minors of a Gram matrix built from the axes and the two exterior time rows bound the endpoint weights in that form. Together they give (p^2le 
ho_R/
ho_L). If all corners balance, the right-hand side is exactly one. For (k) finite axes and (pge2), at least one normalized residue mismatch has magnitude at least (	anh(log(p)/k)), including near the extremal edge. The Lean derivation from the unrestricted original matrices is in progress. [Integrated proof](notes/general-index-theorem.md) · [Angular form](notes/general-horizon-form.md) · [Gram minors](notes/general-index-form.md)

**Controls and search.** The index-zero balanced ring passes. Rotating two-spin Myers–Perry attains equality at index one. Six- and seven-rod rational controls verify the corner products, endpoint scales and both inequalities. In additional non-coordinate, mixed-side controls, exact number-field computations give \(4<P<11<50<\rho_R/\rho_L\) for six rods and \(9<P<26<138<\rho_R/\rho_L\) for seven, where \(P=D_+H_-R_-H_+\). The first 216 numerical trials over 18 lens diagrams found signed rotating points on 14 diagrams; the smallest observed maximum relative mismatch among those points was 0.5657308164. The extended search is running. [Exact mixed controls](notes/general-mixed-controls.md) · [Exact system](scripts/general_rod_system.py) · [Search protocol](notes/general-search.md)

The general investigation began at 13:42 UTC on branch `two-spin-2026-11-28`, after the preceding item was committed in `d6218f2`. The original 12:05:01 UTC start and 22:05:01 UTC stop time apply. [Prior run and commits](REPORT-2026-11-28-two-spin.md)
