# Two simultaneous smooth corners on a six-rod ring with bubbles

Take the primitive ordered chain
\[
 L,H,L,(1,1),L,R,\qquad L=(0,1),\quad R=(1,0).
\]
Label the three ordinary corners from the horizon outwards by 1, 2, 3. Let \(q_i=-2r^+\) be the outgoing and \(l_{i+1}=2r^-\) the incoming positive doubled residue magnitudes. Use \(g_i=(q_i-l_{i+1})/(q_i+l_{i+1})\). The following are existence statements for exact signed native data, including determinant signature on every open rod. Both angular momenta are nonzero. Decimal entries are rounded to the displayed digits. A zero in the table is exact.

| \(h\) | Exact condition | \((g_1,g_2,g_3)\) |
|---|---|---|
| \(1/25\) | corners 1 and 2 | \((0,0,0.333765969)\) |
| \(1/25\) | corners 1 and 3 | \((0,0.431249930,0)\) |
| \(1/250\) | corners 1 and 2 | \((0,0,0.977395497)\) |
| \(1/250\) | corners 1 and 3 | \((0,0.996170957,0)\) |
| \(1/25\) | \(\prod q_i=\prod l_{i+1}\) | \((-0.524468126,0.636563738,-0.168275698)\) |

In particular the product of the three successive residue ratios can be exactly one on this primitive one-sided layout while every ordinary corner is unbalanced. A contradiction on this diagram cannot proceed solely from either of the indicated pairs of balance equations together with the full native symmetry and signatures. The same argument permits the remaining pair as an obstruction.

## Exact enclosures

Let the three lengths be \(d,b,e\). At fixed \(h,j_2/j_1\), the eight lower-row equations use the unknowns \(j_1,\omega_2\) and the time and angular jumps on all three finite rods. Set \(\omega_1=(1-h)/j_1-(j_2/j_1)\omega_2\). To impose two extra equations, adjoin the corresponding two unnormalized residue differences to these eight equations and vary two further coordinates among \(d,b,e,j_2/j_1\). The chosen coordinates are \((d,e)\) in the first three rows and \((e,j_2/j_1)\) in row four. For the final row vary \(d\) and adjoin the difference of the two residue products. Multiplying all the undoubled residue factors by 2 has no effect on its zero set. Remaining coordinates are fixed at the exact reported decimals or at the exact quotient of the reported angular momentum decimals. [Initial data](../data/ring-partial-balances.json) · [Interval checker](../scripts/ring_partial_interval.py)

For each row the checker refines the center with 640-bit Arb arithmetic. With \(A\) a rounded inverse at the center \(c\), \(F\) the augmented native equations, and \(B=c+[-10^{-70},10^{-70}]^n\), it verifies \(\det A\ne0\), row sums of \(I-ADF(B)\) below \(1/2\), and \(c-AF(c)+(I-ADF(B))(B-c)\) strictly inside \(B\). The contraction has a unique fixed point in this cube and its equations vanish exactly. Lower gauges imply full spectral symmetry on these distinct positive-length rods. The nonzero gaps, endpoint signs and strict signs on the full interiors of the rods, semi-infinite rods included, are interval evaluated on the same box. The latter use polynomial denominators after removing their endpoint factors and Bernstein positivity on compactified intervals. [Inverse transfer](inverse-symmetry-lower-gauges.md) · [Rod signature test](../scripts/split_ring_interval_control.py)

Run `uv run python scripts/ring_partial_balances.py` for the constrained search. Run `uv run python scripts/ring_partial_interval.py --key '0-0-one3-fixed horizon'` for the first row. The remaining four keys in table order are `1-0-one3-fixed horizon`, `4-one3`, `5-one3` and `3-0-one3-fixed horizon`. Two attempts to impose the two outermost corners from the original seeds at these horizon lengths ended with nonzero residuals. Each optimizer evaluation also tested the full discovery criterion on all three ordinary corners. [Search](../scripts/ring_partial_balances.py)

The nonzero determinant of the augmented Jacobian also gives a local sign change of the total product difference within the signed native solutions. Apply the implicit function theorem with the nine right-hand sides \((0,\ldots,0,t)\). For sufficiently small positive and negative \(t\), all eight gauges still vanish, the product difference has the sign of \(t\), and the three individual gaps keep their strict signs. The same open-rod signature tests persist because each successful test consists of finitely many strict coefficient and endpoint inequalities. Thus even the weak one-sided inequalities between the two products fail in arbitrarily small neighborhoods of this witness.

Additional signed seeds extend these controls to \(h=1/100\), where the two pairs have remaining relative gaps 0.354525332 and 0.918464463. Near \(h=0.000329084078375\) the corresponding remaining gaps are 0.040099601 and 0.040951036. These four enclosures follow from the same interval checker with `--source data/ring-alternate-partial-balances.json` and keys `0-one3`, `1-one3`, `4-0-one3-free horizon`, `5-0-one3-free horizon`. [Additional pair fits](../data/ring-alternate-partial-balances.json)

Independent fits to the two terminal corners started at angular jump ratios \(f_1^E/e\) of approximately 0.902, 0.514 and 0.984, thus within their necessary interval \((1/2,1)\). The fixed horizon lengths were 0.01, 0.001 and \(10^{-7}\). Over 23,859 monitored evaluations, the maximum of the two targeted absolute relative gaps fell to 0.10745, 0.03895 and 0.47473, respectively. No full discovery threshold was met. Use `uv run python scripts/ring_partial_balances.py --terminal --iterations 95`. [Terminal-pair data](../data/ring-terminal-pair-search.json)

Two further controls preserve the net exterior product and a single ordinary balance at \(h=1/25\). Corner 2 can balance with gaps \((-0.356863056480605,0,0.356863056480605)\). Corner 3 can balance with \((-0.455463442152403,0.455463442152403,0)\). The 640-bit contraction uses the eight gauge equations, one raw balance equation and the difference of the products of the other two endpoint pairs. All open signs hold, and the opposite remaining relative gaps are necessary algebraically since \((1+g)/(1-g)\) inverts under \(g\mapsto-g\). Use `uv run python scripts/ring_partial_balances.py --corner-product --iterations 42` followed by the interval checker with `--source data/ring-corner-product.json` and either key `1-3-0-one3-fixed horizon` or `2-3-0-one3-fixed horizon`. [Corner and product data](../data/ring-corner-product.json)
