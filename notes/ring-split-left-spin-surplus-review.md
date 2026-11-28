# Independent check of the small-pressure left spin

**Independently reviewed hand proof and exact computation.** The smaller-side argument gives \(|j_2|>E\) throughout \(0<g\le 2/5\), under the hypotheses of the [spin-surplus note](ring-split-left-spin-surplus.md). The argument uses the strict physical budget \(1-E=M+h\). It needs only positive horizon length.

I checked the signed first-row identity directly from the original LT exterior matrices. Write \(a_i,m_i,c_i\) for the negatives of their time, mixed and axial residue entries, with the positive horizon residue retaining its opposite sign. On each ordinary left time pole, for \(b=\beta\),
\[
 (a_i-bm_i)^2=a_i(a_i-2b m_i+b^2c_i).
\]
The physical angular momentum is \(j_2=\sum_{i\le d}(Y-i)m_i\). The node-zero mixed contribution precisely cancels its time contribution in \(E-bj_2\). Weighted Cauchy first charges \(\sum_{0<i\le d}i(Y-i)a_i\), which is bounded by \(d(E-E_0)\). On the opposite side the shifted contribution is bounded by \(b^2(e/Z)\sum_{i>Y}c_i\). Its strict cap \(ux\) follows from \(b^2<1\), \(e/Z<u\) and \(\sum c_i\le1-1/(b^2+x)<x\). Multiplying the two different measured pivots in the finite-value formula recovers the value at zero on the unbalanced controls.

The exact scalar bounds give \(M+h+u/p<7B/4\) and \(g-x^2\ge15B/8\). The latter implies \(0<\kappa=1-x^2-u/p<1\) and \(E_0>1-E+1-\kappa\). The signed Cauchy bound gives \(E^2\le(1-d\kappa)[j_2^2+d(E-E_0)]\), with \(0<1-d\kappa<1\). If \(j_2^2\le E^2\), then \(E_0\le E-\kappa E^2\le 1-E+1-\kappa\), a contradiction. The final gap between \(65/48\) and \((15/14)(20/19)\) is \(1445/6384\).

Three exact real-algebraic infeasibility checks cover the rational comparisons and the final implication. Independent interval evaluations of the native pole sums on three winding-two seven-rod and two eight-rod controls recovered the squared shifted row, its regular value at zero, the signed spin and both distance bounds. Reversing the sign of the mixed spin fails on all five. Both balanced four-rod controls have one ordinary corner. At the six-rod real-frame control the direction has component \(22/91\), and \(j_2=E=0\). [Independent checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_left_spin_surplus_review.py)
