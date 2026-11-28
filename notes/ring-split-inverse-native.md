# Finite reconstruction of the original six-rod boundary data

**Hand derivation awaiting independent review.** Fix the nonzero singleton winding \(b\) in the surviving order \(L,R,(b,1),H,(b,1),R\) and use the canonical complement \(L\) on the first finite axis and \(R\) on the other two. On the fully balanced chart the [time reconstruction](ring-split-time-reconstruction.md) leaves at most sixteen candidate sets of native spins, velocities and endpoint jumps per seven prescribed real numbers \((s,l,h,e,P,r,q)\), after simultaneous reversal of both spins. The statement concerns candidate data of the original LT boundary system, and requires \(J=bj_1+j_2\ne0\). The [projected-zero exclusion](ring-split-projected-zero.md) covers the complementary sheet. These real parameters have not been classified.

Choose \(\alpha>0\), allowed by reversal of both spin signs and time potentials. Recover the five time masses \(E_0,V,X,B,U\) as in the cited reconstruction, and solve its strictly convex right quadratic for \(j_1\). Its third moment gives \(j_2^2\), and \(bj_1 j_2<0\) fixes the sign. Choose the remaining signs of \(\beta,\tau,z\), whose squares are \(E_0/(Y P)\), \(V/[(l+h)r]\), and (1) of the reconstruction multiplied by \(r\). The [three-row kernel](ring-split-six-kernel.md) ensures \(z\ne0\). There are at most two right roots and at most eight subsequent sign choices.

The native jumps are then fixed:
\[
\begin{aligned}
 f_1^A&=sz,& f_1^D&=\frac lJ[(l+h)r\tau-j_1],&
 f_1^E&=\frac eJ[Wq\alpha-j_1],\\
 f_0^A&=\tau+\beta z,&
 f_0^D&=\frac{E_0+V+X-\beta j_2-f_0^Aj_1}{J},&
 f_0^E&=\frac{U+B-\alpha j_1}{J}.
\end{aligned}
\]
The first left mixed reading is the [residue at \(s\)](ring-split-six-no-diagonal-collapse.md). At the right endpoint the reverse exterior first time column has mixed component
\[
 S_{10}(y)=\frac{-j_1-f_1^E J/(y-Y)}{(y-Z)(y-d)} .
\]
Indeed the right singleton contributes the reverse spatial factor \(I-C_E( b,1)/(y-Y)\) on the column \((-j_1,-j_2)^T\), with \((C_E)_1=-f_1^E\). Its residue at \(Z\) is \(-q\alpha\). For the first finite time reading, carrying the upper native \(A\) column \((f_0^A,f_1^A,1)\) back to \(L\) gives time and angular components \(f_0^A-\beta z,-z\) when its \(A\) pivot is one. The torque-weighted time mass on each side is \(j\) paired with its sum of time jumps, by the [native exterior coefficient](ring-time-budget.md). These two contractions give \(f_0^D,f_0^E\) above. Finally the original normalized exterior jumps give
\[
       (\omega_1,\omega_2)
        =(\alpha+f_0^A+b(f_0^D+f_0^E),\,\beta+f_0^D+f_0^E).
\]
This also reproduces \(\omega\cdot j=1-h\) by the mass sum. The remaining LT normalization determines the exterior angular readings.

The resulting list may be empty or contain extraneous candidates. For an algebraic balance decision at given lengths and residues, replay the native lower gauges, spectral symmetry, measured residues, strict signs, and requested ordinary equalities on each candidate. A successful algebraic test is subject to the study's open-rod verification and discovery rule. This identifies a finite alternative to solving directly for continuous native velocities and potentials at fixed corner magnitudes.

The [reconstruction and original-matrix replay](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_inverse_native.py) accept rational or exact-real data and interval data with separated square-root decisions. For off-balance inputs use the unequal magnitudes as in the time reconstruction. The checked rotating off-balance chart has \(B,U>0, J\ne0, z\ne0\); both signs of \(j_2\) are enumerated since the balance cancellation theorem does not apply. For the two independent winding-one and winding-two interval controls this gives 32 candidate sign branches each. Exactly one branch in each list encloses the complete input spectrum, including every finite jump and both horizon velocities. Every replay uses the shared discovery guard.
