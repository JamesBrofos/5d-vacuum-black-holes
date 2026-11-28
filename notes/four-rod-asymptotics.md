# Specialization of the asymptotic data (25)

**Exact computation.** The normalization of the mass and the four integration constants used in the [matrix reduction](four-rod-reduction.md) follow directly from §5.2 of the 2020 paper. Choose \(8M/(3\pi)=1\), \(z_1=0\), \(z_2=h/2\), \(z_3=(h+d)/2\). Retain the upper horizon twist values \(\chi_1,\chi_2\) and the length \(h\) as free variables. For each of the two finite intervals, 2020 (146)–(147) gives
\[
 X_a(z_{a-1},k)X_a(z_a,k)^{-1}=I+\frac{S_a}{k-z_a},\qquad
 S_a=L_a
 \begin{pmatrix}0&0&-b_0/2\\0&0&-b_1/2\\0&0&z_a-z_{a-1}\end{pmatrix}L_a^{-1}.
\]
Here the lower endpoint potentials vanish by gauge, and \((b_0,b_1)\) denotes the upper endpoint values, equal to \((\chi_1,\chi_2)\) on the horizon. The coefficient of \(1/k\) in the product of the two finite factors is \(S=S_H+S_D\).

With zero-based matrix indices, comparison with the mass and angular momenta in (207) gives \(2S_{00}=1\) and \(-2S_{i0}=j_i\) for \(i=1,2\). Conjugation by the horizon and finite-axis bases in 2021 (4) gives \(2S_{00}=h+\omega_1\chi_1+\omega_2\chi_2\) and \(-2S_{i0}=\chi_i\). This recovers \(\chi_i=j_i\) and \(h=1-\omega_1j_1-\omega_2j_2\).

The remaining components of (207) and the transposed left-axis condition (214) give, respectively,
\[
 (f_0^R,f_1^R)=-2(S_{01},S_{21})=
 (-\omega_1+n f_0^D,\,\omega_1j_2-n(d+nf_1^D)),\qquad
 (f_0^L,f_1^L)=2(S_{02},S_{12})=
 (\omega_2-f_0^D,\,-\omega_2j_1-f_1^D).
\]
These are all of (25). The [symbolic check](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/check_four_rod_asymptotics.py) verifies the finite-factor identity itself before extracting entries, without imposing (26) or (27). It also evaluates the constants at the admissible static point and the balanced ring. At \(n=0\) the identities persist, as expected for an asymptotic reduction.
