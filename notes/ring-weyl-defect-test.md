# A pointwise test of a Weyl-factor approach

The four-dimensional multi-horizon uniqueness argument of Han, Khuri, Weinstein and Xiong derives a drift inequality for the Weyl conformal factor. For a bounded smooth axis in that setting its boundary value is the logarithmic angle defect. We tested the corresponding factor for a chosen collapsing circle in five dimensions. Even the regular Schwarzschild–Tangherlini solution gives a strictly negative value for the proposed nonnegative left-hand side. The obstruction is local and precedes any choice of boundary conditions in the maximum principle. [Han et al., arXiv:2608.23325v2, Lemma 4.1, equations (4.1)–(4.2)](https://arxiv.org/html/2608.23325v2#S4.SS1)

Consider the orthogonal five-dimensional vacuum Weyl equations, with three potentials \(U_j\) summing to \(\log\rho\). Each satisfies \(\Delta_2U_j+\rho^{-1}\partial_\rho U_j=0\). For an axial coordinate \(i\), the logarithm of the limiting radius-to-circumference factor is \(\alpha_i=\nu+\log\rho-U_i\). Set \(W_j=U_j-\mathbf1_{j=i}\log\rho\). Write \(v=\partial_\rho W, u=\partial_z W\). The two Weyl quadratures give
\[
  \partial_\rho\alpha_i=\rho(|v|^2-|u|^2)/2,\qquad
  \partial_z\alpha_i=\rho\, v\cdot u,\qquad
  \Delta_2\alpha_i=-(|v|^2+|u|^2)/2.
\]
The last identity follows by differentiating and using the harmonic equations. The drift sum \(\Delta_2\alpha_i+|\nabla\alpha_i|/\rho\) is nonpositive, strictly so whenever \(|v|^2|u|^2>(v\cdot u)^2\). In four static dimensions the space of zero-sum potentials has dimension one and both vectors are proportional. [Harmark, hep-th/0408141v2, equations (1.4)–(1.6)](https://arxiv.org/pdf/hep-th/0408141v2#page=4)

As an exact control put the two endpoints of a static spherical horizon at \(-1,1\) and let \(\mu_a=\sqrt{\rho^2+(z-a)^2}-(z-a)\). Choose the left exterior circle. Then
\[
 W=\tfrac12\big(\log(\mu_{-1}/\mu_1),-\log\mu_{-1},\log\mu_1\big).
\]
At \((\rho,z)=(\sqrt3,0)\) the two-gradient Gram determinant is \(1/64\) and the drift sum is \(-1/24\). A different scalar quantity, or an additional global input on the second spatial polarization, would be needed for this route. The test concerns an interior point of a smooth single-horizon vacuum solution; it decides no rotating ring balance. [Exact computation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_weyl_defect_test.py) · [Static limit of the Myers–Perry rods, Harmark §5.2](https://arxiv.org/pdf/hep-th/0408141v2#page=23)
