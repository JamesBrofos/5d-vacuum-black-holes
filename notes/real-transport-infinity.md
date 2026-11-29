# The infinity normalization from weak asymptotic flatness

**Hand proof, four spatial dimensions.** Take the asymptotically flat end in Hollands–Yazadjiev (HY), §2, with the stationary time translation and the two rotations in orthogonal Cartesian planes. Assume the derivative estimates of their (1) for some \(\alpha>0\) and the stationary vacuum equations. For every fixed real \(k\), the two relative transports in the real-parameter proof tend to the identity at their common comparison point. Their conserved pairing is therefore \(C=\operatorname{diag}(-1,1,-1)\). This proof needs only a Cartesian monopole with a differentiated remainder. It permits higher-order logarithms and vanishing angular momenta. HY give the more detailed orbit-space expansion (64)–(67). Beig–Chruściel open §4 in odd spacetime dimension at least seven. Their footnote 2 on p. 2 describes the dimension-independent elliptic expansion argument. They explicitly leave rotating compactification analyticity open in four spatial dimensions; the finite-order estimate below is derived here in that dimension. [HY, pp. 4, 26–27](https://arxiv.org/pdf/0812.3036v2#page=26) · [Beig–Chruściel, footnote 2, p. 2 and (4.3)–(4.6), p. 7](https://arxiv.org/pdf/gr-qc/0612012#page=7) · [Real transport proof](direct-rod-identities.md)

## One differentiated Cartesian multipole

Use \(s=|x|\) for Cartesian radius. Write \(O_\infty(s^{-\gamma})\) for scaled derivative bounds of every fixed finite order. In particular \(\partial^j O_\infty(s^{-\gamma})=O(s^{-\gamma-j})\). There are stationary harmonic spacetime coordinates in an outer end, with the two torus actions still the exact linear rotations. Here is a construction that also applies when HY's original decay exponent is small.

Choose \(0<\beta<\min(\alpha,1)\), set \(\delta=1-\beta\), and seek harmonic coordinates \(x^\lambda+f^\lambda(x^1,\ldots,x^4)\), including a time correction. On time-independent functions \(\Box_g=L=\Delta+a^{ij}\partial_{ij}+b^i\partial_i\), where \(a=O_\infty(s^{-\alpha})\), \(b=O_\infty(s^{-1-\alpha})\). The sources \(-\Box_g x^\lambda\) are \(O_\infty(s^{-1-\alpha})\). Extend coefficients and sources with an invariant radial cutoff equal to one outside twice a large radius \(s_0\) and zero inside \(s_0\). A right inverse for the flat Laplacian on the whole space, for weights \(0<\delta<1\), is

\[
 Nf(x)=\int_{\mathbb R^4}\big[\Gamma(x-y)-\Gamma(-y)\big] f(y)\,dy,
 \qquad \Gamma(x)=-1/(4\pi^2|x|^2).
\]

It maps the weighted Hölder norm \(C^{0,\sigma}_{\delta-2}\) to \(C^{2,\sigma}_{\delta}\) for \(0<\sigma<1\), where the weights use \(s_0+|x|\) and the norms are the usual rescaled norms on balls of radius comparable to this weight. To see the zeroth-order estimate, separate \(|y|<|x|/2\), the middle annulus, and \(|y|>2|x|\); in the last region the kernel difference is \(O(|x|\,|y|^{-3})\). The middle singularity is locally integrable; after the zeroth-order bound, the interior Schauder estimate on scaled balls bounds the two derivatives and the Hölder seminorm. Rescaling by \(s_0\) gives a bound independent of \(s_0\). Consequently \(N(L-\Delta)\) has operator norm \(O(s_0^{-\alpha})\). A convergent Neumann series solves \(Lf^\lambda=-\Box_g x^\lambda\) on the end with \(f^\lambda=O_\infty(s^{1-\beta})\). Higher derivatives follow from interior elliptic estimates. The radial inverse, cutoff, source tuple and its unique series are torus-equivariant. The spatial coordinate map is a diffeomorphism sufficiently far out: one may take \(s_0\) large enough that its globally constructed correction has gradient norm less than one, by the same scaled estimate; it is then proper with invertible derivative. The corrections preserve stationarity and the metric falloff to order \(O_\infty(s^{-\beta})\).

**Published spatial-coordinate theorem.** On the stationary timelike end write
\(A^{ij}=\sqrt{|\det g|}\,g^{ij}\), for spatial indices in the original HY chart. This is a positive definite symmetric density; in a stationary splitting, \((g^{ij})\) is the inverse of the positive orbit metric of the time translations. In four spatial dimensions the Riemannian metric with coefficient matrix \(h=(\det A)^{1/2}A^{-1}\) has \(\sqrt{\det h}\,h^{ij}=A^{ij}\). Therefore for a time-independent scalar, \(\Box_g f=(\sqrt{\det h}/\sqrt{|\det g|})\Delta_h f\). The metric h satisfies differentiated HY decay at infinity. Cap the end smoothly over a ball by interpolating h with the Euclidean metric using a torus-invariant radial cutoff. Bartnik's Theorem 3.1, (3.1), yields spatial harmonic coordinates asymptotic to the original ones at any smaller nonexceptional rate \(0<\beta<\min(1,\alpha)\). Torus averaging \(y(x)\mapsto\int_{T^2} O^{-1}y(Ox)\,dO\) preserves harmonicity and the asymptotic identity derivative. The averaged map gives coordinates sufficiently far out (equivalently extend its small derivative correction by cutoff and apply the global inverse estimate). For time the equation is inhomogeneous, \(\partial_i(A^{ij}\partial_j f)=-\partial_i(\sqrt{|g|}g^{i0})\); the normalized Newton construction above solves it with invariant f. Beig–Chruściel give the corresponding time gauge in (4.5) and the stationary elliptic system in (4.3). These two operations preserve the exact time translation and angular markings at infinity. [Bartnik, Theorem 3.1 and (3.1)](https://doi.org/10.1002/cpa.3160390505) · [Beig–Chruściel, §4](https://arxiv.org/pdf/gr-qc/0612012#page=7)

In these coordinates put \(h=g-\eta\) in Cartesian components. The Ricci identity in harmonic spacetime coordinates expresses \(g^{ij}\partial_{ij}h\) as terms quadratic in first derivatives with smooth metric coefficients, since \(\partial_0 g=0\). Thus \(h=O_\infty(s^{-b})\) implies \(\Delta h=O_\infty(s^{-2-2b})\). Extend \(h\) to the whole space with a cutoff. Its Newton potential for the extended \(\Delta h\) agrees with the extended \(h\), by the uniqueness of an entire harmonic difference tending to zero. The same three-region bound for the ordinary Newton kernel improves the decay to \(O_\infty(s^{-b'})\) for every \(0<b'<\min(2b,2)\). At a borderline power this choice of strict exponent absorbs logarithms. Interior rescaled elliptic estimates give the differentiated bounds. Starting with \(b=\beta\), finitely many iterations reach \(3/2<b<2\). The new source then has a finite absolute first moment. Expansion of \(\Gamma(x-y)\) to its constant term on \(|y|<|x|/2\), with error \(O(|y|s^{-3})\), and the tail bound \(O(s^{-2b})\) give

\[
                   h_{\mu\nu}=A_{\mu\nu}/s^2+O_\infty(s^{-3}).      \tag{1}
\]

Scaled interior estimates again differentiate the remainder. Uniqueness of its constant coefficient makes \(A\) invariant under the two linear rotations. Hence \(A_{0i}=0\), the mixed block of \(A\) between the two rotation planes vanishes, and its restriction to each plane is scalar. This weaker statement avoids needing the isotropic value of the mass coefficient.

## Uniform weights up to the two axes

Restrict to the meridian \(x=(p,0,q,0)\). Allow signed \(p,q\) for parity arguments, and take the positive quadrant for the quotient. The rotational fields on the meridian are \(m_1=p\partial_2\), \(m_2=q\partial_4\). On a dyadic annulus of physical size \(s_0'\), write \(S=s_0'\), \(X=p^2/S^2\), \(Y=q^2/S^2\); then \(X+Y\asymp1\). Below \(O_m\) means a uniform \(C^m\) norm in these two variables, for each fixed \(m\).

The \(02\) Cartesian remainder is odd in \(p\); the \(24\) remainder is odd in both \(p,q\). Their monopoles in (1) vanish. Division of an odd smooth function by its signed coordinate is bounded in the rescaled norms by using the integral of its derivative. Even smooth functions have bounded derivatives in the squared coordinate of each prescribed finite order, by Taylor expansion with integral remainder. On the annulus only one coordinate can be small at once, so these divisions can be done on slightly enlarged annular patches with the same bounds. With \(G\) the Gram in the fixed Killing basis, this gives

\[
\begin{array}{lll}
 G_{00}=-1+O_m(S^{-2}),&G_{01}=X O_m(S^{-2}),&G_{02}=Y O_m(S^{-2}),\\
 G_{11}=S^2 X(1+O_m(S^{-2})),&G_{22}=S^2 Y(1+O_m(S^{-2})),&G_{12}=XY O_m(S^{-1}).
\end{array}                                                        \tag{2}
\]

For instance \(G_{12}=pq\,h_{24}\) has one factor \(pq\) from the fields and a second in the rescaled remainder from parity. In particular it tends to zero even though an undifferentiated Cartesian \(O(s^{-2})\) estimate alone would have allowed a bounded cross term.

Here the Weyl functions can be compared with the flat ones through the same order needed for transport. The determinant of (2) gives \(\rho=pq(1+O_m(S^{-2}))\). In signed, rescaled meridian coordinates the orbit metric equals \(dp^2+dq^2+O(S^{-2})_{ij}\,dx^i dx^j\), \((x^1,x^2)=(p,q)\), with bounded rescaled derivatives through each order. Indeed the Gram in the normalized orbit frame \((\partial_t,p^{-1}m_1,q^{-1}m_2)=(\partial_t,\partial_2,\partial_4)\) is uniformly invertible; its Schur complement in the full Cartesian metric is exactly the orbit metric even as a signed radius tends to zero. The off-diagonal meridian entry is odd in both signed radii and its diagonals are even. Choosing the sign of the Hodge star to match the prescribed exterior rods, \(dz=*d\rho\) consequently gives

\[
 z=(q^2-p^2)/2+O(\log S),\qquad d\big[z-(q^2-p^2)/2\big]=O(S^{-1}).
\]

The value bound follows by radial integration, uniformly in angle from a fixed inner semicircle. The differentiated error has all rescaled derivative bounds from the Hodge equation. The difference in brackets has an even extension in each signed radius: \(\rho\) extends oddly across each reflection and the Hodge star changes sign under each orientation-reversing meridian isometry. Hence dividing the value formula by \(S^2\) gives an \(O_m(S^{-2}\log S)\) error in \(X,Y\).

Set \(U=u/S^2, V=v/S^2\), using the real transport coordinates centered at any fixed \(k\). The formulas for \(u,v\) now give

\[
 U=X(1+O_m(S^{-2}\log S)),\qquad V=Y(1+O_m(S^{-2}\log S)).       \tag{3}
\]

In fact where \(Y\) is bounded below, the formula for \(V\) gives the stated relative error directly, because the square-root radicand is bounded away from zero after scaling. Then \(UV=XY(1+O_m(S^{-2}))\) gives the relative error for \(U\), including at \(X=0\). Where \(X\) is bounded below the roles interchange. The Jacobian tends uniformly to the identity, and the local inverse has the same relative and differentiated estimates. These bounds justify use of \(U,V\) in (2) uniformly through the regular axes.

## The transport error on the two characteristic segments

Factor \(G=K G_0\), \(G_0=\operatorname{diag}(-1,u,v)\). From (2)–(3), with \(\ell=1+\log S\), the entries of \(K-I\) and their \(U,V\) derivatives obey the following orders on the annulus:

\[
 \begin{pmatrix} S^{-2}&S^{-4}&S^{-4}\\
 S^{-2}&\ell S^{-2}&S^{-3}\\ S^{-2}&S^{-3}&\ell S^{-2}\end{pmatrix}.              \tag{4}
\]

At fixed \(\rho^2=uv\), \(\partial_z=2(-U\partial_U+V\partial_V)/(S^2(U+V))\). Write \(J_0=(G_0)_zG_0^{-1}=\operatorname{diag}(0,-2,2)/(u+v)\). Then

\[
 G_zG^{-1}-J_0=(K_z+[K,J_0])K^{-1}.
\]

The entrywise bounds for this difference are \(S^{-2}\) times (4), since the off-diagonal entries of \(K^{-1}\) satisfy the corresponding bounds by cofactors. On \(u=R,0\le v\le R\) and \(v=R,0\le u\le R\), respectively, \(S\asymp\sqrt R\) by (3). Multiplying by the flat frame and its inverse on the appropriate sides costs at most \(O(S^2)\) on entries from time to an angular slot and on entries between the two angular slots; angular-to-time entries stay bounded under this conjugation. Thus the conjugated coefficient is \(O(S^{-3})\). The integration length is \(R=O(S^2)\), giving an \(O(R^{-1/2})\) accumulated error.

Use precisely the exterior complements of LT (45), (50)–(51): \(u_L=m_1\) on the left and \(u_R=m_2\) on the right, in the fixed Cartesian angular basis. Their respective potentials admit the prescribed zero gauges directly. For example on the side where the third slot collapses, \(\lim_{\rho\to0}\rho G_\rho G^{-1}=K\operatorname{diag}(0,0,2)K^{-1}\) because \(K\) is smooth in \(U,V\) and \(k\ne z\) there. The two upper entries of its last column are \(O(S^{-4})\) and \(O(S^{-3})\) by (4). LT (94) identifies their negatives with the two potential derivatives in increasing \(z\). Since \(|z|\asymp S^2\) on an exterior, the integrals converge at infinity and the gauged potentials are respectively \(O(|z|^{-1})\) and \(O(|z|^{-1/2})\). The other exterior interchanges angular slots. The standard complements matter. Already in flat space the left choice \(u_L=m_1+n m_2\), with \(m_2\) collapsing, changes the adapted angular off-diagonal entry of the limiting current to \(2n\); hence the corresponding derivative from (94) is \(-2n\). A nonzero \(n\) is incompatible with vanishing of that potential at infinity. A constant shift of either potential column multiplies its rod frame on the right by a constant shear. If those shears in the fixed basis are \(E_L,E_R\), the pairing becomes \(E_R^T C E_L\). This identifies exactly which physical gauges give (202). [LT (45), (50)–(51), (93)–(96)](https://arxiv.org/pdf/2008.12761v2#page=15)

At \(u=v=R\), (2)–(3) give \(G_{00}=-1+O(R^{-1}),\ G_{0i}=O(R^{-1}),\ G_{ii}=R+O(\log R),\ G_{12}=O(R^{-1/2})\). The inverse angular cross term is \(O(R^{-5/2})\), so its product with two flat entries of size \(O(R)\) is \(O(R^{-1/2})\). The time-angular and diagonal terms also give vanishing errors. With the relative-frame estimates above this proves that the constant pairing equals \(C\).

**Controls.** Both signs of the two-spin Myers–Perry metric and the static zero-spin limit are compatible with (2); the explicit Gram has \(G_{12}=a b\sin^2\theta\cos^2\theta/\Sigma\) in unit mass parameter, with \(\Sigma\asymp s^2\) in the end. The Tangherlini and flat controls compute the normalized pairing in the entire open half-plane. Smooth local rod data without an asymptotically flat end admit exponentially varying uncollapsed blocks, as in the companion note. [Harmark, (5.11)–(5.13), pp. 21–22](https://arxiv.org/pdf/hep-th/0408141v2#page=23) · [Exact real-transport checks](../scripts/check_real_rod_transport.py)

## Independent adversarial reviews

- **C1, established for the normalized pairing (hand proof).** A bounded correction to the original stationary time is too strong. Even Minkowski space in the weak HY coordinates obtained by adding s^{1−α} to time (0<α<1), or log s (α=1), can require an unbounded time correction. Its derivative decays. The positive weight in the coordinate construction allows exactly this. The leading angular cross term in a normalized frame is amplified by one power of R; its integrated error is O(R⁻¹ᐟ²). The standard axial complements and the two zero potential gauges fix the constant.
- **C2, established for the actual relative frames (hand proof).** The order of matrix factors matters. Write F=F₀Δ. In the pairing the two relative errors multiply the bounded middle matrix F₀,Rᵀg⁻¹F₀,L on its left and right. An absolute bound on F−F₀ does not follow from the relative estimate. On each outer rod LT (94) gives b′_i=−2 lim g_ic/g_cc in the standard adapted basis with collapsing slot c; the angular factors in the Gram estimate make the potential integral converge. The exact flat matrices admit the rationalizations in the [complex semicircle note](bz-complex-spatial-infinity.md). [LT (85), (93)–(96), (196)–(202)](https://arxiv.org/pdf/2008.12761v2#page=35)

## Blind re-derivations of the infinity pairing

The first reviewer rationalized LT's flat frames directly. Write \(r=\sqrt{\rho^2+z^2}\), \(D=\sqrt{\rho^2+(z-k)^2}\), \(A=r-z\), \(B=r+z\). Their diagonal entries are \((-1,-A/(r-k+D),r+k+D)\) on the left and \((-1,-(r-k+D),-B/(r+k+D))\) on the right. The cross-pairing with the flat Gram is exactly \(\operatorname{diag}(-1,1,-1)\), including the removable value at \(k=0\) on the respective comparison sectors. On an interior ray the two large frame entries amplify the inverse angular cross term to the order of \(G_{12}\). This isolates the need for \(G_{12}=o(1)\). The reviewer used HY's asymptotic expansion as a route to the angular weights, conditional on differentiated remainders uniform up to the axes. Our derivation obtains the weaker integrable error directly from the Cartesian monopole, parity and scaled derivative bounds. [HY (64)–(67)](https://arxiv.org/pdf/0812.3036v2#page=26) · [LT (196)–(202)](https://arxiv.org/pdf/2008.12761v2#page=35)

The second reviewer started with a sufficient Cartesian estimate, a torus-equivariant harmonic expansion with constant monopole and a differentiated remainder of order \(R^{-2-\epsilon}\). Rotation invariance kills the time–space and cross-plane monopoles. Contraction gives \(G_{0i}=O(R^{-1-\epsilon})\) and \(G_{12}=O(R^{-\epsilon})\), with the vanishing angular factors restored on rescaled annuli. Unlike the rectangular characteristic paths above, both reviewers compared frames on their respective closed half-circles. In the relative angular ODE the largest conjugating weight is of Weyl-radius order, and the extra decay in the angular columns leaves an integrable angular error tending to zero. Both reviewers identified the same qualification: a bare coordinate falloff without the harmonic improvement and differentiated control through the axes does not justify that estimate. The second derivation uses the monopole expansion as a sufficient premise; the bootstrap and Weyl-coordinate comparison supplying it are given above. [LT (195)–(204)](https://arxiv.org/pdf/2008.12761v2#page=35)
