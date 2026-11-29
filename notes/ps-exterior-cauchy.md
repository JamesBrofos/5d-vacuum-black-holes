# A Cauchy time for the doubly spinning Pomeransky–Sen'kov exterior

**Proposition.** For every balanced Pomeransky–Sen'kov metric with \(k>0\), \(0<\nu<1\) and \(2\sqrt{\nu}<\lambda<1+\nu\), the stationary coordinate \(t\) is a Cauchy temporal function on the open domain of outer communications of its standard asymptotically flat end. Consequently this exterior is globally hyperbolic. For the opposite time orientation use \(-t\). The result covers all signed axial markings and either Weyl order.

Chruściel, Cortier and García-Parrado (CCG) construct the exterior and its horizon extension. Chruściel and Szybka (CS) prove that \(dt\) is timelike on the exterior. The horizon estimate and the extension argument below show why every inextendible causal curve takes all real values of \(t\). [CCG, §§1, 4, 5.2–5.3, 5.6](https://arxiv.org/pdf/0911.0802v2) · [CS, §§1–2](https://arxiv.org/pdf/1010.0213v1)

## The exterior and the stationary time

Use CCG's mostly plus convention, their \(k,\lambda,\nu,x,y,t,\phi,\psi\) and their \(2\pi\)-periodic angles. Define

\[
 \alpha=\frac{\lambda+\sqrt{\lambda^2-4\nu}}2,\quad
 \beta=\frac{\lambda-\sqrt{\lambda^2-4\nu}}2,\quad
 Q(s)=1+\lambda s+\nu s^2=(1+\alpha s)(1+\beta s).
\]

Thus \(0<\beta<\alpha<1\), since \(\alpha\beta=\nu<1\) and \((1-\alpha)(1-\beta)=1-\lambda+\nu>0\). The outer and inner root ordinates are \(y_h=-1/\alpha\) and \(y_c=-1/\beta\), with \(y_c<y_h<-1\). The standard exterior has \(-1\le x\le1,\ y_h<y\le-1\), with the corner \((-1,-1)\) removed at infinity. CCG §5.6 identifies this component as the domain communicating in both directions with the chosen end in their extension without block identifications. The region between the horizons in the first sign argument of §5.6 is \(y_c<y<y_h\), as follows from their root formulas and \(g^{yy}<0\) there. Its boundary towards the chosen end is \(y=y_h\) and its horizon sections have topology \(S^2\times S^1\). [CCG, (1.1)–(1.3), §5.6 and Fig. 7.1](https://arxiv.org/pdf/0911.0802v2#page=68) · [CS, coordinate ranges after (2.1)](https://arxiv.org/pdf/1010.0213v1#page=2)

CCG §3 proves \(H(x,y)>0\) on the closed exterior coordinate region and removes the apparent poles at \(H(y,x)=0\). The edges \(x=\pm1\) and \(y=-1\) are smooth rotation axes, with the corresponding circles collapsed. At the finite corner \((1,-1)\) take polar radii \(\sqrt{1-x}\) and \(\sqrt{-1-y}\) for the two separate rotation planes. The coefficients are analytic in the squared radii after extracting the polar factors. Each angular diagonal has the elementary-flatness normalization of §5.2, the \(dt\) cross terms contain the corresponding squared radius, and the angular mixed term in (3.4) contains their product. This gives a regular point in the two Cartesian rotation planes. At a smooth axis point, including the corner, choose regular-orbit points \(p_-\ll p\ll p_+\) in small timelike neighborhoods. Each of these communicates in both directions with the end by the regular-orbit argument of §5.6, so the axis point does as well. The only missing spatial limits of the exterior are the outer horizon and the asymptotically flat end. [CCG, (1.1), (3.4), §§3.2–3.6 and 5.2.1–5.2.2](https://arxiv.org/pdf/0911.0802v2#page=42)

Since \(G(s)=(1-s^2)Q(s)\), cancellation of the axis factors in CS (2.1) gives

\[
 g^{tt}=\frac{\Theta(x,y,\lambda,\nu)}
 {(1-\lambda+\nu)H(x,y) Q(x)(1-y)Q(y)} .                       \tag{1}
\]

The denominator is positive in the open exterior, including the smooth axes. CS §2 proves strict negativity of the numerator there by polynomial signs, including separate axis evaluations. Thus \(t\) is smooth and strictly increases along nonconstant future causal curves when the future is chosen by \(dt>0\) at infinity. [CS, (2.1) and the boundary computations on pp. 2–3](https://arxiv.org/pdf/1010.0213v1#page=2)

## A uniform estimate at the horizon

For fixed parameters, the following exact horizon value controls both poles:

\[
 -\Theta(x,y_h,\lambda,\nu)=
 \frac{2(1-\beta)(1+\alpha)^2(1+\beta)^2(\alpha+\beta)^2}{\alpha^3}
 (1+\alpha x)^3(1+\beta x).                                    \tag{2}
\]

To check (2), substitute \(\lambda=\alpha+\beta,\ \nu=\alpha\beta,\ \mathcal D=\alpha-\beta\) into CCG (5.10) at \(y_c=-1/\beta\). Collecting the constant, linear and quadratic coefficients of \(x\) in the large parenthesis gives \(2\alpha^3(\alpha-1)\) times \(1,2\beta,\beta^2\), respectively. The prefactor is \((\alpha+\beta)^2(1+\alpha)^2(1+\beta)^2 Q(x)/(\alpha\beta)^3\). After clearing denominators this is a polynomial identity on the open triangle \(0<\beta<\alpha<1\), hence a polynomial identity in the independent variables. Interchanging \(\alpha\) and \(\beta\) gives (2) at the outer root. Its right-hand side is bounded below by its value at \(x=-1\), which is strictly positive. Polynomial continuity and compactness now bound \(-\Theta\) away from zero over \(-1\le x\le1,\ y_h\le y\le y_h+\delta_0<-1\) for some \(\delta_0>0\). All collar constants may depend on the fixed metric. [CCG, (5.10) and (A.13)](https://arxiv.org/pdf/0911.0802v2#page=41)

Write \(\delta=y-y_h\). CCG (1.1) gives \(g^{ty}=0\) and \(g^{yy}=(1-\nu)^2(x-y)^2(y^2-1)Q(y)/(2k^2 H(x,y))\). For every future causal tangent \(V\) in the collar,

\[
 |dy(V)|\le\sqrt{\frac{g^{yy}}{-g^{tt}}}\,dt(V).
\]

Indeed the unit future normal to the \(t\) slices is \(N=-\nabla t/\sqrt{-g^{tt}}\). Write \(V=A N+W\) with \(W\) tangent to the slice. Then \(|W|\le A=dt(V)/\sqrt{-g^{tt}}\), and \(\nabla y\) is tangent to the slice with squared norm \(g^{yy}\). This argument applies in smooth charts on the axes as well. Dividing by (1) gives

\[
 \frac{g^{yy}}{-g^{tt}}=
 \frac{(1-\nu)^2(1-\lambda+\nu)(x-y)^2(y^2-1)(1-y)Q(x)}
      {2k^2(-\Theta)}\, Q(y)^2 .                                \tag{3}
\]

The prefactor is positive and bounded on the closed collar. Since \(Q(y)=\nu\delta(y-y_c)\), (3) implies \(|d\log\delta(V)|\le C\,dt(V)\) throughout the open collar. In particular the globally defined function \(\max(0,\log(\delta_0/\delta))\) varies by at most \(C|\Delta t|\) on any causal segment. This covers curves that enter the collar repeatedly. [CCG, (1.1)](https://arxiv.org/pdf/0911.0802v2#page=3) · [CS, (2.1)](https://arxiv.org/pdf/1010.0213v1#page=2)

## Infinity, compact shells and inextendible curves

In CCG's Cartesian coordinates \(X=(x^1,\ldots,x^4)\) on the end, \(x^0=t\), \(r=|X|\) and \(g-\eta=O(r^{-2})\) uniformly, including both angular axes. Choose \(R\) so that \(\|g-\eta\|\le1/2\) in the Euclidean operator norm for \(r\ge R\). If \((s,w)\) is a future causal velocity there, \(0\ge g((s,w),(s,w))\ge-3s^2/2+|w|^2/2\). Hence \(|dr|\le|dX|\le\sqrt3\,dt\) along causal curves. The same variation bound applies to \(\max(0,r-R)\) extended by zero to the rest of the exterior. [CCG, (5.15)–(5.22)](https://arxiv.org/pdf/0911.0802v2#page=45)

Suppose that a future-inextendible causal curve starting at a fixed point has \(t\) bounded above by \(T<\infty\). The two variation bounds give \(\delta\ge\epsilon>0\) and an upper bound on the end radius. The remaining part of the closed \((x,y)\) rectangle is compact after excising the open neighborhoods of \(y=y_h\) and \((-1,-1)\) these bounds exclude. Its product with the compact angular torus, quotiented by the circles that collapse on the axes, is compact. With \(t\) in a closed bounded interval the curve therefore stays in a compact subset of the smooth exterior.

Fix any smooth positive definite auxiliary metric there. On the future causal unit vectors over this compact set, \(dt(V)\) has a strictly positive minimum. Integrating \(|V|_{\rm aux}\le C' dt(V)\) gives a unique endpoint of the curve at \(t=\sup_\gamma t\), by compactness and the Cauchy criterion. A short future timelike arc from the endpoint extends the curve. The contradiction proves that \(t\) is unbounded above. Reversing the time orientation proves the past statement with \(-t\). Every two-sided inextendible causal curve therefore takes each real \(t\) exactly once. The levels of \(t\) are smooth spacelike Cauchy hypersurfaces, which proves global hyperbolicity. [Geroch, *Domain of Dependence*](https://doi.org/10.1063/1.1665157)

## The comparison slice and the ring parameter range

For the horizon-cut condition of Hollands–Yazadjiev §2(a), one can also choose a slice meeting the future horizon away from its bifurcation surface. From (2)–(3), the smooth positive function \(\delta\sqrt{-g^{tt}/g^{yy}}\) has the constant boundary value

\[
 \sigma=\frac{2k\alpha(1+\beta)(\alpha+\beta)}
 {(1-\alpha\beta)(1-\alpha)(\alpha-\beta)} .
\]

This is the positive outer-horizon value in CCG (4.8). In particular \(\sqrt{-g^{tt}/g^{yy}}=\sigma/\delta+O(1)\) uniformly in \(x\). Choose \(A\) larger than the absolute bound on this remainder by at least one. On a sufficiently small collar, \(0<\sigma/\delta-A<\sqrt{-g^{tt}/g^{yy}}\). Let \(F=t+f(\delta)\), where \(f'=\chi(\delta)(\sigma/\delta-A)\) with a smooth cutoff \(\chi=1\) near zero and \(\chi=0\) outside that collar, \(0\le\chi\le1\), and choose \(f=0\) outside. By \(g^{ty}=0\), \(dF\) is timelike. Moreover its squared norm stays strictly negative at the horizon: \(g^{yy}/\delta\) has a positive uniform limit there, and \(\sqrt{-g^{tt}/g^{yy}}-f'\ge1\) near it. In CCG (4.1)–(4.3), \(u=t+\sigma\log\delta\) is smooth at the future horizon at finite \(u\) (\(\hat u=e^{u/(2\sigma)}>0,\ \hat v=\delta/\hat u\)). There \(F=u-A\delta+\mathrm{constant}\). Thus \(F=0\) is a connected acausal spacelike graph on the exterior, agrees with \(t=0\) at infinity and closes smoothly at a single compact \(S^2\times S^1\) cross section of the future horizon. The stationary flow acts by all real \(t\) translations. The distinct roots give the nondegenerate bifurcate extension in CCG §4. This supplies the slice together with the global hyperbolicity required in §2(d). [CCG, (4.1)–(4.8)](https://arxiv.org/pdf/0911.0802v2#page=26) · [Hollands–Yazadjiev, §2(a)–(d)](https://arxiv.org/pdf/0812.3036v2#page=5)

The parameters \((\alpha,\beta)\) above are \((\mu,\nu)\) in the ring parametrization of Lucietti–Tomlinson (272), by Chen–Hong–Teo (B.4). In particular the proof covers their entire open two-spin range. Changing the sign of a marked axial generator changes its signed angular momentum and preserves the causal argument. Reversing the Weyl coordinate exchanges the two diagram orders. Reversing the time orientation uses \(-t\) as the increasing Cauchy time and \(-t+f(\delta)\) for the corresponding future-horizon cut. The singly spinning boundary \(\beta=0\) has its own published global-hyperbolicity proof for the standard Emparan–Reall extension. Its exterior is causally convex as \(I^+(M_\infty)\cap I^-(M_\infty)\), so the causal diamonds between exterior points are compact there as well. The degenerate horizon \(\alpha=\beta\) lies outside the comparison. [Chen–Hong–Teo, (B.4)](https://arxiv.org/pdf/1108.1849v2#page=20) · [Lucietti–Tomlinson, (270)–(276)](https://arxiv.org/pdf/2008.12761v2#page=48) · [Chruściel–Cortier, §§4.1, 4.4](https://arxiv.org/pdf/0807.2309v3#page=10)

The proposition concerns the balanced \(n=0\) rod diagram itself. For an exact two-spin control take \(k=1,\ \alpha=1/2,\ \beta=1/4\), giving \((\lambda,\nu)=(3/4,1/8)\), \(y_h=-2,\ y_c=-4\). At the two horizon poles (2) gives \(-\Theta(-1,y_h)=18225/8192\) and \(-\Theta(1,y_h)=820125/8192\). The limit of (3) divided by \(\delta^2\) is \(49/3600=\sigma^{-2}\) at both poles and throughout the horizon. [Reproducible symbolic check of (2), (3) and the horizon limit](../scripts/check_known_exterior_families.py)

## Independent adversarial review

**F (hand proof).** The strongest objection is that a temporal coordinate can have finite range along an inextendible causal curve. The stable-causality polynomial controls the entire outer collar, including both axes. The simple root supplies the additional estimate on \(d\log(y-y_h)\) in (3). The Cartesian speed estimate at infinity and the compact-shell argument then give the Cauchy property in the full open exterior. All constants refer to a fixed subextremal member. For the HY slice one also needs acausality in the spacetime: the exterior \(I^+(E)\cap I^-(E)\) of the chosen end is causally convex by the timelike push-up property. Within it \(F\) is temporal. In the smooth horizon chart its zero graph meets the **future** component \(\hat v=0,\hat u>0\). This verifies the sign and the acausality of the open slice independently of the choice of angular orientations. The singly spinning limit uses the separate published theorem. [CCG, (4.1)–(4.8) and §5.6](https://arxiv.org/pdf/0911.0802v2#page=26) · [CS, (2.1) and its sign domain, pp. 2–3](https://arxiv.org/pdf/1010.0213#page=2) · [CC, §4.4](https://arxiv.org/pdf/0807.2309v3#page=10)

**Fresh recheck of the future cut.** Constant stationary-time slices close at the bifurcation surface in the Kruskal coordinates. With \(s=y-y_h\), \(u=t+\sigma\log s\) and \(\sigma>0\), finite \(u\) reaches \(V=0,U>0\) in the chosen time orientation. There \(g^{uu}\) is bounded and \(g^{uy}=\sigma g^{yy}/s\) has a positive uniform lower bound on the compact cross section. Taking a sufficiently large fixed \(A\) makes \(d(u-As)\) timelike through that section. In the exterior collar its interpolation with \(dt\) stays in the same temporal cone. This gives the future cut required in HY §2(a), in addition to the exterior Cauchy levels for §2(d). [CCG §4](https://arxiv.org/pdf/0911.0802v2#page=26) · [HY §2](https://arxiv.org/pdf/0812.3036v2#page=5)
