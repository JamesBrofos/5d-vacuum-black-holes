# Physical intervals and signed angular momenta of the comparison metrics

Use primitive angular fields of period $2\pi$, Newton's constant $G_5=1$, and the repository's normalization $\alpha=8M/(3\pi)$, $j_i=\sqrt{27\pi/32}\,J_i/M^{3/2}$. A physical Weyl interval of length $l$ has normalized length $2l/\alpha$. The two angular fields are ordered once at infinity. A reflection of the Weyl coordinate exchanges the fields when restoring the standard exterior labels. Reversing the representative of one shrinking circle is independent of the two angular orientations. [LT (218)–(220)](https://arxiv.org/pdf/2008.12761v2#page=39)

## Three intervals

Write $a,b$ for Harmark's metric rotations divided by $\rho_0>0$ and $R=r_+^2/\rho_0^2$. The dimensionless horizon polynomial is $(R+a^2)(R+b^2)-R$. Its two roots differ by $H=\sqrt{(1-(a+b)^2)(1-(a-b)^2)}$. The Weyl endpoints are $\pm\rho_0^2 H/4$. For the velocities $u,v$ in LT's range $u^2,v^2<1$, set $D=1-u^2v^2$. Substitution gives
\[
 a=u(1-v^2)/D,\quad b=v(1-u^2)/D,\quad H=(1-u^2)(1-v^2)/D,\quad R=H/D .
\]
In particular $H,R>0$. The identities $u(R+a^2)=a$ and $v(R+b^2)=b$ recover the velocities, including either zero spin. With $M=3\pi\rho_0^2/8$, the two independently supplied physical momenta $J_i=\pi\rho_0^3 (a,b)_i/4$ normalize to $(a,b)$. These formulas determine the repository's three-interval record, including the static point. [Harmark (5.11)–(5.20)](https://arxiv.org/pdf/hep-th/0408141v2#page=23) · [LT (243)–(248)](https://arxiv.org/pdf/2008.12761v2#page=43)

Conversely start with the independent signed rotations $|a|+|b|<1$. Both factors under the square root are positive. At the outer root write $P=R+a^2$ and $Q=R+b^2$. Then $PQ=R$, $P+Q-1=H>0$. For $u=a/P$, $v=b/Q$ this gives $u^2P+Q=v^2Q+P=1$. Hence $u^2,v^2<1$ and $P(1-u^2v^2)=1-v^2$, $Q(1-u^2v^2)=1-u^2$. Multiplication by $u$ and $v$ recovers the displayed rotations. The theorem starts at an arbitrary subextremal metric. Indexing a comparator by a prescribed positive length and arbitrary signed momenta additionally uses the mass inversion in the sphere note. [Lean outer root, inverse and normalized physical data](../lean/VacuumBlackHoles/MyersPerryComparison.lean) · [Mass inversion](sphere-classification.md#uniqueness-corollary-and-its-hypotheses)

## Balanced four-interval family

Take $k>0$, $0\leq\nu<\mu<1$, and put $L=\mu+\nu$, $n=\mu\nu$, $D=1-L+n$, $A=1+L+n$, $B=1-n$. In the original Pomeransky–Sen'kov marking the first angle is $\phi$, the second is $\psi$. The mass is $3\pi k^2 L/D$. The horizon factor in (4) is $(1+\mu y)(1+\nu y)$. Its largest real zero is $-1/\mu$, also the unique zero when $\nu=0$. The Weyl coordinate (7) at $(-1,-1/\mu),(1,-1/\mu),(1,-1)$ gives $-k^2(\mu-\nu)/B$, $k^2(\mu-\nu)/B$, $k^2$. Successive differences give the physical horizon and finite-axis lengths. Formula (12) gives the original signed charges in this marking. The parameter identification and the exchange of the angular names in Chen–Hong–Teo appear in (B.4). [PS (4)–(7), (11)–(12)](https://arxiv.org/pdf/hep-th/0612005#page=2) · [CHT (B.4)](https://arxiv.org/pdf/1108.1849v2#page=20)

Set $U=2L/A$, $t=2(1+\mu^2)(1-\nu)/[(1-\mu^2)(1+\nu)]$. In the original marking $\omega_1=\sqrt U$ and
\[
 \omega_2=\frac{2(1+\mu^2)\sqrt n}{\mu A\sqrt U}.
\]
On the two-spin interior the lower and upper gaps in (270) are $2(\mu-\nu)/[(1-\mu)(1+\nu)]$ and $4\nu(1+\mu)/[(1-\mu)(1-\nu^2)]$. The upper gap vanishes exactly at $\nu=0$, where the single-spin parameter uses $0<U<1$. The factorizations
\[
 \sqrt U\,j_1=F/(2B^2),\quad \sqrt U\,j_2=\sqrt n\,D/B^2,\qquad
 F=1+L-6n+Ln+n^2=B^2+\mu(1-\nu)^2+\nu(1-\mu)^2
\]
fix both signs when comparing squared charge formulas. The first charge is positive. The second is positive for $\nu>0$ and is zero at $\nu=0$. Independent reversals multiply each velocity and momentum by its corresponding sign. [LT (256)–(259), (266)–(276)](https://arxiv.org/pdf/2008.12761v2#page=47)

The inverse on the open chart is $c=1-U$, $x=\sqrt{c(t-1+U)}$, $\mu=(x-c)/(x+c)$, $\nu=(1-x)/(1+x)$. The chart inequalities give $0<c<x<1$ and $x^2>c$ (equivalently $\nu<\mu$). At the single-spin boundary $x=1$, $\mu=U/(2-U)$, $\nu=0$. The scale is determined by $k^2=2Mc/(3\pi U)$. [LT (274)–(276)](https://arxiv.org/pdf/2008.12761v2#page=48)

Harmark and PS identify the charges from the asymptotic coefficients of their explicit metrics. The geometric interpretation as Komar integrals in the common oriented basis is a published input. The scalar comparison starts with the displayed source formulas and computes their values in the existing mass and momentum units. A spacetime, its integral at infinity, a proof of regularity, and the construction of an isometry are separate geometric obligations. [Harmark (4.15), (5.17)–(5.18)](https://arxiv.org/pdf/hep-th/0408141v2#page=24) · [PS (11)–(12)](https://arxiv.org/pdf/hep-th/0612005#page=2) · [LT (12)–(13)](https://arxiv.org/pdf/2008.12761v2#page=9)

## Checked records and controls

Under `VacuumBlackHoles.PublishedGeometry.ComparisonMetrics`, `MyersPerry.outer_horizon` identifies the greatest root of the normalized radial polynomial, proves it strictly positive, and verifies both angular velocities. `MyersPerry.metric_parameters` covers the subextremal region in the independent metric rotations. `MyersPerry.physical_data` gives the repository's `NormalizedMomenta` and three-interval equality. Its mixed-sign control recovers the existing `GeneralTransfer.RotatingWitness.point`, where $(j_1,j_2)=(9/35,-16/35)$ and the normalized horizon length is $24/35$. [Myers–Perry module](../lean/VacuumBlackHoles/MyersPerryComparison.lean) · [Existing two-spin datum](../lean/VacuumBlackHoles/GeneralTransferRotatingWitness.lean)

In the `PomeranskySenkov` namespace, `Metric.nodes`, `Metric.intervals`, `Metric.charges`, and `Metric.charge_signs` read PS (7) and (12). `Metric.physical_data` equates the full physical record for either value of each angular sign, either finite-generator representative, and both rod orders. `every_parameter` starts at any existing single- or double-spin record at any specified positive mass and constructs metric parameters yielding that exact record. Its proof covers the open interior and the edge separately. `memberData_of_metric_readout` recovers the family's existing `memberData` equality if the exterior measurements have the PS Weyl intervals and signed charges in these metric parameters. That last antecedent includes the physical interpretation of the asymptotic charges. [Pomeransky–Sen'kov module](../lean/VacuumBlackHoles/PomeranskySenkovComparison.lean)

| CHT metric parameters $(μ,ν)$ | Normalized horizon | Normalized finite axis | Original normalized signed momenta |
| --- | ---: | ---: | --- |
| $(1/7,0)$ | $3/7$ | $9/7$ | $(8/7,0)$ |
| $(7/32,1/14)$ | $55/294$ | $625/1176$ | $(34441/37044,1300/9261)$ |

The two table rows are `single_control` and `double_control`. The symbolic metric comparison also evaluates the distinct native two-spin witness at $μ=(17-4\sqrt{15})/7$, $ν=(47-12\sqrt{15})/7$, obtaining $(5/28,15/28,13/14,1/7)$ in the same order as the table. [Independent symbolic comparison](../scripts/check_known_exterior_families.py) · [Native two-spin witness](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)

## Independent adversarial review

**Verdict (hand check and exact control).** The easiest way to exchange the spins inadvertently is to infer the axial marking from the asymptotic Cartesian radii alone. The original metric on \(y=-1\) collapses \(\partial_\phi\), and PS (7) places its interior at \(z>k^2\). We fix the orientation with this rod and the metric. The sign of \(z\) inferred from the assignment of radii immediately before PS (10) is opposite to (7) in this marking. CHT (B.4) exchanges the angle names and the signature. Restoring the standard outer generators under a Weyl reflection exchanges the two measured spin components. [PS (1)–(3), (7), (10)–(12)](https://arxiv.org/pdf/hep-th/0612005#page=2) · [CHT §3 and (B.4)](https://arxiv.org/pdf/1108.1849v2#page=20)

For an independent unequal-spin example take \(k=1,\mu=2/3,\nu=1/6\). The three nodes are \((-9/16,9/16,1)\), so \((\ell_H,\ell_D)=(9/8,7/16)\). Here \(M=9\pi, U=6/7\) and \(\sqrt U(j_1,j_2)=(103,15)/128\). The two charges remain distinguishable after reversing the diagram. The independent inverse check puts \(h=1-U\) and \(x=\sqrt{h(t-h)}\). LT (270) gives \(\sqrt h<x<1\), hence \(0<\nu<\mu<1\) since \(\mu>\nu\) is equivalent to \(x^2>h\). At \(x=1\), \(\mu=U/(2-U)\), \(\nu=0\) and the single-spin chart applies directly. The positive square roots in the original metric fix the reference signs before independent angular reflections. [LT (256)–(259), (266)–(276)](https://arxiv.org/pdf/2008.12761v2#page=47)
