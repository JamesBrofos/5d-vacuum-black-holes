# Citation audit for the single-horizon manuscript

The locators below refer to the earlier horizon-index manuscript (available with `git show 5743ee9:black-lens-summary.tex`) and the declaration comments in [PublishedGeometricInputs.lean](../lean/BlackLens/PublishedGeometricInputs.lean). Page numbers count PDF pages from one, including any cover and contents, except for the 1986 journal article, where 304 is the printed journal page. Each source heading pins a version. Quotation marks delimit short source phrases. Mathematical excerpts transcribe the displayed formulas, with indices and spacing typeset for readability. Repeated uses of the same result are grouped by the claim they support.

## Hollands and Yazadjiev on the orbit space

S. Hollands and S. Yazadjiev, *A uniqueness theorem for stationary Kaluza-Klein black holes*, arXiv:0812.3036v2, 5 May 2009. The manuscript takes the ordinary five-dimensional flat end, their case \(D=5,s=4\). [Versioned PDF](https://arxiv.org/pdf/0812.3036v2)

| Use in the manuscript or Lean | Source page and statement | What is carried over |
| --- | --- | --- |
| §2 opening, module header, `orbitRods` hypotheses | §2 pp. 4–5, (1), (2), conditions (a)–(d). The DOC is \(I^+(M_\infty)\cap I^-(M_\infty)\). Condition (c) is “the horizon is non-degenerate.” | Asymptotic falloff with derivatives, standard rotational action, stationary normalization, the acausal spacelike slice with compact connected horizon section, complete stationary flow and global hyperbolicity. Positive ADM mass is the manuscript's explicit choice of normalization domain. |
| §1 horizon list, §2 half-plane and axial kernels, Appendix B, `OrbitRods`, `orbitRods`, `horizonTopology` | Theorem 4 p. 18, proof pp. 19–20. The orbit space is “homeomorphic to a half-plane”; one boundary segment is the quotient of the horizon, and \(\sum_i a_i(I_j)\psi_i=0\) on each remaining segment. | The proof excludes exceptional orbits in this class. Its absence of conical singularities refers here to the **orbit space**. The regularity of the spacetime axes used for the slope law has its own source below. |
| §2 unimodularity, Appendix B and `orbitRods` | Proposition 1 p. 14, (32), \(\gcd\{Q_{kl}\}=1\); invoked explicitly in Theorem 4, p. 18. | The minors concern two adjoining axis segments. There is just one two-by-two minor in five dimensions, hence its absolute value is one. |
| §2 section used for the horizon/topology dictionary | Proof of Theorem 4, p. 19, constructs a slice “invariant under the action of” the axial torus. | Its boundary gives the invariant section. Following generators to a second transverse section that meets each generator once is the manuscript's transport argument. |
| §2 Weyl chart, Appendix B, `OrbitRods` and `orbitRods` | §4 pp. 24–25, (56)–(58), \(\widehat D^\alpha\widehat D_\alpha r=0\), with \(z\) a harmonic conjugate. Lemma 7 p. 25, (59), \((2\pi)^{D-3}l_H=\kappa A_H\). | Global Weyl coordinates on the orbit interior, ordered boundary intervals in their completion and positive horizon length for a nondegenerate horizon. |

## Hollands and Yazadjiev on the horizon section

S. Hollands and S. Yazadjiev, *Uniqueness theorem for 5-dimensional black holes with two axial Killing fields*, arXiv:0707.2775v2, 19 September 2007. [Versioned PDF](https://arxiv.org/pdf/0707.2775v2)

| Use in the manuscript or Lean | Source page and statement | What is carried over |
| --- | --- | --- |
| §§1–2 horizon alternatives, §5 application, Appendix B, `LensIndexIdentification` and `horizonTopology` | Proposition 2 and Remark 1 p. 9, solid-torus gluing and (35) p. 10, Remark 2 p. 10. Excerpts: \(p=\det(v_1,v_2)\); \(\pi_1(L(p,q))=\mathbb Z_p\). | The two primitive meridians give a ring at determinant zero, a sphere at determinant of absolute value one, and a lens otherwise. A change of basis or rod sign can reverse the signed determinant. The order of the fundamental group gives the same positive \(p\) for every coprime lens presentation of the section. The proposition assumes absence of exceptional discrete isotropy, supplied above by the later orbit theorem. |
| §2 and Appendix B use of the neighboring *axis* labels | §4 p. 14 writes \(\det(v_{h-1},v_{h+1})=p\) across a horizon and \(\det(v_j,v_{j+1})=\pm1\) at an ordinary junction. | The two determinants refer to different pairs, which is crucial for a lens candidate. |

## Lucietti and Tomlinson on the general boundary system

J. Lucietti and F. Tomlinson, *Moduli space of stationary vacuum black holes from integrability*, arXiv:2008.12761v2, 8 June 2021. Theorem 4 is the numbered theorem of this preprint. The manuscript takes its necessary direction, from a regular solution to boundary values. [Versioned PDF](https://arxiv.org/pdf/2008.12761v2)

| Use in the manuscript or Lean | Source page and short excerpt | What is carried over |
| --- | --- | --- |
| §§1–2 general construction and global hypotheses, module header, `OrbitRods` and `matrixForm` | §2.1 p. 7, (2)–(3), \(\det g_{AB}=-\rho^2\); (7) and following paragraph pp. 7–8, \(\rho>0\) with the rods on \(\rho=0\). Theorem 4 begins on p. 24. | The stationary and commuting periodic axial fields, vacuum equations, complete stationary flow, regular axes, asymptotically flat end, globally hyperbolic DOC, horizon cross-section and nondegeneracy. §2.1 p. 7 also assumes a fixed point of the axial symmetry. In the lens application an ordinary corner supplies a torus fixed point; with only the two exterior axes the horizon already has index one. |
| §2 axial labels and admissibility, Appendix B, `OrbitRods` | §2.1 p. 8, (8)–(10), \(v_a=v_a^i m_i\), \(\det(v_a,v_{a+1})=\pm1\). | Primitive angular vectors, rod lengths and the ordinary-corner lattice condition. |
| §2 frames and sign conventions | (14) p. 9, \(d\chi_i=\star(m_1\wedge\cdots\wedge m_{D-3}\wedge dm_i)\); (43)–(44) p. 14 and (45)–(46) p. 15, \(\widetilde\star=(\det L_a)\star\) in the text after (46). | The horizon and axis changes of basis, right exterior angular swap and its negative orientation factor in five dimensions. |
| §2 spectral parameter, gauges and node matrices, `NecessaryMatrixForm` | §3.1 p. 17, (60)–(61), spectral parameter \(k\); §3.3 p. 21, (93), (95)–(97), \(b^a_\mu(z_{a-1})=0\); p. 22, (98)–(100), last scalar entry \(2(k-z)\). | Independent lower-end gauges on finite rods, exterior gauges at the two infinities, horizon twist shift and adapted block. The manuscript translates the origin and doubles the spectral variable. The paper describes its smooth/meromorphic fundamental solution on p. 17 and the boundary smoothness used in §3.3 on p. 21. |
| §2 matching, `NecessaryMatrixForm` | (104)–(108) p. 22. In (106), \(P_a=X_a(z_a,k)^{-1}X_{a+1}(z_a,k)\); (108) orders the factors \(P_a\cdots P_n\). | This is the transfer convention in the manuscript and Lean. The different order printed in the four-rod paper is recorded below. |
| §2 exterior symmetry, Appendix B, `NecessaryMatrixForm`, `matrixForm` | Proposition 1 p. 23, “are symmetric”; (115)–(119) pp. 23–24, \(\widetilde Q_1=CQ_1\); (202) p. 36, \(C=\operatorname{diag}(-1,1,-1)\). | Common-basis symmetry off the poles and the prefix/suffix construction of each native matrix. |
| §2 collected finite rod and cleared symmetry, `NecessaryMatrixForm` | (143)–(148) p. 28. In (146), \(R_a(k)=I+S_a/(k-z_a)\); (147) gives its coefficient, and (148) gives \(q_p^T=q_p\). | The manuscript's finite-rod coefficient is \(2S_a\) in the doubled variable. Clearing the scalar denominator imposes coefficientwise symmetry. |
| §2 mass units and end potentials, Appendix B, `NecessaryMatrixForm` and `matrixForm` | (207)–(209) p. 37, \(M=3\pi S_0{}^0/4\); (210)–(214) p. 38, \(J_i^a=\pi\chi_i^a(z_a)/4\). | (207) fixes the right exterior endpoint and (213)–(214) the left. (208)–(209) separate the axis and horizon matrices. (210)–(211) give the horizon mass and angular momentum contributions. For one horizon the scaled mass identity reads \(\lambda_H=1-\omega_i j_i\). |
| §2 full open-rod law and endpoint vanishing, Appendix B, `RodEnd`, `NecessaryMatrixForm` and `matrixForm` | Theorem 4 pp. 24–25, (124)–(131), including \(\det h^a=-1/\widetilde F_{aNN}\) and \(\widetilde F_{a00}<0\) on the horizon. Remark 5 below the theorem, p. 26, states the determinants vanish at rod ends. | (124)–(127) give the axis Schur complement, reciprocal and sign. (128)–(131) give their horizon counterparts. Taking one-sided limits uses regularity of the metric at the endpoint. Factoring the simple poles, taking their oriented residues and applying the general index estimate are steps of this study. |
| §2 corner slopes, §5 conical defects, Appendix B, `smoothCorners` | §2.2.1 (21) p. 11, (27)–(30) p. 12, \(c_a=1\). Appendix B.1 p. 52, (286), \(h^a_{00}=g(k,k)\), and (287), \(c_a^{-1}(h^a)'=-c_{a+1}^{-1}(h^{a+1})'\) at the shared endpoint. | (27) supplies the induced axis metric including its conformal factor, (28) fixes its constant at a smooth primitive axis, and (29)–(30) give the two squared slopes. With the common time norm (286) and the one-sided signs, (287) gives the oriented slope balance. |
| §5 three-rod rotating control | §5.5 pp. 43–44, (243)–(247), in particular \(j_1=\omega_1(1-\omega_2^2)/(1-\omega_1^2\omega_2^2)\). | Substituting the manuscript's two velocities gives its particular rational Myers–Perry test. The Gram bounds and residues in the example table are evaluated in this study. |

## Lucietti and Tomlinson on the four-rod lens

J. Lucietti and F. Tomlinson, *On the nonexistence of a vacuum black lens*, arXiv:2012.00381v2, 28 January 2021. [Versioned PDF](https://arxiv.org/pdf/2012.00381v2)

| Use in manuscript | Source page and short excerpt | What is carried over |
| --- | --- | --- |
| §1 status and conjecture, §5 sharper four-rod sign | §3.2 pp. 10–12, §3.3 pp. 12–15, numerical §4 pp. 17–20, and §5 p. 20, “will give \(C>0\)”. | Their analytical branches have \(J_2=0\) and \(J_2+nJ_1=0\). Their numerical evidence for the two-spin sign concerns the diagram with one finite axis. |
| §2 transfer order and the native slot | (4), (12) p. 4 and (13)–(14) p. 5, including \(P_a=X_a(z_a,k)X_{a+1}(z_a,k)^{-1}\) as printed in (12). | The manuscript follows (106) of the general paper for the transfer order. The slots labeled 22 on axes and 00 on the horizon in the lens paper are the last adapted slots in the manuscript. |
| §2 open signatures and their residue consequences | (17)–(20) and footnote 3 p. 5. Excerpts: \(h^a(z)<0\), \(\gamma(z)>0\), \(r_H^-<0\), \(r_H^+>0\). | Necessary full-rod signs and consequent axis and horizon endpoint inequalities. |
| §2 ordinary balance, §1 reference to (37), §5 characterization of \(C\) | (26)–(28) p. 6, (31)–(33) p. 7, (34)–(37) p. 8. Equation (36) gives \(r_D^++r_R^-=0\); the text immediately below defines \(C=-2\lambda_D(\lambda_H+\lambda_D)(r_D^++r_R^-)\). | The four-rod equations, the sole ordinary corner and its signed polynomial. The proof using only three axis signs is in the manuscript. |
| §§3–4 static worked example | §3.1, (42)–(45) p. 9, (46) p. 10, with \(f_1^D=-n/(t^2-n^2)\) and \(r_D^+=-(t+1)/2\). | At \(n=2,t=3\) the physical branch \(t>\lvert n\rvert\) gives \(\lambda_D=7/5\), \(f_1^D=-2/5\), \(\lambda_H=1\). The exterior margins, other residues and angular comparison are the manuscript's evaluations. |
| §§4–5 and Appendix B balanced control at \(n=0\) | §3.2 p. 12, immediately after (64), \(t=2v^2-1\), \(1/2<v^2<1\). | This is the regular singly spinning ring branch, including the rational example used here. |

## Khuri, Weinstein and Yamada

M. Khuri, G. Weinstein and S. Yamada, *Stationary Vacuum Black Holes in 5 Dimensions*, arXiv:1711.05229v2, 22 September 2019. [Versioned PDF](https://arxiv.org/pdf/1711.05229v2)

| Use in manuscript | Source page and short excerpt | What is carried over |
| --- | --- | --- |
| §1 candidates and metric regularity | Theorem 1(ii)–(iii) p. 2, “unique harmonic map” and “sufficiently smooth across \(\Gamma\)”. | Admissible compatible data give the harmonic map with prescribed singularities. Metric smoothness across the singular set and \(b_l=0\) on every bounded axis enter the spacetime conclusion separately. |
| §2 ordinary junctions and §1 candidate diagrams | (1.1)–(1.2) p. 2, \(\det=\pm1\), \(m_{l-1}m_{l+1}\le0\) in the positively oriented convention. Proposition 3 p. 13, (4.19), \((1,0),(0,0),(q,p),\ldots\). | The proposition constructs single-horizon diagrams for all coprime \(p>q\ge1\), with positive ordinary determinants and the compatibility property. |

**Direct check of (4.20).** On p. 13, the authors' displayed sequence for their \(L(9,7)\) example, in their angular basis and list order, is
\[
  (1,0),\quad (0,0),\quad (7,9),\quad (-4,-5),\quad
  (-3,-4),\quad (1,1),\quad (0,1).
\]
The symbol \((0,0)\) labels the horizon. The two neighboring circles give \(1\cdot9-0\cdot7=9\), with \((q,p)=(7,9)\) as in (4.19). For the five axes after the horizon, the four successive determinants are \(-35+36=1\), \(16-15=1\), \(-3+4=1\) and \(1-0=1\). Their three compatibility products of alternating first components are \(-21,-4,0\). Thus there are four finite axes, all on the same side of the horizon. Swapping the two angular coordinates restores the manuscript's exterior basis while preserving the absolute horizon determinant. With the displayed rod order, the manuscript's inequality then gives \(\rho_R\ge81\) for signed data since \(\rho_L=1\). This last bound comes from the present theorem. [Proposition 3 and equation (4.20)](https://arxiv.org/pdf/1711.05229v2#page=13)

## Explicit solutions

| Paper and version | Page and short excerpt | Use |
| --- | --- | --- |
| R. C. Myers and M. J. Perry, *Black holes in higher dimensional space-times*, *Annals of Physics* **172** (1986) 304–347, journal version | Printed p. 304, abstract, “spinning black holes in higher dimensional space-times”. | §1 credits the rotating family to its original construction. The horizon topology and static metric are explicit in Myers's account below. [Journal article](https://doi.org/10.1016/0003-4916(86)90186-7) |
| R. C. Myers, *Myers-Perry black holes*, arXiv:1111.1903v1, 8 November 2011 | p. 1, “the topology of the horizon and of spatial infinity is an \(S^{d-2}\)”; §1.1, (1.1) p. 1, (1.2) p. 2, \(M=(d-2)\Omega_{d-2}\mu/(16\pi G)\). | §1 spherical example and the explicit Tangherlini control in Appendix B. With \(d=5,G=1\), the squared horizon radius is \(\mu=8M/(3\pi)\). [Versioned PDF](https://arxiv.org/pdf/1111.1903v1) |
| R. Emparan and H. S. Reall, *A rotating black ring in five dimensions*, arXiv:hep-th/0110260v2, 16 February 2002. Journal title *A Rotating Black Ring Solution in Five Dimensions* | p. 1, abstract, “regular on and outside an event horizon of topology \(S^1\times S^2\)”. | §1 credits a regular vacuum ring and identifies its topology. [Versioned PDF](https://arxiv.org/pdf/hep-th/0110260v2) |
| T. Harmark, *Stationary and Axisymmetric Solutions of Higher-Dimensional General Relativity*, arXiv:hep-th/0408141v2, 12 October 2004 | §6.1 (6.1)–(6.2) PDF p. 27 (printed 25), \(F(\xi)=1+b\xi\); (6.3)–(6.6) PDF p. 28 (printed 26), \(z=\kappa^2(1-uv)(2+cu+cv)/(u-v)^2\). §6.2 (6.20)–(6.23) PDF p. 32 (printed 30), \(b=2c/(1+c^2)\); (6.24)–(6.26) PDF p. 33 (printed 31), \(M=3\pi c\kappa^2/[(1-c)(1+c^2)]\). | Appendix B direct check of the balanced ring Gram matrix. (6.1) gives the Killing components, (6.6) the Weyl coordinates, and (6.20)–(6.26) the balance, periods, rod endpoints, horizon generator and charges. Substitution of \(c=1/7\) and conversion to primitive periods are given in the [ring note](published-ring-example.md). [Versioned PDF](https://arxiv.org/pdf/hep-th/0408141v2) |
