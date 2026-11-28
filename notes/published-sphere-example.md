# A Tangherlini example of the published boundary inputs

Use the static three-rod diagram, with horizon between the nodes \(y=0,1\), no finite axis and both angular momenta zero. In the mass units of the geometric corollary, write \(R=r^2/\alpha\), where \(\alpha=8M/(3\pi)\) is the squared horizon radius. The Tangherlini metric has stationary entry \(R^{-1}-1\) and normalized angular entries \(R\sin^2\theta,R\cos^2\theta\), in the primitive basis \(m_1,m_2\). All mixed entries vanish. Orient its doubled Weyl coordinates by
\[
 \sigma=2\rho/\alpha=\sqrt{R(R-1)}\sin(2\theta),\qquad
 y=\tfrac12+(R-\tfrac12)\cos(2\theta).
\]
Here \(R\ge1\) and \(0\le\theta\le\pi/2\). The physical value of \(\rho\) follows from the determinant of the stationary and angular Gram matrix. The orbit metric divided by \(\alpha\) is \(dR^2/[4(R-1)] + R\,d\theta^2\). For its orientation \(dR\wedge d\theta\) we have \(\star dR=2\sqrt{R(R-1)}\,d\theta\), so direct differentiation gives \(dy=-\star d\sigma\) in the open exterior. The additive constant sets the lower horizon endpoint to zero. On the horizon, \(y=\cos^2\theta\). In complex unit-sphere coordinates \(z_1=\sin\theta\,e^{i\phi_1}, z_2=\cos\theta\,e^{i\phi_2}\) the section projects by \((z_1,z_2)\mapsto(0,|z_2|^2)\). Its image is the full closed interval, as witnessed at \(y\in[0,1]\) by \((\sqrt{1-y},\sqrt y)\).

In the half-plane put \(s_0=\sqrt{\sigma^2+y^2}\), \(s_1=\sqrt{\sigma^2+(y-1)^2}\). Substitution into their squares gives \(s_0=R-\tfrac12+\tfrac12\cos(2\theta)\) and \(s_1=R-\tfrac12-\tfrac12\cos(2\theta)\). Both right sides are nonnegative. Thus the same fixed-frame Gram matrix across the half-plane is
\[
 X=(s_1+1-y)/2,\qquad Y=(s_0+y)/2,\qquad
 \Gamma=\operatorname{diag}((X+Y)^{-1}-1,X,Y).
\]
Lean checks this coordinate substitution for every \(R\ge1\) and \(c=\cos(2\theta)\in[-1,1]\), including the axis and horizon limits. [Coordinate identity and Gram matrix](../lean/VacuumBlackHoles/PublishedSphereExample.lean)

On the boundary its restrictions in increasing order are
\[
 \operatorname{diag}(y/(1-y),1-y,0),\quad
 \operatorname{diag}(0,1-y,y),\quad
 \operatorname{diag}((1-y)/y,0,y).
\]
The entries from incident rods agree at each common endpoint. The angular kernels on \(y<0\) and \(y>1\) are exactly the real spans of \(m_2\) and \(m_1\), respectively. These are the two prescribed primitive exterior generators.

To verify the spectral field, take the zero-spin datum `Witness.spherical`. The ordered transition matrices at \(0,1\), after division by the respective pole factors, are
\[
 P_0=\operatorname{diag}(-y,1,-1/y),\qquad
 P_1=\operatorname{diag}(-1/(y-1),1-y,1).
\]
They follow by inserting the zero upper and lower potentials and the three permutation frames into Lucietti–Tomlinson (2008.12761), (106), (119). With the stated adapted order on each rod, the native matrices have the following diagonal entries. Off-diagonal entries vanish.

| Rod | Native diagonal (in adapted order) | Adapted Gram determinant |
| --- | --- | --- |
| Left axis | \(y/(y-1),\ y-1,\ -1/y\) | \(y\) |
| Horizon | \(y-1,\ -y,\ 1/[y(y-1)]\) | \(y(1-y)\) |
| Right axis | \((y-1)/y,\ -y,\ 1/(y-1)\) | \(1-y\) |

The first two Gram entries on each rod are the negatives of the corresponding native entries by (124), (128). Each determinant is minus the reciprocal of the final native entry, has the required strict sign on the whole open rod, and tends to zero at every incident finite node by its polynomial expression. This checks every field of the open-rod interface against one common Gram matrix. Spectral symmetry follows either from the diagonal transitions or from the existing original-data witness. Smoothness of ordinary corners is vacuous since the only nodes meet the horizon. The lattice index is one. The separate covering argument lifts any homeomorphism from the sphere to a coprime lens quotient along its connected \(p\)-sheeted cover. The lift gives a global section, forcing \(p=1\). Combining this with the three boundary fields gives the four geometric inputs. At index zero the balanced ring has a finite axis and section \(S^1\times S^2\). [Horizon section projections and topology](published-example-sections.md)

The Lean witness checks the normalized Killing-field Gram and its rod restrictions. The premise that the Tangherlini spacetime solves the vacuum Einstein equations with its stated causal and asymptotic properties remains a physical identification outside this example.

[Physical Gram and matrix fields](../lean/VacuumBlackHoles/PublishedSphereExample.lean) · [Section maps and topology argument](published-example-sections.md) · [Full Tangherlini instance](../lean/VacuumBlackHoles/PublishedExampleWitnesses.lean)
