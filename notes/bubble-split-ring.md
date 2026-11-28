# Necessary lengths for full balance of a split five-rod ring

Take \(L,D,H,E,R\) with \(v_D=(1,a)\), \(v_E=(b,1)\), exterior vectors \((0,1),(1,0)\), positive mass-normalized lengths \(d,h,e\), both spins allowed and signed symmetric original data. A ring has \(ab=1\), hence \(a=b=1\) or \(a=b=-1\). At simultaneous balance put \(P=-2r_L^+=2r_D^-\), \(Q=-2r_E^+=2r_R^-\), \(Y=h+d,\ W=h+e,\ Z=h+d+e\). Write \(\beta=f_0^L,\alpha=-f_0^R,\ A=P\beta^2,\ B=Q\alpha^2\). With these definitions, necessary length conditions are
\[
 h<9-4\sqrt5,\qquad
 2(h+d)(h+e)<(1-h)(h+d+e)\sqrt{de}.
\]
In particular equal positive finite lengths exclude joint balance at every positive horizon length. These estimates apply also with arbitrary nonzero integer slopes, since only their lower bounds in absolute value are needed.

**Derivation.** The existing two-spin energy identity gives \(1-h\ge YA+WB\). The terminal determinant on each side and strict corner pressures give \(P,Q>1\) and
\[
 A\ge (P-1)+a^2+\frac{a^2}{P-1}>P,\qquad
 B\ge (Q-1)+b^2+\frac{b^2}{Q-1}>Q.
\]
The exact pressure identities in the same normalization imply
\[
 dP^2\ \ge\ d+1+WB/Z,\qquad eQ^2\ \ge\ e+1+YA/Z.
\]
The omitted terms are squares divided by strictly positive horizon and residue factors. All three inputs follow from the native transfer matrices and their time and spatial residues. [Derivation and original matrix checks](five-rod-split-energy.md)

In particular \(P>1/\sqrt d,\ Q>1/\sqrt e\). Thus \(YA>(h+d)/\sqrt d\ge 2\sqrt h\) and \(WB>2\sqrt h\). The energy identity requires \(1-h>4\sqrt h\), which has the positive root bound \(\sqrt h<\sqrt5-2\).

For the second condition let \(l=YA,\ r=WB\). The same pressure inequalities yield \(d l^2>Y^2 r/Z\) and \(e r^2>W^2 l/Z\). Multiplication and cancellation of \(lr>0\) give \(\sqrt{lr}>YW/(Z\sqrt{de})\), whereas \(2\sqrt{lr}\le l+r\le1-h\). When \(d=e\), \(2(h+d)^2-d(h+2d)=h(2h+3d)>0\), already contradicting the necessary inequality. This excludes arbitrary spins and jumps at these lengths. A symmetric pair of axis lengths suffices; no symmetry of the fields is assumed.

The hypotheses require a finite rod of positive length on *both* sides and nonzero slopes. The balanced four-rod ring at \(h=3/7\) has a single finite axis on one side. The bounds leave unequal-length, small-positive-\(h\) split-ring diagrams to investigate, for example \(h=1/100,\ d=1/100,\ e=1/5\) satisfies both displayed necessary length inequalities. This is a length triple and supplies no spectral solution. [Exact scalar checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/bubble_split_ring.py)
