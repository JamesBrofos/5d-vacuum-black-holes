# The six finite-endpoint residues

Write \(h=\lambda_H=1-\omega_1j_1-\omega_2j_2\), \(d=\lambda_D\),
\(f_0=f^D_0\), and \(f_1=f^D_1\). Assume \(h,d>0\).
The following formulas use \(8M/(3\pi)=1\). For any other mass the axis
residues have the same values, and each horizon residue is multiplied by
\(3\pi/(8M)>0\).

Define
\[
\begin{aligned}
p&=j_2+nj_1,& \Delta&=\omega_1-n\omega_2,& W&=\omega_1-nf_0,\\
B&=f_0+f_1\Delta,& K&=\omega_2(1-\omega_1j_1)-f_0-\omega_1 f_1,\\
A&=(d+n f_1)(1-\omega_2j_2+d)+f_1\omega_1j_2 .
\end{aligned}
\]
For \(q=0,h\), put
\[
G(q)=(q+d)\{1-\omega_1[W+(q+d)\Delta]\}
 -(B+q\omega_2)
 \{K+h\omega_2+\omega_1(2nd+n^2 f_1-\omega_1j_2)+q(n\omega_1-\omega_2)\}.
\]
The residues, arranged in order along the \(z\)-axis, are
\[
\begin{aligned}
r_L^+&=-\frac{h(1-\omega_1j_1)+j_2f_0+f_1(\omega_1p-n)}
                 {2h(h+d)},&
r_H^-&=-\frac{G(h)}{2h(h+d)},\\
r_H^+&=\frac{G(0)}{2hd},&
r_D^-&=\frac{D}{2hd},\\
r_D^+&=-\frac{C+A}{2d(h+d)},&
r_R^-&=\frac{A}{2d(h+d)} .
\end{aligned}
\]
Here \(D\) and \(C\) are the explicit polynomials (28) and (37) of the
2021 paper. Equations (19) and (20) require the six respective signs
\((-, -, +, +, -, +)\).
[2021 paper, §2](../references/lucietti-tomlinson-2021/paper.pdf)

## Transfer across a rod endpoint

At the common endpoint of adjacent rods, continuity of
\(\mathring\Psi_a=X_a M_a\) gives \(M_a=P_a M_{a+1}\) with
\(P_a=X_a(z_a,k)^{-1}X_{a+1}(z_a,k)\). Both matrices are evaluated at
the **same** \(z_a\). These are (98), (100), (104)–(106) of the 2020
paper. Its (119) gives exactly the \(F_a\) products in (10) and (11) of
the 2021 paper. The latter prints the inverses in the opposite positions
in (12) and writes fixed endpoints for the \(z\) in the spectral blocks
of (7) and (8). There is a direct test of the order. If \(v_a\) is the
last row of \(L_a^{-1}\), then \(v_aX_a(z,k)=2(k-z)v_a\).
With the order printed in (12) this factor cancels the adjacent pole in
each endpoint contraction. For instance, at the static solution
\(n=1,t=2\), one gets \(r_D^-=0\), although \(h=d=1\) and (28) gives
\(D=3\). In what follows the transition is the one derived from continuity.
[2020 paper, §3.3](../references/lucietti-tomlinson-2020/paper.pdf)

Translate \(z_1\) to zero and put \(x=2k\). In mass units
\(8M/(3\pi)=1\), the three endpoints in this coordinate are
\(x_1=0,\ x_2=h,\ x_3=h+d\). Equations (23)–(25) give
\(\Omega_i=\omega_i,\ \chi_i(z_2)=j_i,\ b_\mu^a=f_\mu^a\) at the
specified upper endpoints or on the right rod at \(z_3\).
At a common endpoint write \(b_a=(b_{a,0},b_{a,1})\) for the two values
used in its \(X_a\) block, including the twist values on \(I_H\). The
ordered pairs on either side are

| Junction | Left block | Right block |
| --- | --- | --- |
| \(x_1\) | \((\omega_2-f_0,-\omega_2j_1-f_1)\) | \((0,0)\) |
| \(x_2\) | \((j_1,j_2)\) | \((0,0)\) |
| \(x_3\) | \((f_0,f_1)\) | \((nf_0-\omega_1,\omega_1j_2-n(d+nf_1))\) |

Use the basis matrices \(L_a\) in (4). Set \(y=x-x_i\) at junction \(i\),
\(u_a=L_a(b_{a,0},b_{a,1},1+y)^T\), and \(v_a=(0,0,1)L_a^{-1}\).
The diagonal component at issue is \(v_a F_a v_a^T\). On the horizon the
last position is the generator \(\xi\) in the ordering \((m_1,m_2,\xi)\),
which carries the index \(0\) in (14). The two spectral blocks are
\[
X_a=-I+u_a v_a,\qquad yX_a^{-1}=-yI+u_a v_a .
\]
Write \(T_i=y P_i=(-yI+u_a v_a)(-I+u_{a+1}v_{a+1})\) and
\(U_i=y P_i^{-1}=(-yI+u_{a+1}v_{a+1})(-I+u_a v_a)\).
Let \(m=0,1,2,3\) on \(L,H,D,R\) respectively and set
\[
l_a=v_a U_m\cdots U_1,\qquad s_a=v_a T_{m+1}\cdots T_3,\qquad
J=\operatorname{diag}(-1,1,-1).
\]
An empty product is the identity. Equations (10) and (11) give the single
formula, evaluated with polynomial matrices at each finite endpoint,
\[
r_a(x_i)=-\frac{l_a(x_i)\,J\,s_a(x_i)^T}
                  {2\prod_{j\ne i}(x_i-x_j)} .
\]
Indeed each transfer carries one factor \(1/(x-x_j)\). The \(1/2\)
converts the residue in \(x\) to the residue in \(k\).
Transposing \(F_a\) gives the same scalar \(v_aF_a v_a^T\), even before
imposing (16).

For the finite axis rod the multiplication yields the polynomial
\[
V(x)=x(x+\omega_2 p)+(\omega_2-f_0)p+
\{(n^2-1)f_1-j_1\omega_2-j_2\omega_1+n(h+2d-x)\}(\omega_1 p+nx).
\]
It gives \(2hd\,r_D^-=V(h)\) and \(-2d(h+d)r_D^+=V(h+d)\).
The right rod gives \(2d(h+d)r_R^-=A\). Inserting (25) gives
\(\omega_1p+nh=n+j_2\Delta\), \(V(h)=D\), and \(V(h+d)-A=C\).
This proves the identity stated just after (28) and the definition of
\(C\) immediately before (37) throughout \(h,d>0\) using (25) alone.

On the horizon put \(q=h-x\). Direct multiplication gives
\[
\begin{split}
l_H &=(-1,-\omega_1,K+\omega_2 x),\\
s_H &=(q+d,\,
(q+d)[W+(q+d)\Delta]+(B+q\omega_2)[n(q+2d+n f_1)-\omega_1j_2],\,
B+q\omega_2).
\end{split}
\]
Then \(l_H J s_H^T=G(q)\). Evaluating at \(x=0,h\) gives the two
horizon signs and factors above. The left rod follows by the same
contraction with \(v_L=(0,0,1)\).

To restore the mass, let \(\sigma=8M/(3\pi)\). Physical \(k,z\) are
\(\sigma\) times their values in the normalized convention above.
The spacetime metric scales by \(\sigma\) and the stationary field
normalized at infinity scales by \(1/\sqrt{\sigma}\); the axial fields
keep their \(2\pi\)-periods. The two-dimensional axis determinant
\(\det h^a_{\mu\nu}\) therefore scales by \(\sigma\) and
\(\det\gamma_{ij}\) by \(\sigma^2\). Taking the residues of their
negative reciprocals by (13)–(14) multiplies by one further factor
\(\sigma\) from \(k\). This gives the stated mass dependence.

## Necessity

A regular vacuum black lens in the paper's class satisfies (16).
On its data all the \(F_a\) are symmetric, so the alternate solution
before (24) gives the same asymptotic and endpoint equations. Positive
rod lengths and (17)–(18) imply the necessary endpoint signs
(19)–(20). In particular \(D=2hd\,r_D^->0\), so clearing the denominator
in (27) preserves that equation. Equations (31)–(36) give \(C=0\) as a
necessary consequence of smoothness on the axis and at its corner.
These implications suffice to use the algebraic system as an obstruction.
Equivalence of (26)–(27) to full symmetry, and sufficiency of the sign
conditions for the interior signature, remain the conjectures following
(30).

## Exact checks against §3

The script first constructs both transfer products at each endpoint,
independently of \(D,C,G,V,A\), and compares their contractions with the
six formulas. All comparisons below are identities of rational functions
on the domains where the displayed denominators are nonzero.
[Exact residue checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/residues.py)

* In the static solution, \(t=D/d-n^2\) from (40). Equations (42)–(44)
  give \(r_D^+=-(t+1)/2\) as in (46), \(r_D^-=(t+n^2)/2\), and
  \(r_R^-=t/[2(t+n^2)]\). Thus on the discarded branch
  \(-n^2<t<-|n|\) with \(|n|>1\), both \(r_D^\pm\) are positive and
  \(r_R^-<0\), as in the footnote to (47).
* For \(j_2=0\), use \(u=-[j_1-(\omega_1-nf_0)]/d\),
  \(t=D/d-n^2,\ v=-u\sqrt{1+d}\). Substituting (53)–(60) gives
  \(r_D^-=(t+n^2)/(2h)\) and \(r_D^+=-[1+t/(1-v^2)]/2\), both as
  in (62). On this family \(r_R^-=t(1+d)/[2(t+n^2)(h+d)]\), so its
  sign is negative on Branch 2. The discarded possibility \(f_1=-d/n\)
  from footnote 9 makes \(A=0\). After (53)–(55), \(D\) from (28)
  exceeds the expression printed in (56) by exactly \(n^2d\);
  (28) reproduces the parameterization and both printed residues.
* For \(j_2=-nj_1\), put
  \(P=1+2n^2d+(n^2-1)(nf_1+\omega_1j_1)\) as in (68).
  The general formula gives \(-2d\,r_D^+=P-(n^2-1)d\). Inserting
  \(t=nd/(P-n^2d)\) from (74) gives \(r_D^+=-(n+t)/(2t)\) as in (81).
* For the two Myers–Perry limits, use the leading values
  \(j_1=\omega_1(1-\omega_2^2)/(1-\omega_1^2\omega_2^2)\),
  \(j_2=\omega_2(1-\omega_1^2)/(1-\omega_1^2\omega_2^2)\),
  and \(h_*=1-\omega_1j_1-\omega_2j_2\) from (85), with \(h_*>0\).
  At large \(n\), write \(\epsilon=1/n\) and substitute
  \(f_0=a\epsilon,\ f_1=-d\epsilon+b\epsilon^2\), where \(a=f_0/\epsilon\)
  and \(b=(f_1+d\epsilon)/\epsilon^2\) are bounded by the assumed
  expansions. The polynomial \(G(q)\) has no negative powers of
  \(\epsilon\) and its constant term is independent of \(a,b\).
  At \(d\to0\) use (89) with bounded \(a=(f_0-\omega_2d)/d^2\),
  \(b=f_1/d^2\). The leading coefficient of \(G(0)/d\) gives the upper
  horizon residue and the constant term of \(G(h)\) gives the lower one.
  Conditional on the paper's expansions, both calculations yield the
  leading physical residues \(-3\pi(1-\omega_1^2)/(16M)\) and
  \(3\pi(1-\omega_2^2)/(16M)\) in (86).

For the balanced black ring, take \(n=0\), \(t=2v^2-1\) and
\(h=1-v^2\in(0,1/2)\) as after (64). Then \(d=h^2/(1-2h)\) and the
six residues, in the order of the display above, reduce to
\[
\left(-\frac{1-2h}{2(1-h)},\ -\frac{h}{2(1-h)},\ \frac12,\
       \frac{1-2h}{2h},\ -\frac{1-h}{2h},\ \frac{1-h}{2h}\right).
\]
Every required sign holds and the two corner residues sum to zero.
Writing \(w=\omega_1\), the check of (26), (27) and \(C=0\) uses the
rational parameterization \(0<|w|<1\),
\(h=(1-w^2)/(2-w^2)\), \(j_1=1/[w(2-w^2)]\) and
\(f_0=f_1=j_2=\omega_2=0\). For example \(w=1/2\) gives
\(h=3/7,d=9/7,j_1=8/7\) and residues
\((-1/8,-3/8,1/2,1/6,-2/3,2/3)\).
