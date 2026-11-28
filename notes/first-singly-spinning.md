# Positive balance when \(j_2=0\)

Let \(n\) be a nonzero integer and let an admissible point of (26)–(28)
have \(j_2=0\). Write \(d=\lambda_D\), \(h=\lambda_H=1-\omega_1j_1\),
\(f_\mu=f_\mu^D\), and \(N=n^2\). In particular \(N\ge1\).

## A polynomial proof of \(C>0\)

Put \(a=-nf_1\) and \(b=d+nf_1=d-a\). The residue \(r_D^->0\)
gives \(D=2hd\,r_D^->0\). At \(j_2=0\) the right axis numerator is
\(b(1+d)\), so \(r_R^->0\) gives \(b>0\). The second equation of
(27) gives
\[
 aD=Nd^2,\qquad bD=d(D-Nd).
\]
Thus \(a>0\) and \(D>Nd\ge d\). Direct expansion of (28) and (37)
now gives
\[
 dC=b(D-d)+2d^2 h+N d^2 b+2a d^2.
\]
Indeed, before using (27) the difference between the left and right
sides is \(aD-Nd^2\). All four terms on the right are positive,
so \(C>0\). This proof includes \(\omega_1=j_1=0\), either sign of
the spin, and either orientation of \(n\). Its only endpoint signs
are those of \(r_D^-\) and \(r_R^-\).

At the balanced \(n=0\) ring with \(d=9/7,\ h=3/7,\ j_1=8/7\)
and \(\omega_1=1/2\), one has \(a=0,\ b=d,\ D=9/49\).
The first term is negative and cancels the second exactly,
giving \(C=0\) with all six admissible signs. [Ring check](../lean/VacuumBlackHoles/Statement.lean)

## Relation to the branches of §3.2

The same endpoint data also recover the branch used in (64).
Define the parameters of (52) and (57) by
\[
 u=-[j_1-(\omega_1-nf_0)]/d,\quad
 t=D/d-N,\quad v=-u\sqrt{1+d},\quad q=1-v^2,\quad T=t+N.
\]
Here \(d>0\). The exceptional factor \(b=0\) in footnote 9 would
give \(r_R^-=0\). To derive the remaining branches, keep \(b\ne0\),
\(D\ne0\) and \(h,d>0\), postponing the finite rod signs (62).
Both components of (27) give \(D(f_0-f_1u)=0\), hence \(f_0=f_1u\).
The definition of \(u\) then gives \(j_1=\omega_1-bu\).
The first equation of (26) gives \(b(\omega_1-nf_0+u)=0\), hence
\(\omega_1=(nf_1-1)u,\ j_1=-(1+d)u\). The second now reduces to
\(h(\omega_2-f_0)=0\), so \(\omega_2=f_0\).

In these variables \(T=D/d\ne0,\ a=Nd/T\) and
\(h=(1+a)q-a\). Substitution into (28) yields
\[
 D=(q^2-N)(1+a)+N(1+2d).
\]
Equation (56) in print omits \(Nd\) from this value. Multiplying
by \(T\) and collecting terms yields
\[
 E=t^2-Nq^2,\qquad dE=Tq^2 .
\]
If \(q=0\), then \(t=0,\ T=N,\ a=d\), and \(h=-d<0\). Thus
\(q\ne0\) and \(E\ne0\), and the horizon formula becomes
\(hE=q(t^2-Nq)\).

When \(q>0\), one has \(q\le1\). A negative \(T\) would give
\(t<-N\), hence \(t^2>N^2\ge Nq^2\), contrary to \(dE=Tq^2\).
Therefore \(T,E>0\), and \(h>0\) gives \(t^2>Nq\). These are
Branches 1 and 2 of (61), with \(t>\sqrt{Nq}\) or
\(-N<t<-\sqrt{Nq}\), respectively. When \(q<0\), the horizon
formula requires \(E<0\), hence \(T<0\). This gives Branch 3,
\(-|n|(-q)<t<-N\), with \(-q>|n|\).

Equation (62) follows by inserting these substitutions into the finite
axis residues. It gives \(2h\,r_D^-=T\) and
\(-2r_D^+=1+t/q\). The first sign excludes Branch 3. On Branch 2
one has \(t<-\sqrt{Nq}\le -q\), contradicting the second sign.
This selects Branch 1. The right axis sign gives the same selection
through \(b=dt/T>0\) once \(T>0\).
[Exact residue substitutions](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/residues.py)

Finally insert \(d=Tq^2/E,\ a=Nq^2/E,\ h=q(t^2-Nq)/E\) into the
polynomial balance identity. This gives (64),
\[
 C=\frac{tq^2}{E^2}
 \left[(N-1)t^2+(t+q)(t^2+Nq)+tq(t+N)\right].
\]
On Branch 1, \(t,q>0\) and \(N\ge1\), so the second and third
terms in the brackets are strictly positive and the first is
nonnegative. At the balanced ring above \(t=1/7,\ q=3/7,\ N=0\),
and the bracket vanishes. [Lucietti and Tomlinson, §3.2](../references/lucietti-tomlinson-2021/paper.pdf)
