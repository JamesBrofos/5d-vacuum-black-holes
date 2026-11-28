# Positive balance when \(j_2=-n j_1\)

For every nonzero integer \(n\), equations (26)–(28), positive rod lengths and the finite axis rod signs \(r_D^->0>r_D^+\) imply \(C>0\) in this sector. This gives the obstruction of §3.3 of Lucietti and Tomlinson. The proof works directly with (37) and includes the static overlap.

Write \(h=\lambda_H\), \(d=\lambda_D\), \(f_0=f_0^D\), \(f_1=f_1^D\), and define
\[
 N=n^2,\quad x=\omega_1j_1,\quad s=n f_1,\quad W=\omega_1-n f_0,\qquad
 P=1+2Nd+(N-1)(s+x),\quad Q=P-Nd,\quad B=Q+d .
\]
Since \(j_2=-n j_1\), equation (25) gives \(h=1-j_1(\omega_1-n\omega_2)\). The factor \(n+j_2(\omega_1-n\omega_2)\) in (27) is \(nh\), so (28) gives \(D=hP\) as in (68). In particular \(P=2d\,r_D^->0\). Cancelling \(h>0\) in (27) gives
\[
   P f_0=-nd W,\qquad P f_1=-n d^2 .
\]
Consequently \(sP=-Nd^2\), \(QW=P\omega_1\), and \(f_1 W=d f_0\). For the last identity, multiply the first Ernst equation by \(d\), the second by \(W\), and cancel \(P>0\).

The finite axis numerator \(V\) from the residue derivation satisfies \(V(h+d)=(h+d)B\) after imposing \(j_2=-n j_1\). Thus \(B=-2d\,r_D^+>0\). The right axis numerator becomes \(A=(d+s)(h+d)+dx\). The identity \(C=V(h+d)-A\) from (36)–(37) now reads
\[
   C=h(Q-s)+d(Q-s-x).
\]
These identities follow by polynomial expansion. In particular,
\[
 P(Q-s) = Q^2+Nd B >0 ,
\]
since \(P=Q+Nd\), \(sP=-Nd^2\), and \(N,d,B>0\). Hence \(Q-s>0\) for every nonzero \(n\).
[Finite and right axis numerators](residues.md)

## The case \(n^2>1\)

The definition of \(P\) gives
\[
 (N-1)(Q-s-x)=1+2d+(N-2)B .
\]
The right side is positive since \(N\) is an integer with \(N\ge2\) and \(B,d>0\). Thus each summand of \(C\) is positive. This argument needs only the second Ernst equation and the two finite axis signs besides \(h,d>0\).

## The case \(n=\pm1\)

Here \(P=1+2d\) and \(Q=1+d\). The identity \(f_1 W=d f_0\) implies \((d+n f_1)W=d\omega_1\), so (26) reduces to
\[
  j_1=(1+d)\omega_1+n x(\omega_2-f_0),\qquad
  -n j_1=-(1+d)f_0+(1-x)(\omega_2-f_0).
\]
Adding \(n\) times the second equation to the first gives \(n(\omega_2-f_0)=-(1+d)W\). Now \((1+d)W=P\omega_1\). Substitute in the first equation and multiply by \(\omega_1\) to get
\[
 x(1+P\omega_1^2)=(1+d)\omega_1^2 .
\]
In particular
\[
 (1+P\omega_1^2)(Q-x)=Q\,[1+(P-1)\omega_1^2]>0 .
\]
Therefore \(Q-x>0\). Since \(sP=-d^2\), also \(s<0\). This proves \(Q-s-x>0\) and \(C>0\).

Both cases allow \(j_1=0\), \(\omega_1=0\), either sign of either spin, and either sign of \(n\). Every cancellation above uses a strictly positive factor. In particular the proof requires no division by \(Q\), \(W\), either spin, or any denominator in (74)–(80).

## Black-ring control

The balanced \(n=0\) point after (64) lies in the same spin sector. At \(d=9/7,\ h=3/7,\ \omega_1=1/2,\ j_1=8/7\), with the other entries zero, one has \(P=Q=3/7\), \(s=0\), and \(x=4/7\). Consequently \(Q-s-x=-1/7\) and the two terms of \(C\) are \(9/49\) and \(-9/49\). This point satisfies all six endpoint signs.
[Lean verification of the balanced ring](../lean/VacuumBlackHoles/Statement.lean)
