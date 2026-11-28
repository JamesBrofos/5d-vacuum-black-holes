# The winding-one relative gap throughout an extremal neighborhood

**Exact algebra and limit argument, independently reviewed.** Fix \(n=1\). Consider any sequence of positive-length, signed, symmetric five-rod data with the lower gauges, \(h,d,e\to0\), all four finite jumps tending to zero, \(j_1,\omega_1\to1,\ j_2\to0\), and bounded \(\omega_2\). If either corner balances throughout the sequence, the complementary relative gap satisfies
\[
 \liminf\frac{|b_{\rm other}|}{\sqrt h}\ \ge\ \frac{\sqrt{15}}4 .
\]
With neither corner fixed, the limiting inferior of \(\max(|b_{DE}|,|b_{ER}|)/\sqrt h\) is at least \(\sqrt{15}/8\). Thus any smaller positive constant gives a bound in a full neighborhood of each such boundary point, uniformly for any fixed bound on \(|\omega_2|\). Both spins and all relative collapse rates are allowed. On subsequences where the complementary gap tends to zero with one corner exactly balanced, its sign is eventually positive. [Corner products](five-rod-joint-identity.md) · [Winding-one time minor](five-rod-one-gram.md) · [Three axial rows](five-rod-one-axes.md) · [Exact checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_one_extremal_rate.py)

Write \(p=-2r_D^+,r=2r_E^-,q=-2r_E^+,u=2r_R^-,\ S=d+e,\ Y=h+d,\ Z=h+S,\ z=f_1^E/e,\ \theta=d/S,\ \mu=Y/Z\). Set \(b=f_0^L,\ \gamma=j_2 b,\ A_l=\sqrt{P(l)}\), with \(P(l)=1+1/l+\gamma/[l(h+l)]\). We use \(pr=A_d^2,\ qu=A_S^2,\ q>1+\mu r\). The [left time skew](five-rod-time-pressure.md) gives \(\gamma\ge0\); the boundedness assumptions give \(\gamma\to0\). It suffices to consider subsequences with both relative gaps tending to zero. There \(p/r,q/u\to1,\ r/A_d,u/A_S,q/A_S\to1\), and \(u\to\infty\).

## Lengths and the spatial jump on every approach to joint balance

The matrix \(M=C_0+C_h\) in the three axial rows of (106), (119) in the 2020 paper is obtained by subtracting the actual two corner residues from the coefficient at infinity. With the two raw gaps unrestricted it is
\[
 M=\begin{pmatrix}
 p+q(1-z)^2&q(1-z)-1&1\\
 q(1-z)-1&q-1-r&rz\\1&rz&1-u-rz^2
 \end{pmatrix}.
\]
For \(v_0=(-Y,Y+ez,Z)^T,\ v_h=(-d,d+ez,S)^T\), the pole kernels and signs give \(v_0^TMv_h=0,\ v_h^TMv_h\le0\). The first contraction is
\[
 dY[p-r(1-z)^2]+e^2(1-z^2)-SZ(u-qz^2)=0.
\]
Subtract \(d/Y\) times this expression from the second contraction. Dividing by \(he/Y>0\) gives \(S(u-qz^2)\ge e(1-z^2)\). Substitution back in the first gives
\[
 (q-e/S)z^2\le u-e/S,\qquad d[p-r(1-z)^2]\ge e(1-z^2).
\]
As \(q/u\to1,\ u\to\infty\), the first shows \(|z|\le1+o(1)\).

Use \(a_y=1+\omega_1(j_1+j_2)/y,\ c_y=\omega_1 j_2/y\), the \(D,E\) projections from the spatial gauges. Their exact coupling is
\[
 u=\frac eS a_Z+(1-z)\left[\theta\frac{a_Z}{a_Y}rz+
                   \theta\frac{a_Z}{a_Y}c_Y-c_Z\right].
\]
Here \(a_Z/a_Y=\mu[Z+\omega_1(j_1+j_2)]/[Y+\omega_1(j_1+j_2)]=\mu(1+o(1))\). The denominators in this form are eventually nonzero since \(\omega_1(j_1+j_2)\to1\). The last two terms in brackets together are \(O(|j_2|/Z)=o(u)\). To see this uniformly, on \(|b|\le1/2\) the [left-axis bound](five-rod-left-spin-bound.md) gives \(|j_2|\le2h/3\). On \(|b|>1/2\), use \(|j_2|\le2\gamma\) and
\[
 \frac{\gamma^2}{Z^2 A_S^2}=\frac{\gamma^2 S}{Z^2(1+S+\gamma/Z)}
 \le\gamma S/Z\le\gamma .
\]
This argument allows \(\omega_2\) to vary across \(\pm1\) and uses no limit for \(j_2/h\).

The time minor gives \(\mu r/u\le1+o(1)\). Dividing the coupling by \(u\) now shows \(e/(ZSu)=O(1)\). Since \(S^2A_S^2=S^2+S+S\gamma/Z\to0\), it follows that \(e/Z\to0\), hence \(\mu\to1\). The time minor and monotonicity give \(A_d/A_S\to1\) and \(r/u\to1\). The correction \(P(l)/(1+1/l)=1+\gamma/[(h+l)(1+l)]\) decreases with \(l\), giving \(A_d^2/A_S^2\ge(S/d)(1+d)/(1+S)\). Consequently \(\theta\to1\), even when the original lengths approach zero at unrelated rates.

In particular \(e/(dr)=O(Z)\to0\). The second contraction inequality gives \((1-z)^2\le1+o(1)\). Thus every subsequential limit \(z_0\) lies in \([0,1]\). Substituting these estimates back into the spatial coupling gives, along any such subsequence,
\[
 G:=\frac{e}{ZS A_S}\ \longrightarrow\ 1-z_0(1-z_0)\ \in[3/4,1].
\]

The mixed contraction fixes the spatial jump more precisely. Dividing its equality by \(SZr\) gives \(1-(1-z_0)^2=1-z_0^2\), so \(z_0=1/2\) on every subsequence and \(G\to3/4\).

## The pressure difference and the rate

Define \(D=1+\mu A_d-A_S\) in this calculation and \(C=G/(1+\mu A_d/A_S)\). Then every subsequential limit of \(C\) belongs to \([3/8,1/2]\). The rational pressure formula yields
\[
 Z^2 A_S^2-Y^2 A_d^2
 =e\left[1+2h+d+S-\frac{h(h+\gamma)}{dS}\right].
\]
Division by \(Z(ZA_S+YA_d)\) gives the exact identity
\[
 D=1-C\,\frac SZ(1+2h+d+S)+C\,\frac{h(h+\gamma)}{dZ}.
\]
Since \(d\le S\), this implies \(D\ge1-C-o(1)+ChA_S^2\). Indeed \(S/Z=1-h/Z\) and \(h/Z+h(h+\gamma)/(SZ)=hA_S^2-h\); the error \(C[(S/Z)(2h+d+S)+h]\) tends to zero independently of \(h/S\). The arithmetic-geometric mean inequality now gives
\[
 \liminf \frac{D}{A_S\sqrt h}\ \ge\
 \min_{3/8\le c\le1/2}2\sqrt{c(1-c)}
 =\frac{\sqrt{15}}4 .
\]

The time minor implies \(D<q-A_S+\mu(A_d-r)\). If the inner corner balances, \(r=A_d\), and \((q-A_S)/A_S=b_{ER}(1+o(1))\). If the outer corner balances, \(q=A_S\), and \(\mu(A_d-r)/A_S=b_{DE}(1+o(1))\), using \(\mu A_d/A_S\to1\). The factors follow directly by solving \(pr=A_d^2,\ qu=A_S^2\) for their positive roots in terms of the relative gaps. With both corners free, the right side divided by \(A_S\) is at most \((2+o(1))\max(|b_{DE}|,|b_{ER}|)\). These estimates give both announced constants. On subsequences where the maximum gap stays away from zero, its quotient by \(\sqrt h\) diverges.

At the two winding-one signed, full-signature branches with \(d=h\), one has \(z_0=1/2,\ G\to3/4\) and \(|b_{\rm other}|/\sqrt h\to5/2\). The exact branch values also check the sign of the complementary gap. Both branches admit the previously constructed two-spin sequences. The winding-zero inner-balanced branch instead has \(d/h\to0,\ e=h\), hence \(d/(d+e)\to0\) while both relative gaps vanish. This is a control for the winding-one length conclusion. Its local lower bound comes from the separate \(m\ne0\) outer Gram inequality. The Lean rotating witness verifies the interior endpoint hypotheses and the Lean collapse sequence verifies the kinematic limits. The signed sequences on the two balance surfaces follow from the exact implicit-function constructions. [Winding-one branches](five-rod-extremal-surfaces.md) · [Two-spin sequences](five-rod-two-spin-branches.md) · [Winding-zero control](five-rod-zero-extremal.md) · [Lean witnesses](../lean/VacuumBlackHoles/FiveRodExtremalExteriorWitness.lean)
