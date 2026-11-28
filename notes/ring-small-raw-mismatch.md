# A raw conical mismatch persists when a fixed one-sided diagram collapses

Fix a primitive one-sided index-zero diagram with at least two finite axes and unimodular ordinary corners. Among all its signed positive-length data, there exist \(c>0\) and \(Z_*>0\) such that if the total horizon and finite-axis length \(Z=h+S<Z_*\), at least one difference of the positive doubled outgoing and incoming magnitudes has absolute value greater than \(c\). The argument does not bound the relative differences away from zero. The genuine single-axis four-rod rings balance at arbitrarily small total length.

Suppose to the contrary that \(Z\to0\) and, at each ordinary pole, \(q_i-l_{i+1}\to0\). Put \(\rho_i=q_i/l_{i+1},\ \Pi=\prod\rho_i\). The unit corner product gives \(q_i l_{i+1}=P_i\ge1+1/S\). Thus \(q_i,l_{i+1}=\sqrt{P_i}+o(1)\) and \(\Pi\to1\). The [near-conical limit](ring-one-sided-collapse.md) gives \(\gamma\to0\). Use its notation \(X_i=h+s_i,\ d=s_1,\ U=h+\gamma,\ D_i=X_i(1+s_i)+\gamma,\ w=\omega_1^2,\ T=\ell H_+,\ \kappa=H_-/H_+\); lower ordinary weights are \(u_i=V_i^2\), upper ones \(c_i^2\). Set \(A=\sum u_i/X_i,\ B=\sum u_i/s_i\). Its exact endpoint formulas (2) hold for these unbalanced data.

## A bound on the perturbation of the interpolation product

We show \(\gamma=O(Z)\). If \(\gamma/Z\to\infty\) on a subsequence, then \(\sqrt{P_i}\ge\sqrt\gamma/Z\) uniformly, and
\[
 \rho_i=1+o(Z/\sqrt\gamma)=1+o(\sqrt\gamma),\qquad \Pi=1+o(\sqrt\gamma).
\]
The product estimate uses the fixed rod count. Equation (2) gives \(\kappa^2<\Pi\), \(T\to1\) by \(1-T\le S/U\), \(w\to1\) by the lower terminal angular norm, and \(\kappa\ge wU/[T(1-U)]\). The first pole satisfies \(u_1^2/(dX_1)=\rho_1/D_1\). Since \(u_1\le A X_1\), \(A\le 2+o(1)\), and \(D_1/\gamma\to1\), this gives \(d=O(h\gamma)\), \(u_1=O(h)\) and \(\kappa=O(\gamma)\). For the last implication use \(u_1/d=\rho_1 X_1/(D_1u_1)\le B\), \(\kappa B=\kappa w+T\Pi\). Also \(A Z\le\kappa\) eventually.

Write \(\tau=u_k/Z\), which is at least \((1-o(1))\sqrt\gamma/4\) by the native last time value. As in the [exact balance estimate](ring-one-sided-collapse.md), \(AB\ge\rho_1/D_1+B\tau\). Cauchy–Schwarz gives
\[
 \gamma\kappa AB/\Pi\le A-1 + A\sum_i X_i c_i^2 .
\]
Indeed the second Cauchy factor is \(1-\gamma(T+w\kappa/\Pi)+\sum X_i c_i^2\) and \(\kappa B/\Pi=T+w\kappa/\Pi\). Combining and replacing \(1-\gamma/D_1\) by \((1+d)u_1^2/(d\rho_1)\) gives
\[
 \gamma T\tau+1-w
 \le \frac{\kappa(1+d)}{\rho_1}\frac{u_1^2}{d}
   +\frac{\kappa\gamma}{D_1}(1-\rho_1/\Pi)
   +\sum_i(AX_i-\kappa)c_i^2 .
\]
The last sum is nonpositive. The first term is at most \([1+O(\gamma)+o(\sqrt\gamma)]u_1\) because \(\kappa u_1/d\le\kappa w+T\Pi\). The middle term is \(o(\gamma^{3/2})\). Subtracting \(1-w\ge u_1\), and using \(h\le Z=o(\gamma)\), gives \(\gamma T\tau=o(\gamma^{3/2})\), a contradiction.

## The two distinct terminal poles

Now \(D_1=O(Z)\), \(j_2=O(Z)\), and the same first pole estimate gives \(\kappa=O(Z)\). The exact exterior square satisfies
\[
 G:=\sum_i (V_i-X_iR_i)^2/X_i
 =T\kappa-(1-w)-\gamma(T+w\kappa/\Pi)+\sum_i X_i c_i^2=O(Z).
\]
Let \(u,q\) be the incoming and outgoing last magnitudes, and \(r\) the incoming one on the terminal axis at \(Y=h+s\), where \(s=S-e\). The final primitive generator must be \(E=L\) up to sign: a nonzero transverse integer \(m\) implies \(q>1+um^2\), contradicting the vanishing raw gap. [General terminal minor](five-rod-outer-gram.md) · [Arbitrary one-sided transfer](ring-one-sided-bridge.md)

Take the complementary row \(R\) on \(E\), and write \(z=f_1^E/e, f=f_0^E,\ \delta=1-\alpha\omega_1,\ \alpha=-f_0^R\). The [three native angular rows](ring-interior-one-side.md) give \((q-e/Z)z^2\le u-e/Z\) without imposing either balance. Indeed the residues strictly below \(Y\) annihilate the affine angular kernel at their own nodes; contracting their sum at zero and \(Y\) gives a nonpositive number. Evaluation of that contraction with independent pivots gives \(e[e(1-z^2)-Z(u-qz^2)]\). Since \(q,u\to\infty,\ |q-u|\to0\), it follows that \(|z|\le1+o(1)\).

The native inequality \(q>1+(Y/Z)r\) implies \(Z\sqrt{P(S)}-Y\sqrt{P(s)}>Z(1-o(1))\). The difference of the squared terms on the left, divided by \(S-s\), is \(1+2h+s+S-h(h+\gamma)/(sS)\). Hence \(S\ge(1-o(1))h\). Write \(y=1/\sqrt{P(S)}, x=1/\sqrt{P(s)}\). We obtain \(y\) bounded above and below by positive multiples of \(\sqrt Z\). The last two nonnegative summands of \(G\) give \(u(\delta-Z)^2/Z\le G\), \(r[\omega_1 f+(\delta-Y)z]^2/Y\le G\). Thus \(\delta/Z\to1,\ 1-w=O(Z),\ f=O(Z)\).

The terminal time minor now gives \(f^2\ge Z(1-y^2)[1/(q-1)-1/r]\). From \(q=1/y+o(1), r=1/x+o(1)\) it follows that \(y-x=O(Z)\), hence \(x/y\to1\). Since \(P(l)/(1+1/l)\) decreases in \(l\), we obtain \(s/S\to1\) and \(e=o(Z)\). The native terminal time recurrence and horizon projection hold exactly at arbitrary defects:
\[
 \omega_1U_E=\omega_1j_2+z[j_2w_Z/c_Z-\gamma\delta/Z],\qquad
 f= e(U_E/Y-z\alpha)/[sP(s)] .
\]
Here \(c_Z^2=1/q\), \(w_Z^2\le1-w\) and \(Y/Z\to1\), so \(U_E=O(Z)\) and \(f=o(Z)\). But \(r\ge q-o(1)\) gives \(1/(q-1)-1/r\ge(1-o(1))/q^2\), contradicting the lower bound on \(f^2\). [Two terminal native identities](ring-terminal-weighted-spin.md) · [Checks before imposing corner balance](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_one_sided_collapse.py)
