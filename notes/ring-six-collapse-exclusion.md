# Six returning rods cannot all shrink at exact balance

For primitive one-sided six-rod index-zero signed data with every ordinary corner balanced, the total dimensionless length \(Z=h+d+b+e\) is bounded away from zero. This excludes sequences on which the horizon and all three finite axes shrink. It does not exclude a sequence on which an exterior finite axis retains positive length. The proof uses exact balances; the [certified partial corner balances](ring-partial-balances.md) satisfy fewer conditions. The balanced four-rod ring genuinely has collapsing solutions.

Suppose a fully balanced sequence has \(Z\to0\). The finite vectors must be \(L,D=(1,a),E=L\), where \(a=\pm1\); choose complements \(R,L,R\). Write \(d,b,e\) for the three lengths, \(s=d+b,\ S=s+e,\ Y=h+s\), \(r=\sqrt{P(s)},q=\sqrt{P(S)}, x=1/r,y=1/q\). Set \(z=f_1^E/e,\ t=f_1^D/b\), \(\alpha=-f_0^R\), \(w=\omega_1^2\) and \(\delta=1-\alpha\omega_1\). The lattice estimate gives \(1/2<|z|<1\). The [all-count exterior bounds](ring-one-sided-collapse.md) give \(\gamma=O(Z),\ |j_2|=O(Z),\ d=O(hZ),\ 1-w=O(Z)\) and \(\delta/Z\to1\).

The [terminal time value](ring-terminal-time-value.md) gives \(sS>h(h+\gamma)\), hence \(S>h\) and \(Z/2<S<Z\). The corner pressures are \(P(l)=[(h+l)(1+l)+\gamma]/[l(h+l)]\). Thus \(q\) is bounded above and below by positive constant multiples of \(1/\sqrt Z\). At the penultimate node \(x^2=sY/[Y(1+s)+\gamma]\ge c s^2/Z\) for some positive constant \(c\).

The native mixed ordinary masses at \(Y,Z\) give
\[
 q\delta=\frac{e-b(a-z)t}{b+e},\qquad
 t=-r(\omega_1 f_0^E+\delta z).
\]
Their lower projection at \(Y\) therefore has square \(t^2/r\le1-w\). These identities follow from the two last spatial transfers and the three-pole exterior duality. [Native axis projections](ring-exterior-duality.md) · [Six-rod normalizations](ring-six-second-spin.md)

We have \(q\delta=O(\sqrt Z)\) and \(t^2 x=O(Z)\). Since \(b\le s\le Z\) and \(x\ge c' s/\sqrt Z\), it follows that
\[
      b|t|/S=O(Z^{1/4}).
\]
Indeed the numerator is at most a constant times \(Z^{3/4}\sqrt s\), and \(S>Z/2\). The first mixed-mass equation now gives \(e/S=O(Z^{1/4})\) since \(|a-z|\le2\) and \(b+e\le S\). Hence \(e=o(Z)\), and \(Y/Z\to1\).

The final time jump cannot be that small. Write \(U_E=j_2+z[j_1-\alpha(1+S)]\), and \(K_Z=w_Z/c_Z\) for the shifted horizon projection divided by the left exterior upper amplitude at \(Z\). Here \(c_Z^2=y\) and \(w_Z^2\le1-w\), so \(K_Z=O(Z^{1/4})\). The [weighted spin and time recurrence](ring-terminal-weighted-spin.md) gives
\[
          \omega_1 U_E=\omega_1 j_2+
                 z[j_2K_Z-\gamma\delta/Z],
 \qquad f_0^E=\frac{e}{sP(s)}[U_E/Y-z\alpha].
\]
The first equality and \(w\to1\) imply \(U_E=O(Z)\). The second, with \(Y/Z\to1\) and \(sP(s)\ge1\), gives \(|f_0^E|=O(e)=o(Z)\). On the other hand the [time and angular minor](six-rod-terminal-zero.md) gives
\[
 (f_0^E)^2\ge(1-\alpha^2)\left(\frac1{q-1}-\frac1r\right)
    > Z(1-y^2)y^2 .
\]
We used \(r>q>1\), \(1/(q-1)-1/q>y^2\), and the signed time value at \(Z\). The lower bound is a positive constant multiple of \(Z^2\) for all sufficiently large indices. This contradicts \(|f_0^E|=o(Z)\).

Only the deduction \(e/S\to0\) uses the three finite axes; longer angular prefixes modify the mixed mass \(q\delta\). No rate of approach to extremality was fixed. An explicit lower bound for \(Z\) has not been evaluated. [Native checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_one_sided_collapse.py)
