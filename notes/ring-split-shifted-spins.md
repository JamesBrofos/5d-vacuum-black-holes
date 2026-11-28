# Distinct effective spin readings on a six-rod split ring

**Independently reviewed hand proof.** Use the surviving six-rod layout \(L,A,D,H,E,R\), with \(A=R=(1,0),\ D=E=(b,1)\), \(b\neq0\), positive lengths, and the signed, mass-normalized data. Let \(J=bj_1+j_2\) and define \(s,l,e,h,d,Y,W,Z,P,r,q,z,\alpha,\beta\) as in the [projected-zero obstruction](ring-split-projected-zero.md); \(f=f_1^D\) uses the complement \(R\). Under full balance, whenever \(|z|\ge1\) the nonnegative readings
\[
           m_s=|j_1+fJ/l|,\qquad m_Z=Wq|\alpha|
\]
are positive and satisfy
\[
 \frac{m_s}{m_Z}<\sqrt{1-h}\qquad\hbox{or}\qquad
 \frac{m_s}{m_Z}>\frac1{\sqrt{1-h}} .
\]
This is necessary for every integer \(|b|\ge2\), since the [interior kernel](ring-split-six-kernel.md) would otherwise force \(|b|=1\). For \(|b|=1\) it restricts the large-spatial-jump branch only.

Let \(V\) denote the left time mass at \(s\), and \(U\) the right time mass at \(Z\), excluding the right horizon atom. The native interior mixed pole gives \(V(l+h)r=m_s^2\); write \(|\tau|=\sqrt{V/[(l+h)r]}\). The upper bound from the left angular Gram and remote pole is \(z^2\le F(1/r+\tau^2)\), for \(F=1-1/q\). The opposite angular lower bound and \(r>P\) give \(F(1/r+1/\alpha^2)<1\) as in the previous note. Hence \(\alpha^2\tau^2>1\). Set \(k=Wq\). Then \(m_Z^2=kU\). The pressure inequalities \(e q^2>V/(Z-s)\), \(l r^2>U/(Z-s)\) still hold with arbitrary horizon time atoms, by dropping their nonnegative contributions. Exactly as at zero projected spin,
\[
 k^2> V-\frac{m_s^4}{UV},\qquad
 1<\alpha^2\tau^2< V(m_Z/m_s)^2+U(m_s/m_Z)^2 .
\]
The second inequality follows by multiplying \(V^2<k^2V+m_s^4/U\) by \(\alpha^2/m_s^2\). Since \(U+V\le1-h\), it proves the stated separation.

There is also an independent sign test from the interior angular pole. Choose its upper pivot on \(A\) positive. The left angular amplitude is \(-z\sqrt r\), and the time amplitude is \((j_1+fJ/l)/[(l+h)\sqrt r]\), by the signed mixed residue. The angular minimizer \(k_L\) satisfies \(P(1-k_L\beta)^2\le1\), so \(k_L\beta>0\). Its residual at \(s\) has absolute value at most one. Therefore if \(|z|\sqrt r>1\),
\[
                     \beta z(j_1+fJ/l)<0 .
\]
The first mixed pole, in the same frames, gives the exact further equality
\[
       dY P\beta=sJ-(b-z)\,[s j_1+l(j_1+fJ/l)] .
\]
For the latter identity apply the left exterior coordinate row at zero to \((I-C_AA/s)(I-C_DD/d)c\) in the [native mixed time column](ring-split-six-no-diagonal-collapse.md). Off balance \(P\) is the outgoing magnitude there.

## Signs of the exterior time readings for the first two windings

Full balance at \(|b|=1,2\) requires
\[
              \alpha j_1>0,\qquad\beta j_2>0,\qquad b\alpha\beta<0 .
\]
The first inequality in fact holds in every nonzero singleton winding. On either side, let \(S\) be the finite-axis length there, \(Y_*=S+h\), \(P_*\) the balanced exterior residue, \(t\) its exterior time reading (\(\alpha\) on the right and \(\beta\) on the left), \(K=P_*t^2\), and \(i\) the corresponding spin component. The [weighted shifted-time estimate](ring-split-spin-cancellation.md) gives \(|E-tj_i|\le\sqrt{S U G}\), where \(E=Y_*K+U\), \(0\le G<1\). If \(tj_i\le0\), completing the square in \(\sqrt U\) yields \(Y_*K+|tj_i|\le SG/4\). By \(|j_i|\ge Y_*\sqrt{P_*-1}\) and \(K\ge P_*-1\), this forces
\[
        (P_*-1)(1+1/\sqrt{P_*})<1/4 .
\]
The left side is strictly increasing for \(P_*>1\) (write it as \(P_*-1+\sqrt{P_*}-1/\sqrt{P_*}\)) and exceeds \(1/4\) at \(17/15\). Therefore a nonpositive exterior spin product requires \(P_*<17/15\). The right has \(q>7\), proving the first assertion.

If the left product were nonpositive, put \(p=P-1<2/15\). We have \(\alpha^2\ge1/p\), \(Wq\alpha^2\le1\), and \(q>7\). The right weighted Cauchy estimate then gives \(|j_1|\le(1+\sqrt W)/|\alpha|\le\sqrt p(1+\sqrt{p/q})\). Since \(|j_2|<(|b|+1)|j_1|\) by [spin cancellation](ring-split-spin-cancellation.md), the left spin lower bound implies
\[
 \frac{225}{64}<\frac1{P^2-1}\le d<Y<(|b|+1)(1+\sqrt{p/q})
             <3(1+\sqrt{2/105})<225/64
\]
for \(|b|\le2\). This contradiction proves both exterior products are positive there. The sign of \(b\alpha\beta\) follows from the required cancellation of \(b j_1\) and \(j_2\).

## Vanishing projected spin along complete collapse

For fixed \(|b|\ge2\), even a sequence on the exact sheet \(J=0\) with all ordinary relative mismatches tending to zero cannot have \(Z\to0\). This strengthens the finite-length exclusion with respect to approximate balance. The winding-one case is covered by the [independent complete-collapse exclusion](ring-split-six-no-diagonal-collapse.md).

Indeed \(|j_1|\to M=1/(|b|+1)\), \(E_R\to M\), and \(|j_2|,E_L\to1-M\) from the [third moment](ring-exterior-third-moment.md). On this sheet the only right time atom is the outer one, and \(E_R=\alpha j_1\), so \(|\alpha|\to1\), and \(Wu\to M\) for the measured incoming magnitude \(u\). The left angular minimizer has \(|k_L|\to1\) as its spin saturates its positive mass. Before any balance, the angular kernel gives \(\liminf |z|\ge1\) along such a putative sequence. Indeed if a subsequence had \(z\to z_*\), \(|z_*|<1\), divide its [off-balance two-row contraction](ring-split-diagonal-collapse.md) by \(P dY\); the infinity term vanishes, the first-corner term tends to \(z_*^2-1<0\), and the interior coefficient is eventually negative because \(|b-z_*|>1\).

Now the interior time residue gives \(V(l+h)r_0=j_1^2\), so its normalized time reading has size \(|\tau|=V/|j_1|\). The angular residual at that node gives \(\big||z|-|k_L|\,|\tau|\big|\le1/\sqrt{r_0}\to0\). On any subsequence with \(V\) convergent we have \(|z|\to x=\lim V/M\ge1\). The two pressure inequalities replace \(q^2,r^2\) by \(qu,r_0r_1\). With \(q/u\to1,r_1/r_0\to1\), the same elimination as above gives
\[
 \frac{q}{u}(Wu)^2 > V-\frac{r_1}{r_0}\frac{j_1^4}{U V}.
\]
Here \(U=E_R\to M\) and \(V\to Mx>0\). Substitution gives \(x^2\le M(x+1)\), impossible for \(x\ge1\) and \(M\le1/3\).

The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_shifted_spins.py) checks the two signed mixed-pole readings on a rotating six-rod interval control with nonzero projected spin. It verifies both budget reductions and the sign thresholds in rational arithmetic, and replays positive-length controls with exact projected spin zero in the companion checker.
