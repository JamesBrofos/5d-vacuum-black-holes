# An exterior angular minor gives a strict inequality at each cut of a returning ring

Take a signed one-sided primitive index-zero chain in the normalized chart \(L,H,A_1,\ldots,A_k,R\), with horizon \((0,h)\), \(x_i=h+s_i\) the ordinary nodes, and \(P_i=1+1/s_i+\gamma/(s_i x_i)\), \(\gamma=j_2 f_0^L\). In the right exterior take the two rows \(R,V=R+\omega_1t_R\). The rank-one lower residue at \(x_i\) gives a real column \((R_i,V_i)\) on these rows. Put \(u_i=V_i^2\), \(m_i=R_iV_i\), \(w=\omega_1^2\), and \(c_i^2=R_i^2/P_i\), the left exterior angular square there. For the horizon endpoint magnitudes use \(H_-=-2r_H^-,R_-=2r_{A_1}^-\). Any choice of sign for each entire column gives the same result. [Native rows and cofactor convention](ring-exterior-duality.md)

At every ordinary node of any signed such chain, with arbitrary corner defects,
\[
 \sum_{j\ne i}\frac{(R_iV_j-R_jV_i)^2}{x_i-x_j}
 = w\left[(1-P_i)c_i^2+u_i\left(\frac{1}{H_- x_i}
                         -\frac{j_2^2}{h^2R_-s_i}\right)\right].                 \tag{1}
\]
Indeed \(F_R=C_0F_L^{-1}C_0\) and \(\det F_L=-1\) give the two-by-two minor
\[
 M_{RR}M_{VV}-M_{RV}^2=-w M_{LL}.
\]
The polynomial parts of the three right entries are \(0,w,0\), respectively. The two entries involving \(V\) have zero horizon residues. The residues of \(M_{RR}\) there are \(-w/H_-\) and \(w j_2^2/(h^2R_-)\); these also follow by taking the time pivot since the \(V\) row vanishes there. The three ordinary residues are \(R_i^2,u_i,m_i\). The double pole cancels at each node. Taking the coefficient of its simple pole gives (1). [Horizon projections and polynomial parts](ring-exterior-interpolation.md)

Now suppose every corner balances and \(k\ge2\). Write \(q=\sqrt{P_k},r=\sqrt{P_{k-1}},e=x_k-x_{k-1}\). The terminal axis is parallel to \(L\), so take complementary row \(R\) there; \(f=f_0^{A_k}\) is the terminal time jump. The last two lower columns in (1) satisfy
\[
 (R_{k-1}V_k-R_k V_{k-1})^2=rq w f^2>0 .
\]
The projection of the right axis at the last node is \(\sqrt q\), with \(V_k=\sqrt q(1-\alpha\omega_1)\), \(\alpha=-f_0^R\). At the preceding node the two projections are \(-\sqrt r z,-\sqrt r(\omega_1 f+(1-\alpha\omega_1)z)\), \(z=f_1^{A_k}/e\). The retained time minor forces \(f^2\ge(1-\alpha^2)[1/(q-1)-1/r]>0\). The last angular norm and \(|\alpha|<1\) force \(w>0\). [Terminal inequalities](ring-terminal-time-value.md) · [Angular residues](ring-interior-one-side.md)

For every cut after node \(a\), \(1\le a<k\), summing (1) cancels all same-side pairs, giving the strict inequality
\[
 \sum_{i\le a}\left[(P_i-1)c_i^2-u_i\left(\frac{1}{H_-x_i}
                  -\frac{j_2^2}{h^2R_-s_i}\right)\right]
 =\frac1w\sum_{i\le a<j}\frac{(R_i V_j-R_j V_i)^2}{x_j-x_i}>0 .       \tag{2}
\]
At the last cut the terminal pair is independent. For an earlier cut the first column is nonzero since \(u_1=1/\sqrt{P_1}>0\). At least one of the two independent terminal columns then has a nonzero minor with it. For the full chain the left sum is zero. A balanced four-rod ring has one ordinary node and the identity (1) reduces to equality with an empty sum, at either spin. On the six-rod returning chart all pair contributions can be evaluated from the [seven reconstructed parameters](ring-returning-reconstruction.md), by replacing the square with \(P_ic_i^2u_j+P_jc_j^2u_i-2m_i m_j\).

Equations (1)–(2) identify strict additional conditions involving the interior residues. Whether they suffice to rule out a two-spin ring with extra axes remains open. The [checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_ordinary_minor_energy.py) evaluates the full identity at symbolic spectral argument on the regular one- and two-spin rings and all ordinary pole identities on signed six-rod interval controls.
