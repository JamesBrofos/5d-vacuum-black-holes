# Retaining the time value at the two outermost corners

Let all finite axes lie to the right of a single nondegenerate horizon. Use the mass-normalized signed matrix data, unit determinants at the ordinary corners, and at least two distinct finite axes. Orient the last axis as \(E=(0,1)\), with complement \(R=(1,0)\). Write \(h=\lambda_H>0\), \(s>0\) for the sum of the earlier axis lengths, \(e=\lambda_E>0\), \(S=s+e\), \(Y=h+s\) and \(Z=h+S\). Write \(p,r\) for the positive doubled outgoing and incoming residues at \(Y\), and \(q,u\) for those at \(Z\). Thus \(r,q\) are the lower and upper magnitudes on \(E\). The pressure law gives \(pr=P(s)\), \(qu=P(S)\), where
\[
 P(l)=1+1/l+\gamma/[l(h+l)],\qquad \gamma=j_2f_0^L,\quad 0\le\gamma\le1-h .
\]
Everything through the horizon bound permits arbitrarily many preceding rods, both spins, and arbitrary imbalances at the earlier corners. [Native one-sided time and endpoint residues](six-rod-terminal-zero.md) · [Distance-weighted time budget](ring-time-budget.md)

**If the two outermost corners balance, then \(h<1/117\).** In fact put
\[
 h_*=(h+\gamma)\frac{(h+s)(h+S)}{(h+s+\gamma)(h+S+\gamma)}.
\]
Then \(sS>h(h+\gamma)\) and \(h\le h_*<1/117\). The balanced four-rod ring has only one ordinary corner. This bound concerns positive horizon length and still leaves a near-extremal regime.

## Time and angular constraints before imposing balance

Put \(a=-f_0^R,\ V=1-a^2,\ f=f_0^E,\ z=f_1^E/e\). The terminal value of the shifted right time row and the earlier two-row inertia estimate give
\[
 V\ge Z\bigl(1-1/P(S)\bigr)+\frac{Y}{e}rf^2>0,\qquad
 (q-1)(V+rf^2)\ge rV .
\]
Here \(q>1\) and the right time/axis principal minor gives \(uV\le1\). The first inequality keeps the \(Y\) pole, dropping the nonnegative contributions strictly between zero and \(Y\). Substituting \(rf^2\ge V[r/(q-1)-1]\) gives the strengthened inequality
\[
 \boxed{\quad V\left(1-\frac{Y}{Z}\frac{r}{q-1}\right)\ge e\bigl(1-1/P(S)\bigr).\quad}                 \tag{1}
\]
The right side is strictly positive. In particular \(q\ge 1+r\) whenever \(f_0^E=0\). With this zero time jump and \(P(s)>P(S)\), the data have \(pq/(ru)=(P(s)/P(S))(q/r)^2>1\), for every rod count and either spin. This includes all time-symmetric static data with zero time jumps. For the relative gaps \(g_1=(p-r)/(p+r)\) and \(g_2=(q-u)/(q+u)\), the sign of their sum is the sign of \(pq-ru\).

Keeping all three shifted time, right-axis and \(E\)-axis rows gives a further constraint. The sum of the residues below \(Y\) is
\[
 B=\begin{pmatrix}-V&a&0\\a&1-u&0\\0&0&q-1\end{pmatrix}
       -r(-f,-z,1)^T(-f,-z,1).
\]
Only the horizon lower pole contributes a negative square, and \(B_{11}<0\). Hence \(\det B\le0\). Writing \(F=1-uV\) and expanding gives
\[
 (Vz+af)^2\le F\left[f^2-V\left(\frac1{q-1}-\frac1r\right)\right].               \tag{2}
\]
This also holds at \(F=0\), since the identity multiplies the determinant by \(V/[r(q-1)]>0\). On two balances, \(u=q>1\) and \(r>q\). Completing the square in (2) gives
\[
 \big((q-1)f+az\big)^2\le F\big[z^2-1+(q-1)/r\big].                             \tag{3}
\]
It couples the last time and angular jumps. [Shifted frame and its residues](five-rod-outer-gram.md) · [The lower last-axis pole](six-rod-terminal-zero.md)

## Reducing the length estimate for two spins to zero second momentum

Under the two balances set \(x=1/r,\ y=1/q\), so \(0<x<y<1\). Define \(l_*=l(h+l)/(h+l+\gamma)\). Then \(s_*=x^2/(1-x^2)\) and \(S_*=y^2/(1-y^2)\). The difference \(l-l_*=\gamma l/(h+l+\gamma)\) is nondecreasing, hence \(e\ge S_*-s_*\). The ratio in (1) satisfies
\[
 \frac{Y}{Z}<\frac{x(1-y)}{y}<\sqrt{s_*/S_*}.
\]
The second strict inequality follows from \(1-y<\sqrt{1-y^2}\) and \(0<x<1\). Now \((h+l)^2/l_*=l+2h+\gamma+h(h+\gamma)/l\). Comparing at \(s,S\) proves \(sS>h(h+\gamma)\). Direct subtraction gives
\[
 h_*-h=\frac{\gamma[sS-h(h+\gamma)]}{(Y+\gamma)(Z+\gamma)}\ge0,\qquad
 \frac{Y}{Z}=\frac{h_*+s_*}{h_*+S_*}.
\]
In particular \(h\le h_*\le h+\gamma\le1\).

Since \(V\le1/u=y\), equation (1) implies
\[
 \frac{r(h_*+s_*)}{h_*+S_*}
 \le(q-1)\left[1-(S_*-s_*)\frac{1-y^2}{y}\right].
\]
Put \(A(v)=(1-h_*)v+h_*/v\). Substitution of the starred lengths gives
\[
 A(x)\le A(y)\frac{(1-y)(1+x^2/y)}{1+y}.
\]
The multiplier is strictly below one, excluding \(h_*=1\). Set \(t=x/y\) and \(D=(1-y)(1+t^2y)/(1+y)\). The last inequality gives
\[
 \frac{h_*}{1-h_*}\,(1-tD)\le y^2t(D-t),\qquad 0<t,y<1 .                         \tag{4}
\]
A direct rational bound suffices. The polynomial
\[
 (1+y)-t(1-y)(1+t^2y)
  -116y^2t\big[(1-y)(1+t^2y)-t(1+y)\big]
\]
is strictly positive on the open unit square. The exact checker converts its degree \((3,4)\) coefficient array to Bernstein form, quarters a box at both midpoints whenever a coefficient is negative, and terminates with 34 boxes of depth at most five. Every coefficient on each final box is nonnegative, and the only zero corner value is at \((t,y)=(1,0)\). This certifies positivity also on internal subdivision edges by the endpoint interpolation formula. Dividing the polynomial by \(1+y\) in (4) proves \(h_*<1/117\). [Exact subdivision and native controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_terminal_time_value.py)

## Off-balance tests at zero second momentum

For \(j_2=0\), (1) and \(V\le1\) give
\[
 q-1\ge r\,\frac{(h+s)(1+S)}{(h+S)(1+s)}.
\]
If \(pq/(ru)\le1\), then \(q/r\le\sqrt{P(S)/P(s)}\). Combining these two bounds forces \(J(s)<J(S)\), where \(J(l)=(h+l)/\sqrt{l(1+l)}\). Its derivative has the sign of \((1-2h)l-h\); also \(J(l)^2-1=[h^2-(1-2h)l]/[l(1+l)]\). It follows that a nonpositive sum of the two last relative gaps requires all three strict conditions
\[
 h<1/2,\qquad s>h^2/(1-2h),\qquad S>h/(1-2h).
\]
For the middle condition, a point with \(J(s)\ge1\) would lie on the decreasing part of the graph, above every later value. Thus the complementary regimes have strictly positive last-two product mismatch even with the two individual conical gaps unrestricted.

The interval-certified primitive six-rod two-spin data with vanishing product mismatch over *all three* corners have last-two relative gap sum above \(0.46\). Their first-corner mismatch is negative. The script checks this sum from the rounded-out enclosures of the native interval checker. Static six- and eight-rod controls have zero last time jump and strictly positive last-two gap sum. The singly spinning balanced four-rod ring and four choices of the signs of the Pomeransky–Sen’kov spins each have a single smooth corner. The two-terminal comparison has no second corner in that case. [Certified two-spin controls](ring-partial-balances.md)

The proof and exact controls passed independent review. A second exact real-arithmetic check independently isolated the sole nonpositive point of the clearing polynomial on the closed square at (1,0).
