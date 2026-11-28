# Sharp winding-one relative gaps

**Exact algebra and real analytic implicit functions, independently reviewed.** Use the positive-length, signed, symmetric, lower-gauged data and extremal limit of the [neighborhood theorem](five-rod-one-extremal-rate.md), including arbitrary bounded second angular velocity. On either individual balance surface the least possible limiting inferior of the complementary relative gap magnitude divided by √h is 5√3/4. For unrestricted gaps the sharp constant for their maximum absolute value is 5√3/8. The constants still hold and can be approached with both angular momenta nonzero.

## Compactification of all competing sequences

Use the notation of the neighborhood theorem. Write \(g=\max(|b_{DE}|,|b_{ER}|)\). It suffices to consider sequences with \(g=O(\sqrt h)\). On these sequences the cited proof gives \(d/S,Y/Z,r/A_d,u/A_S,A_S/A_d\to1\), \(z=t/e\to1/2\), and \(e/(ZS A_S)\to3/4\). Its pressure difference obeys
\[
 1-C-o(1)+Ch A_S^2\le 1+(Y/Z)A_d-A_S\le (2+o(1))gA_S,\qquad C\to3/8.
\]
Hence \(A_S\sqrt h\) is bounded above and away from zero. Since \(A_d^2\ge1/d\), \(H=h/d\) is bounded. Put
\[
 \delta=d A_d,\quad \ell=d/\delta^2=[1+d+\gamma/(h+d)]^{-1},\quad
 \tau=j_2/j_1,\quad \beta=j_2\omega_2,\quad W=j_1\omega_1=1-h-\beta .
\]
Here \(0<\ell\le1\), \(\delta^2=d^2+d+d\gamma/(h+d)\to0\), and \(\gamma/\delta^2=(1+H)(1-\ell-\ell^2\delta^2)\). The parameters \(L=\tau/\delta^2,I=\beta/\delta^2,V=b_{DE}/\delta\) are bounded. Indeed \(|j_2|\le2h/3\) when \(|f_0^L|\le1/2\), while \(|j_2|\le2\gamma\) otherwise. We may take a subsequence on which \(H,\ell,L,I,V\) converge.

Write \(X=d+f_1^D\), \(t=f_1^E\), and \(\xi=j_1[-f_0^L-\omega_1(d-t-j_1\omega_2-j_2\omega_1)]\). Define
\[
 (X,t,e,\xi)=\ell\delta^3(F,G,B,K),\qquad (R,U)=\ell\delta(r,u).
\]
Use rows \(D=(1,1), E=(0,1), A=(1,0)\) and the column \(c(y)=(1+W/y,\tau W/y)^T\). The five spatial identities from the [lower gauge and pole matrices](five-rod-small-second-spin.md) and the [corner formulas](five-rod-joint-identity.md) are
\[
 tr=e[(X/d)D-E]c(Y),\quad u=\nu c(Z),\quad er=\lambda M(Y)E^T,
 \quad D M(h)\sigma^T=0,\quad\nu M(Z)E^T=0 ,
\]
where
\[
 M(y)=\begin{pmatrix}(Z-y)(1+W/y)&d-t-\tau W-\xi/y\\
 (Z-y)\tau W/y&y+\beta-\tau\xi/y\end{pmatrix},\quad
 \lambda=E-(X/d)D,\quad \nu=A+zE-[d-(1-z)X]D/S,
 \quad \sigma=(A+(X/d-1)D)(1-(-t,e)^TE/S).
\]
These are contractions of the axial blocks of (106), (119) in the 2020 paper. The sixth equation records the actual inner gap,
\((1+\delta V)R^2=(1-\delta V)(\ell\delta)^2P(d)\).

From the previously derived limits \(R,U\to1\), \(B\to3(1+H_0)/4\), \(G\to B_0/2\). The inner gauge gives \(F\to(1+H_0)/2\) since \(c_2(Y)/r=O(\delta)\) and \(YDc(Y)\to1\). Next \(\nu=(\nu_1,\nu_1+z-1)\) with \(\nu_1=[e+(1-z)X]/S=O(\delta)\), and \(\nu_1+\tau\nu_2=Z(u-\nu_1)/W\) has magnitude comparable to \(\delta\). The last spatial identity gives
\[
 \xi/Z=[\nu_1(d-t-\tau W)+\nu_2(Z+\beta)]/(\nu_1+\tau\nu_2).
\]
To bound this quotient when \(\ell\to0\), multiplying the displayed formula by \(Z/(\ell\delta^3)\) gives a uniform bound for \(K\), since \(Z/(\ell\delta^2)\) is bounded and the numerator is \(O(\delta^2)\). In particular \(\xi/Z=O(\delta)\). The identity \(\gamma=-\tau\xi-\tau W(d-t)+W\beta+\tau^2W^2\) implies \(I_0=(1+H_0)(1-\ell_0)\).

## Uniform first derivative

Substitute in the six equations, clear denominators on positive data, and cancel the common powers of \(\delta\) in each numerator. This gives a polynomial system which extends across \(H=0\) and \(\ell=0\). The fourth numerator at \(\delta=0\) gives \(K=-F\) at the limiting point. With external parameters \((H,\ell,I,L,V)\), write \(k=\sqrt{\ell+I/(1+H)}\) and \(T=(1+H)k\). At \(\delta=0\) the numerator vector vanishes at
\[
 (F,G,B,K,R,U)=(T/2,3T/8,3T/4,-T/2,k,k).
\]
At every actual limiting point \(k=1\). The six-variable Jacobian determinant is \(-27 k^6(1+H)^7/16\), including at either edge. The real analytic implicit function theorem therefore gives a unique local solution as a function of the external parameters and \(\delta\), and every sufficiently late point of our convergent subsequence lies on it.

The rational expression \(b_{ER}=[(\ell\delta)^2 P(S)-U^2]/[(\ell\delta)^2P(S)+U^2]\) extends analytically there after cancellation. Its value vanishes along the entire \(\delta=0\) slice of this implicit solution. Implicit differentiation at fixed external parameters gives
\[
 V+\partial_\delta b_{ER}=5[(2+H)k^2+\ell]/(8k).
\]
The checker verifies the slice identity, Jacobian and derivative by exact symbolic arithmetic. Vanishing throughout that slice makes the first-order limit valid for moving external parameters, with no differentiability required of the original sequence. Thus \((b_{DE}+b_{ER})/\delta\to5(2+H_0+\ell_0)/8>0\). As \(g=O(\delta\sqrt{H\ell})\), this forces \(H_0\ell_0>0\). Dividing by \(\sqrt h\) gives a limiting sum at least
\[
 \frac{5(2+H_0+\ell_0)}{8\sqrt{H_0\ell_0}}
 \ \ge\ \frac54\sqrt{(2+\ell_0)/\ell_0}\ \ge\ 5\sqrt3/4 .
\]
Equality requires \(H_0=3,\ell_0=1\). An individual balance leaves just the complementary gap in this sum. In the free problem the maximal absolute gap dominates one half of its absolute sum. [Exact calculation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_one_sharp_rate.py)

## Attaining families and controls

Use the seven-unknown physical chart of the [extremal surface construction](five-rod-extremal-surfaces.md), now with \(d=\varepsilon^2, h=3\varepsilon^2\), \(\omega_1=(1-h)/j_1\). The rational centre in its variable order \((v,c,U,V,F,G,b)\) is \((1,3/2,-5/2,0,2,3/2,3)\). Impose separately \(B_{DE}=0,B_{ER}=0,B_{DE}=B_{ER}\) as the seventh equation. The normalized physical Jacobians are respectively −442368, 442368 and −3538944. The exact implicit jets verify all four nonzero symmetry pivots, all eight endpoint signs, and all twenty strictly positive signed Bernstein coefficients on the five rods, including the compactified exterior axes. The four corner residues have magnitudes \(1/(2\varepsilon)+O(1)\). The surviving raw gap tends to 15/4 on each balance surface, and both raw gaps tend to 15/8 on the third family. Dividing by the incident residue sum and then by \(\sqrt h=\sqrt3\,\varepsilon\) gives the claimed constants.

At fixed sufficiently small positive \(\varepsilon\) the Jacobians remain nonsingular. Vary \(j_2\) with \(\omega_1=(1-h-\omega_2j_2)/j_1\); the same seven original rational equations depend analytically on this additional parameter. The four pivots, endpoint signs and strict Bernstein coefficients persist. For each \(\varepsilon\) choose either sign of sufficiently small nonzero \(j_2\) so the change of each relative gap divided by \(\sqrt h\) is below \(\varepsilon\), and the change in each physical coordinate is also below \(\varepsilon\). This gives attaining sequences with both spins. These families have limiting second velocity zero. The uniform lower bounds cover every bounded second velocity; sharpness on a separately prescribed nonzero limiting-velocity stratum is open. At winding zero the known inner-balanced family has limiting complementary ratio 2, strictly below 5√3/4. The existing [Lean witness](../lean/VacuumBlackHoles/FiveRodExtremalExteriorWitness.lean) checks kinematic boundary data and an interior rotating witness. The attaining families here use the analytic proof. [Zero-winding control](five-rod-zero-extremal.md)

Lean constructs a signed positive-length sequence on each original single-corner balance surface at h=3d, with the six gauges and spectral symmetry. For the singly spinning sequences the raw complementary gap tends to 15/4 and the relative complementary gap divided by √h tends to 5√3/4. [Sequences](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/lean/BlackLens/FiveRodExtremalSequences.lean) · [Limits](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/lean/BlackLens/FiveRodExtremalRates.lean)
