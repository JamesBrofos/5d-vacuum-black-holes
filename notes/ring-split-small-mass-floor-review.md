# Independent review of the larger-side time mass floor

**Reviewed hand proof.** The submitted strict bound \(E_R>10^{-60}\) holds for arbitrary axis counts, either sign of either spin, and either first diagonal. The two left corner balances and the terminal right balance are the only balances used. All other ordinary and horizon atoms retain their native signs. The comparisons refer to the mass-normalized LT system with positive lengths, signed endpoints and primitive smooth ordinary corners. [Submitted proof](ring-split-small-mass-floor.md) · [Independent checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_small_mass_floor_review.py)

## The selected ordinary pole

Use \(0,s,d,Y,Z\) and the other notation of the submitted proof. At each axial upper pole \(i\), including \(d\), let \(u_i\) and \(b_i\in\mathbb R^2\) be its signed amplitudes on \(t_L\) and on the angular rows \(L,A\). Set \(u_i=0\) at right ordinary nodes. Eliminating the positive horizon column at \(Y\) from the zeroth moment gives a matrix \(C\) with columns \(k,(b_i-ku_i)_i\), where \(k=\sum_i u_i b_i/(1+\sum_i u_i^2)\). Its row Gram is \(\operatorname{diag}(1,P-1)\). The upper square at \(s\) has readings \(\sqrt r(\tau,-z,1)\). Thus \(C\) sends the selected vector \((u_s,e_s)/\sqrt r\) to \((-z,1)\), and the mass-weighted vector \((E,((Y-i)u_i)_i)\) to \((j_2,j_1)\).

Projecting these vectors off both rows gives squared norms \(D+1/r-Q,\ \Delta-Qj_1^2\) and cross term \(\tau(E+Y-s)+zj_2-Qj_1\). This proves (1), including when a residual norm vanishes. The right spin bound and the third time moment give \(|j_1|\le\sqrt{M(M+W)}\) and \(\Delta\le M(M+W)\). The terminal atom gives \(0<Wq<Wq\alpha^2\le M\), so \(M>0\), \(W<M/7\), and the chosen square yields (2) by the triangle inequality. In particular a vanishing individual horizon atom causes no division. The strict lower bound on \(D\) follows from \(Q-1/r>Q-1/P=x^2/(1-x)>x^2\). [Two-row spin Gram](ring-split-two-angular-spin-budget.md) · [Third moment](ring-exterior-third-moment.md)

## The two applications of the angular moments

In the mixed estimate the factor \(V+S\) consists only of the time atom at \(s\) and the left ordinary atoms strictly between \(s\) and \(d\). Their total is below one. At full local balance the angular factor divided by \(d^2\) is at most \(t^2(Y-s)r\), since \(PdY>s^2\), \(v<1\), and every opposite ordinary contribution being discarded is nonnegative. Pressure monotonicity for distance times its square root gives \(L_*<p\) and hence \(t(Y-s)r<YP\). The triangle inequality gives (3) with either sign of \(z\) or \(\beta\). [Independent mixed-cost review](ring-split-first-mixed-cost-review.md)

For the repeated angular generator the mixed pair \(A,R\) has only its lower residue 1 at zero. Both rows there lie on the lower square, whose contribution to \(A-R\) is \((P-1)^2/P\). Use subscripts on \(A_i,R_i\) for their native square-root amplitudes. The \(Y\)-weighted return gives the following precise version of (5):
\[
\begin{split}
\sum_{s<i\le d}(Y-i)A_i^2={}&Y(P-1)^2/P-(Y-s)r
+\sum_{s\le i<d}(Y-i)R_i^2-hR_d^2\\
&+\sum_{w>Y}(w-Y)A_w^2-\sum_{w>Y}(w-Y)R_w^2 .
\end{split}
\]
At \(d\), both spatial residues are negative and their mixed entry is zero. The upper horizon endpoint \(Y\) has weight zero. The reverse exterior angular budget bounds \(\sum_{s\le i<d}R_i^2\le1\), and the first-axis budget bounds \(\sum_{w>Y}A_w^2\le P-1\), since the respective conjugate time amplitudes vanish on these remote ordinary nodes. On the left side the \(A_d\) term remains. Applying Cauchy with every left time mass after \(s\), including the atom at \(d\), bounds \((j_1-m_s)^2\) by this sum. The total of those masses is below one. Finally \(Y(P-1)^2/P+Y-s<YP\) and \((Y-s)r>L_*\), giving the strict last inequality in (5). [Native weighted moments](ring-split-lattice-moments.md)

## Rational checks

For \(M\le10^{-60}\), \(E>49/50\), \(d<1\), and \(Y/E-d<(9/7)M/E<3M/2\), so \(\sqrt{1+Y/E}<3/2\). Squaring \(T\le v\sqrt{1+Y/E}+4M/E\) gives \(D<d+14M\). The two exact identities
\[
Q=\frac{p+d}{1+\sum M_w/w},\qquad
\frac1{1+\rho}-\frac{t}{t+\rho}=\frac{(1-t)\rho}{(1+\rho)(t+\rho)}
\]
give the lower bound for \(Q\) and the pressure difference (4), respectively. The elementary inequality \(1/(1+B)\ge1-B\) holds even if \(M/d\) is large. From \(D>Q-x\), \(p-x\ge d^2/p\) and \(p<2\) we obtain \(d^3<Mp(p+15d)<34M\). Hence \(d<4\cdot10^{-20}\), \(p<3\cdot10^{-10}\), and (3) gives \(a<10^{-4}\). The linear third moment used here is \(j_2^2\ge E-M-(Z-Y)M>1-4M\).

Now \(Y-s>Y/2\). In (2), \(\sqrt{E(E+Y)}\le E+Y/2\) gives \(ED/2<2M(Q+\sqrt D)\); \(Q<2x<2\sqrt D\) gives \(x<13M\). The terminal pressure gives \(M^2>uE/(1+u)\), whence \(u<3M^2\). The pressure-difference bracket in (4) is below \(39M+6M^2<40M\), since \(M/p\le\sqrt{(1+u)M}<1\). Meanwhile \(L_*^2\ge tM/(t+u)>M/2\), so \(|m_s|>\sqrt M/3\) and \(|j_1|<\sqrt M/12\). Squaring their difference gives more than \(M/16\), whereas (5) gives less than \((40/10000+6M)M<M/16\). This confirms the submitted constant, including equality at the excluded threshold.

**Strengthened scalar comparison, subsequently independently verified.** The same native inequalities also exclude \(M\le10^{-9}\). The bounds \(D<d+14M\) and \(d^3<34M\) above still hold. Hence \(d<1/300,\ p<3/50,\ g_0<3/25\). Also \(|j_2|-|j_1|>99/100\). The first use of (3) gives \(a<(3/25+7/20)/(99/100)<1/2\), sufficient for \(x<13M,\ u<3M^2\). Reinserting \(d=px<(3/50)13M<M\) in the pressure gives \(p^2<9M/4\), hence \(g_0<3\sqrt M<10^{-4}\). The second use of (3) gives \(a<1/90\). The bracket in (4) is now below \((13+32M)M<14M\). Since \(L_*^2>M/(1+2u)>(49/50)^2M\) and \(|j_1|<\sqrt M/100\), (5) would imply \((49/100-1/100)^2M<(14/90+6M)M\). The reverse inequality holds throughout this range. Both chains of rational comparisons are in the independent checker.

## Native controls

Interpolation at regular spectral points of LT (2020), (106) and (119), reconstructs both angular rows and the exterior time measures. At seven rods the selector determinants and tail costs pass at negative, zero and positive horizon projection. The eight-rod three-plus-two test has positive ordinary time masses on both sides. The four-plus-one test has two positive intervening left time masses, selector determinant between \(0.0006980603\) and \(0.0006980604\), and tail Cauchy slack between \(0.00796008\) and \(0.00796009\). The omitted lower-horizon reverse angular cost lies between \(0.0866633\) and \(0.0866634\). Independent sign changes of the first physical spin and both spins together preserve these quantities and realize all sign combinations of \(z,\tau\). In the exact diagonal ten-rod control the left angular tail equals \(17861480/9710613\), and both time masses vanish. The singly and doubly spinning balanced four-rod controls have only one ordinary junction. The reflected singly spinning ring and the balanced nonprimitive \(22/91\) witness both have \(E_R=0\). The latter has squared internal determinant \((22/91)^4\). [Original-matrix and rational checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_small_mass_floor_review.py) · [Signed primitive split Lean control](../lean/VacuumBlackHoles/SplitRingWitness.lean) · [Balanced two-spin control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean) · [Real-frame control](../lean/VacuumBlackHoles/RingRealFrameWitness.lean)

The stronger threshold was independently checked in the [positive-span review](ring-split-uniform-span-review.md).
