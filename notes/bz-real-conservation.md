# Conserved pairing from the real BZ differential equations

**Hand proof.** At fixed real \(k\) let \(u=k-z+\sqrt{(k-z)^2+\rho^2}\) and \(v=z-k+\sqrt{(k-z)^2+\rho^2}\). Use the positive quadrant, with \(t=uv\), \(z=k+(v-u)/2\). Take a differentiable symmetric invertible Gram \(g(t,z)\), and let \(T=g_t\), \(Z=g_z\) denote its symmetric partial derivatives in the independent variables \((t,z)\). Suppose the two matrices \(Y_L,Y_R\) solve the two fixed-real-root linear systems. In characteristic coordinates their matrix velocities as left multipliers are
\[
 L_u=vTg^{-1},\quad R_u=-Zg^{-1}/2,\qquad
 L_v=Zg^{-1}/2,\quad R_v=uTg^{-1}.
\]
The physical derivatives in these coordinates are \(g_u=vT-Z/2\), \(g_v=uT+Z/2\). Thus \(g_j=L_jg+gR_j^T\) for each coordinate \(j\); the order of factors uses symmetry and both inverse identities. [LT (61)–(74), pp. 17–18](https://arxiv.org/pdf/2008.12761v2#page=17) · [Real transports and normalization](direct-rod-identities.md)

Along a differentiable coordinate segment, suppose \(g'=Lg+gR^T\), \(Y_L'=L Y_L\), \(Y_R'=R Y_R\). The nonsingular matrix inverse has derivative \(-g^{-1}g'g^{-1}\), so
\[
 {d\over ds}(Y_R^T g^{-1}Y_L)
 =Y_R^T(R^Tg^{-1}-g^{-1}(Lg+gR^T)g^{-1}+g^{-1}L)Y_L=0.
\]
Each coordinate slice is the interval \((0,\infty)\). Apply the mean value theorem to each scalar matrix entry on both slices joining two quadrant points. Their pairings agree at arbitrary points, given the four transport equations and the physical derivatives. In particular, if along \(u=v=R\to\infty\) the pairing tends to \(C\), its value is exactly \(C\) everywhere, including the positive diagonal tending to the rod. The limits in the existing Lean singular-inverse result can then yield the actual native product from the differential equations and an infinity limit, in place of assuming the conserved pairing. The vacuum equation is used to construct simultaneous solutions of the four equations; once supplied, cancellation uses only these first derivatives. [Singular inverse and native conclusion](real-rod-pairing-limit.md)

**Exact controls.** In flat space centered at \(k\), take \(g=\operatorname{diag}(-1,u,v)\) and
\[
 Y_L=\operatorname{diag}(-1,-u/(u+v),u+v),\qquad
 Y_R=\operatorname{diag}(-1,-(u+v),-v/(u+v)).
\]
The four equations hold and their pointwise pairing is \(\operatorname{diag}(-1,1,-1)\). Constant right gauges \(E_L,E_R\) preserve the equations and give the distinct constant \(E_R^T C E_L\); in particular doubling the left frame gives \(2C\). Thus constancy alone cannot specify the infinity normalization. As a differential sign control, set \(g(s)=e^{2s}I, Y_L=Y_R=e^s I\), \(L=R=I\). The compatible pairing is \(I\). Retaining the same metric and changing the sign of the right velocity by taking \(Y_R=e^{-s}I\) gives \(e^{-2s}I\), which varies. A rank failure also matters: at a singular Gram point the displayed inverse derivative identity has no justification. [Exact flat characteristic controls](../scripts/check_real_rod_transport.py)
