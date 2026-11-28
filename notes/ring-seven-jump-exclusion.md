# Seven-rod returning rings and the sign of the second angular jump

Consider a primitive seven-rod ring with all four finite axes on the same side. Give the axes the order \(L,H,A=L,C,D=(1,1),E=L,R\) by the [terminal winding restriction](ring-interior-one-side.md), reflection and choice of signs. The earlier unimodular junctions force \(C=L+cD\) for \(c=\pm1\) up to choice of generator. Indeed \(|C_R|=|\det(C,D)|=1\), and we may orient \(C\) so \(C_L-C_R=1\). Use complements \(R,L,L,R\), lengths \(d,a,b,e\) and scaled jumps \(u=f_1^C/a,\ t=f_1^D/b,\ z=f_1^E/e\). In these oriented charts full balance is impossible on the following sectors:

- \(c=-1,\ u\le0\), at every \(t\).
- \(c=1,\ -1/2\le u\le0\), at every \(t\).

These exclusions concern original signed data, for two arbitrary spins and strict positive lengths. The special role of the sign of \(u\) depends on the explicitly stated direction and complement.

Put \(x=d+a,\ s=x+b,\ S=s+e,\ X=h+x,\ Y=h+s,\ Z=h+S\), and \(p=\sqrt{P(x)},r=\sqrt{P(s)},q=\sqrt{P(S)}\). Write \(t_e,m,G,M\) as in the [full returning kernel](ring-returning-global-kernel.md). The spatial transfer along \(C,D,E\) gives
\[
 t_e=\frac{bt+au(c-t)}{a+b},\qquad a_0=\frac{e-b(1-z)t}{b+e},\qquad
 m=\frac{(b+e-au)a_0-acu(1-z)}{a+b+e}.
\]
The induced earlier mixed moment and prefix term are therefore
\[
 M=\frac{e}{a+b+e}\left[d(1+(1-z)t_e)-\frac{Sau}{b+e}(1+(1-z)t)\right],\qquad
 G=a[1+(1+c)u]+b(1+t)+xp t^2+dE_1^2 .                              \tag{1}
\]
Here \(E_1^2\) is the nonnegative lower square on the last finite axis at \(h+d\). At \(X\) this square is \(p t^2\). These expressions follow either by multiplying the three spatial transfer factors or by projecting the dependent row at each node. [Symbolic factorization and interval checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_seven_prefix_exclusion.py)

The triple of rows \(C,D,E\) has affine kernel \(V(y)=(y-X,bt-c(y-X),Y-y)\). With \(H_{<X}\) the sum of residues strictly below \(X\), set \(\Phi(i,j)=V(i)^TH_{<X}V(j)\). At \(0\) the square has negative sign; the contribution at \(h\) vanishes when \(i=h\); the earlier ordinary pole \(h+d\) has a positive square multiplied by \((h-(h+d))(Y-(h+d))<0\). Thus \(\Phi(h,Y)\le0\). Subtraction of the three later ordinary residues from the coefficient at infinity gives
\[
 \Phi(h,Y)=-b^2(1+2t)-x b p[1-(t-c)^2]+q S e(1-a_0)^2 .                \tag{2}
\]
At infinity the two generator readings on \(V(y)\) are \(bt\) and \(b(1+t)\), independent of \(c\). At \(X\) the upper derivative reading is one and the lower reading is \(t-c\). The \(Y\) term vanishes; at \(Z\) the upper derivative reads \(a_0-1\). This proves (2), with individual outgoing and incoming pivots replacing the common \(p\) off balance.

For \(t\le-1\), (2) requires \(1-(t-c)^2>0\) and \(xp\ge b(-1-2t)\). Thus \(b(1+t)+xp t^2>0\) since \(1-v+(2v-1)v^2\ge1\) for \(v=-t\ge1\). The same expression is positive directly for \(t>-1\). In particular \(t>-2\) on both windings: for \(c=1\) even \(t\le-1\) is impossible, and for \(c=-1\) the positive denominator forces \(t>-2\). Hence \(1+(1-z)t>0\) since \(1/2<z<1\). Also \(1+(1-z)t_e>0\) because \(|t_e|<1/\sqrt2\). If \(u\le0\), (1) gives \(M>0\). For either of the stated sign sectors the first term of \(G\) is nonnegative. Hence \(G>0\) and \(G+qM>0\). The two prefix sign conditions contradict full balance by the [horizon bound](ring-returning-global-kernel.md). Balanced four-rod rings have neither of the two intervening axes. Signed rotating seven-rod interval controls on both windings satisfy the projection identities, the local contraction and all open-rod sign conditions.
