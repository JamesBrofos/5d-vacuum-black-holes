# Three same-side corners at slopes 2, 1, 0 with vanishing second angular momentum

**Exact original-matrix argument, independently reviewed.** In the six-rod order \(L,H,A,D,E,R\), take axial vectors \((0,1),(2,1),(1,1),(0,1),(1,0)\) in order, omitting the horizon. Assume the positive lengths, endpoint gauges, spectral symmetry and strict endpoint residue signs of the general solution. If \(j_2=0\), the three axis–axis corners cannot all balance. This excludes the entire singly spinning slice of this six-rod lens family, including all positive length ratios. The rod and residue conventions are those of (106), (119), (143)–(147) and (203)–(204) of the 2020 paper, and (19)–(20) of the 2021 paper. [General solution](https://arxiv.org/abs/2008.12761) · [Lens conventions](https://arxiv.org/abs/2012.00381) · [Exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/six_rod_singly_spinning.py)

Write \(h=\lambda_H,d=\lambda_A,D=\lambda_D,e=\lambda_E,s=d+D,S=s+e\) and \(X=h+d,Y=h+s,Z=h+S\). Let \(p=-2r_A^+,r=-2r_D^+,u=-2r_E^+\). Under the three balances these equal the corresponding lower doubled residues of \(D,E,R\). The corner products and the terminal time and spatial inequalities give
\[
 p^2=1+1/d,\qquad r^2=1+1/s,\qquad u^2=1+1/S,\qquad
 \frac{Y}{Z}<\frac{u-1}{r},\qquad 0<z:=f_1^E/e<1 .                 \tag{1}
\]
In particular \(p>r>u>1\). The three last axis rows \(D,E,R\) have, after removing their \(Y,Z\) residues, the matrix
\[
 A_0=\begin{pmatrix}r+u(1-z)^2&u(1-z)-1&1\\u(1-z)-1&u-1-r&rz\\1&rz&1-u-rz^2\end{pmatrix}.
\]
It sums the three residues at \(0,h,X\). These facts use both of the outer balances. [Corner products](six-rod-corner-products.md) · [Terminal time bound and spatial rows](six-rod-terminal-zero.md)

## The upper and lower columns at the earlier corner

Set \(x=f_1^A,w=1+f_1^D/D\) and
\[
 k=\frac{D-(D+ez)w}{D+e},\qquad \eta=1-w-k=\frac{e[1-(1-z)w]}{D+e}.
\]
At \(X\) the lower D column is the third adapted unit vector. Transport to E using \(X_E^{-1}X_D\). Its two spatial entries become \((-D(w-1),w)\). In the E frame the R axis is \((-1/(X-Z),ez/(X-Z))\), giving its projection \(k\). Thus the \(X\) residue in the three last axis rows is \(pcc^T\), where \(c=(1,w,k)^T\). It follows that
\[
                          \det M=0,\qquad M=A_0-pcc^T.             \tag{2}
\]
Indeed \(M=C_0+C_h\), a sum of two matrices of rank at most one. This uses the first balance to identify the lower D magnitude with \(p\).

There is a second way to use the same corner. For a finite axis \(i\) of length \(d_i\), slope \(m_i\) and upper spatial jump \(x_i\), its canonical spatial transfer is \(T_i(y)=I+c_i l_i/(y-Y_i)\), with \(c_i=(-x_i,d_i+m_i x_i)^T, l_i=(m_i,1)\). Let \(q_i=-2r_i^+\) at its upper end and \(U_i\) be the full upper column transported to L. Since \(j_2=0\), the L axial row through \(X_L^{-1}T_H\) is the final spatial covector \(l=(0,1)\) divided by \(y\). Thus \(Y_i(U_i)_L=l(\prod_{j<i}T_j(Y_i))c_i\). On the other hand the original left matrix is \(-QC_0\) by symmetry. Its residue at \(Y_i\) is both \(-q_i U_iU_i^T\) and the prefix column times the signed suffix row. The third canonical column of \(X_R\) equals \(-e_3\), giving
\[
                   q_i(U_i)_L=l_i\Big(\prod_{j>i}T_j(Y_i)\Big)l^T . 
\]
The transported full column is nonzero since its native last component is one and the prefix is nonsingular. The three right-hand sides are \(-k,z,1\). Direct multiplication of the prefixes therefore yields
\[
 \frac p X(d+2x)=-k,\qquad Dw-\frac Xp k(2-w)=\frac Yr z,
\]
\[
 \frac Zu=e+(1-z)Dw-\frac Xp k\frac{e(1-2z)+(1-z)D(2-w)}{D+e}.
\]
Eliminating \(Dw\) gives the terminal equation
\[
                       \frac Zu=e+\frac Yr z(1-z)+\frac Xp k\eta .\tag{3}
\]
The \(1/y\) coefficient of the L axial self-pairing is \(-1\). The upper horizon column projects to \(-j_2/h=0\), the left pole contributes \(-\ell\) with \(\ell=-2r_L^+>0\), and the three remaining signed squares are determined by the suffix calculations. Therefore
\[
                       \ell+\frac{k^2}{p}+\frac{z^2}{r}+\frac1u=1. \tag{4}
\]

## The determinant has the opposite sign

From \(s/S<Y/Z<(u-1)/r\) and \(s/S=(u^2-1)/(r^2-1)\), one gets \(r-u>1+1/r\). Also \(e-Z/u>Y(r/u-1)>0\). Equation (3) gives \((-k)\eta>0\). The two zeros in \(w\) of \(-k\) and \(eta\) are respectively \(D/(D+ez)<1\) and \(1/(1-z)>1\). The positive product places \(w\) strictly between them. In particular \(v=-k>0\) and \(0<\eta<1\). Now (3) gives
\[
 v>v\eta>\frac {pY}{X}\left(\frac ru-1\right)>\frac pu(r-u)>1.
\]
Equation (4) yields \(v^2<p(1-1/u)\), hence \(p(r-u)^2<u(u-1)\). In particular \(u>2\), since \(p>u\) and \(r-u>1\).

The determinant in (2) has an integer polynomial with positive coefficients in six strictly positive variables. Define
\[
 U=u-2,\quad R_0=r-u-1,\quad P=p-r,\quad V=v-1,\quad
 T=zw-v= D\eta/e,\quad B=w(1-z).
\]
Thus \(u=2+U,r=u+1+R_0,p=r+P,v=1+V,w=v+T+B,wz=v+T\). The upper entries of \(\operatorname{diag}(w,1,w)M\operatorname{diag}(w,1,w)\) are
\[
 \begin{array}{lll}
 a=(r-p)w^2+uB^2, & b=uB-w-pw^2, & c'=w^2(1+pv),\\
 &d'=u-1-r-pw^2, & f=r(v+T)+pw^2v,\\
 &&g=(1-u)w^2-r(v+T)^2-pw^2v^2.
 \end{array}
\]
Expanding \(a d'g+2bc'f-a f^2-d'(c')^2-g b^2\) over \(\mathbb Z[U,R_0,P,V,T,B]\) gives 1,160 nonzero coefficients, all positive, with minimum 1. The checker computes this finite integer identity directly and reconstructs every scaled entry independently from (2). Thus \(w^4\det M>0\), contradicting (2). [Polynomial certificate](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/six_rod_singly_spinning.py)

The strict rational example in the earlier terminal-zero relaxation has \(r=10,u=3,p>r\). It violates \(p(r-u)^2<u(u-1)\) for every choice of \(w\). A signed on-shell algebraic example with these rod vectors, all four lengths one, and both spins zero has all three gaps positive. Its endpoint signs and original matrix equations are independently checked by rational Sturm counts. With both earlier axes removed, the winding-zero balanced four-rod ring has \(u=4/3\) and \(\ell+1/u=1\). Its single finite axis gives no three-pole determinant (2). In the [six-rod search](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/six_rod_exceptional_search.py) all 331 signed rows with \(j_2=0\) or \(|j_2|<10^{-12}\) obey the three upper-column equations to absolute error below \(1.3\times10^{-10}\). None of the 3,245 signed rows balances all three corners numerically. [Signed six-rod witness and ring control](six-rod-terminal-zero.md)

An independent rational example at exactly these slopes has \(h=1\), lengths \((1/9,10/189,95/189)\) and upper spatial jumps \((-1/18,-5/189,10/189)\). Both momenta, both angular velocities and all time jumps vanish. The ten physical residues in endpoint order are \( -15/44,-1/2,1/2,31/3,-5/2,1,-44/19,95/124,-19/12,15/38\). Direct inversion of the individual transitions verifies the six open determinant signs and both exterior axes. Cauchy–Binet expansion in integer polynomials independently reproduces the 1,160 positive coefficients. [Independent verification](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/six_rod_signed_control.py) · [Signed Lean witness](../lean/VacuumBlackHoles/SixRodPositiveWitness.lean)
