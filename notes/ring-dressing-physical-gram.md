# The balanced three-soliton dressing gives the physical Pomeransky–Sen'kov Gram

**Exact computation and hand proof.** Let \(G_{\rm raw}=\Psi_{\rm CHT}(0)\) be the three-soliton Gram in the original Chen–Hong–Teo (CHT) Killing basis. Write \(A\) for their rotation (2.12) and \(J=\operatorname{diag}(-1,1,1)\) for their optional time reversal. Throughout the open exterior of every balanced ring with \(0\leq\nu<\mu<1\) and \(\varkappa>0\), all six entries satisfy
\[
       J A^T G_{\rm raw} A J = G_{\rm PS}.
\]
The right side is the original Pomeransky–Sen'kov (PS) metric (1)–(3) in mostly-plus signature, with \((\lambda_{\rm PS},\nu_{\rm PS},k_{\rm PS})=(\mu+\nu,\mu\nu,\varkappa)\). The positions of the angular coordinates are \((\psi,\phi)_{\rm CHT}=(\phi,\psi)_{\rm PS}\). The raw dressing matrix \(\Gamma\) is nonsingular everywhere in this open exterior. At \(\nu=\mu\) the rotated Gram has the finite extremal PS limit at every open exterior point. All three added poles coalesce there: z₁=z₂=z₃=0 while z₄=κ². [CHT §2, (4.6) and Appendix B.1](https://arxiv.org/pdf/1108.1849) · [PS (1)–(3)](https://arxiv.org/html/hep-th/0612005) · [Exact calculation](../scripts/check_ring_dressing_gram.py)

## Rational chart for the raw dressing

Set
\[
 \ell=\frac{1+\mu}{1-\mu},\qquad
 r=\frac{(1-\mu)(1+\nu)}{(1+\mu)(1-\nu)},\qquad
 w=\sqrt{\frac{\nu}{\mu}}\frac{1+\mu}{1+\nu},\qquad
 u=\frac{1-x}{\ell(1+x)},\qquad v=\frac{1-y}{\ell(1+y)}.
\]
Here \(0<r<1,\ 0\leq w<1,\ u>0,\ v<-1\). The orbit inequalities are precisely \(-1<x<1,\ -1/\mu<y<-1\). Choose the scale \(\varkappa^2=r(1+r)^2/4\). Inserting the balance condition \(\lambda_{\rm CHT}=2\mu/(1+\mu^2)\) in (2.17)–(2.18) gives \(\alpha=1\) and \(\beta=\nu(1-\mu^2)/[\mu(1-\nu^2)]\). Equations (2.6), (2.10)–(2.11) now give
\[
 C_1=1,\qquad C_2=w,\qquad C_3=r^2 w,\qquad
 z_1=z_4-\frac{(z_4-z_2)^2}{z_4-z_3}.
\]
The last formula gives the continuous value at \(\nu=0\), where (2.11) before cancellation reads \(0/0\). The script checks these identities and the entries of (2.12) against the source formulas. [CHT (2.6)–(2.18)](https://arxiv.org/pdf/1108.1849#page=6)

Put \(t=\rho^2\), \(p_i=z_i-z+\sqrt{(z_i-z)^2+t}\), \(h=(u-v)^2/(1+r)\), and \((a,b,c,d)=h(p_1,p_2,p_3,p_4)\), \(e=ht/p_4\). Substitution in CHT (2.14)–(2.16) gives
\[
\begin{aligned}
 b&=-ru(1+v)(r+u),& c&=-ru(r+v)(1+u),\\
 d&=-rv(1+u)(r+u),& e&=ru(1+v)(r+v).
\end{aligned}
\]
Write \(T=de=h^2t\). Because \(2(z_4-z_1)=1+r\), the only remaining radical is represented by the monic relation
\[
           a^2=[d-e-(u-v)^2]a+T.
\]
Its positive root gives the physical sheet. Coefficient reduction against this equation checks the identity for both roots. [CHT Weyl coordinate map](https://arxiv.org/pdf/1108.1849#page=7)

## Elimination and independent metric comparison

At zero spectral parameter the diagonal seed \(S\) and a projective choice of the three polarization rows \(M_i\) are
\[
\begin{aligned}
 S &= \operatorname{diag}\!\left(\frac{ac}{de},-\frac{ab}{he},-\frac{bc}{hd}\right),\\
 M &=\begin{pmatrix}
 -(d-a)(b-a)& h(c-a)&0\\
 0&w(e+b)(c-b)&(d-b)(a-b)\\
 -(e+c)(b-c)&0&r^2wh(a-c)
 \end{pmatrix}.
\end{aligned}
\]
For \((q_1,q_2,q_3)=(a,b,c)\), form \(\Gamma_{ij}=(M_i S M_j^T)/(T+q_iq_j)\) and \(N_i=M_iS/q_i\). The scaled pole factors and row multipliers cancel in \(G_{\rm raw}=S-N^T\Gamma^{-1}N\). The checker computes this Schur complement in the order \(a,b,c\), carrying exact integer polynomials for the constant and linear coefficients in \(a\) and their common denominator. **The coefficient of \(a\) in every updated metric entry vanishes at the first pivot** and stays zero at each subsequent pivot. This gives the raw metric as a rational function of \(r,u,v,w\) before any comparison with PS. [CHT seed and three-soliton transformation](https://arxiv.org/pdf/1108.1849#page=5) · [Schur complement implementation](../scripts/check_ring_dressing_gram.py)

Put \(s=\sqrt{\nu/\mu}\) and \(L=\sqrt{(1-w^2)(1-r^2w^2)}=(1-s^2)(1-\mu\nu)/(1-\nu^2)>0\). The rotation admits the polynomial expression
\[
 A J\operatorname{diag}(1,L,L)=
 \begin{pmatrix}
 -1&r(1-r^2)w^2&(1-r^2)w\\
 0&1-rw^2&-(1-r)w\\
 0&-(1-r)w&1-rw^2
 \end{pmatrix}.
\]
The independent metric comes from the existing transcription of PS (1)–(3). Its square roots simplify to \(\sqrt{\nu_{\rm PS}}=\mu s\) and
\[
 \varkappa\sqrt{(1+\nu_{\rm PS})^2-\lambda_{\rm PS}^2}
   =\frac{(1-\mu)(1+\nu)(1-\mu\nu)}{(1+\mu)(1-\nu)} .
\]
After substitution and removal of the factors \(L\) from the angular basis, the six numerator differences are zero polynomials in the independent variables \(\mu,s,x,y\). Setting \(w=0\) in the dressing *before* any elimination and evaluating PS at \(\nu=0\) gives a second set of six identities, with \(\mu,x,y\) still free. At \((\mu,\nu,x,y)=(1/3,1/12,5/6,-5/3)\) the independent spectral-frame implementation gives the same result. With the original time orientation both mixed time-angular entries have the opposite sign. Omitting (2.12) also fails at that point. [Original PS functions](https://arxiv.org/html/hep-th/0612005) · [Metric transcription](../scripts/check_known_exterior_families.py) · [Independent frame evaluation](../scripts/check_bz_frames.py)

## Nonvanishing of the dressing determinant

For fixed \(r,u,v\) the origins and scaled poles are independent of \(w\). At \(w=0\) write \(S=\operatorname{diag}(s_0,s_1,s_2)\) with \(s_0>0,\ s_1,s_2<0\), and \(M_1=(p,q,0),\ M_2=(0,0,j),\ M_3=(k,0,0)\). The open exterior has \(T>0\) and distinct positive ordered poles, so \(q,j,k\ne0\). The isolated entry is \(\Gamma_{22}<0\). The determinant of the block with indices \(1,3\) is
\[
 \frac{s_0 k^2}{(T+a^2)(T+c^2)}
 \left(s_1 q^2-\frac{s_0p^2T(a-c)^2}{(T+ac)^2}\right)<0 .
\]
Hence \(\det\Gamma(0)>0\).

For arbitrary \(w\), direct division of the two independently computed determinants gives
\[
 \frac{\det\Gamma(w)}{\det\Gamma(0)}
 =\frac{P(r,u,v,w^2)}{(r+u)(1+ru)(r+v)^2}.
\]
Substitute \(r=R/(1+R),\ u=U,\ v=-1-Z,\ w^2=W/(1+W)\). Clearing the positive denominators in \(P\) yields exactly 101 monomials, each with a strictly positive integer coefficient, with a nonzero polynomial remaining at \(W=0\). Thus \(\Gamma\) stays invertible even at an ergosurface or a zero of an intermediate Schur pivot. The rational identity holds pointwise on the entire open exterior by continuation. Individual projective row factors used above are nonzero there. [Polynomial sign certificate](../scripts/check_ring_dressing_gram.py)

## Scale and extremal limit

For an arbitrary scale change \(\varkappa\mapsto c_0\varkappa\), \(c_0>0\), the original unscaled \(p_i,z_i,z\) multiply by \(c_0^2\), \(t\) by \(c_0^4\), and \((C_1,C_2,C_3)\) change to \((C_1/c_0,C_2,c_0 C_3)\). With \(D_0=\operatorname{diag}(1,c_0,c_0)\) the seed becomes \(D_0 S D_0\). The original projective rows transform as \(M\mapsto \operatorname{diag}(1/c_0,c_0,1)M D_0^{-1}\). Their row factors cancel and the raw Gram transforms by congruence with \(D_0\). Equation (2.12) sends \(A\mapsto D_0^{-1} A D_0\), while the original PS Gram has the same \(D_0\) congruence. This restores the free scale. Reversing either angular generator acts by the same sign congruence on both sides. [CHT (2.4), (2.10)–(2.13)](https://arxiv.org/pdf/1108.1849#page=5) · [PS (1)–(3)](https://arxiv.org/html/hep-th/0612005)

At the extremal edge \(s=1,\ 0<\mu=\nu<1\), the normalization factor \(L\) vanishes and the two horizon origins and the phantom satisfy z₁=z₂=z₃=0. To take the limit, first cancel the rational expressions for the six *normalized* entries in \(\mu,s,x,y\). On the extremal slice write \(\mu=M/(1+M),\ x=(1-X)/(1+X),\ y=-1-Y/[M(1+Y)]\). These coordinates cover the open exterior for \(M,X,Y>0\). The checker specializes the denominators from both sides **before any slice-specific cancellation**. After positive denominators are cleared, the coefficients in each of the twelve denominator polynomials all have the same strict sign. Thus each rotated entry has an ordinary finite limit at each of these points, equal to the original extremal PS entry. This proves a statement about the Gram limit of the distinct-pole construction. [Extremal denominator checks](../scripts/check_ring_dressing_gram.py)

An independent inversion of the original three-by-three matrix over quadratic number fields checked all six entries and the determinant at four further exact points with freely chosen scale. These include the singly spinning ergosurface \((\mu,\nu,x,y)=(1/2,0,-1/3,-5/4)\), at scale factor 9/5. The original component formulas written with a divisor \(H(y,x)\) are understood by their removable continuation there.

Run <code>.venv/bin/python scripts/check_ring_dressing_gram.py</code> from the repository root.
