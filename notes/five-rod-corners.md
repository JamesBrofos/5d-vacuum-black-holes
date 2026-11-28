# What the two corner residues can measure separately

**Exact computation.** For the five-rod family, the sum of the two residues at each corner contracts a single matrix determined by the other endpoints. On the \(n=3\) moduli equations there is an exact static example with full open-rod determinant signs, \(B_{DE}=0\), and \(3<B_{ER}<4\). Thus a proof by strict positivity of each individual corner gap fails for this nonzero winding. [Matrix system](five-rod-system.md) · [Symbolic corner contraction](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_corners.py) · [Exact algebraic example](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_one_corner.py)

## A local identity

At a corner joining \(a,b\), remove its transition \(P\). Let \(A\) be the product of the preceding transitions, \(B\) the product of the following transitions, and \(M=-A^{-1}C_0B^T\), evaluated at that corner. Put \(u=e_3^TL_a^{-1}\), \(v=e_3^TL_b^{-1}\) and \(c_i=L_i(b_0^i,b_1^i,1)^T\) with the corner-side potentials. The matrices whose residues are taken are \(MP^T\) on the left and \(P^{-1}M\) on the right, before adapting their frames. The rank-one pole in the [system note](five-rod-system.md) gives
\[
 2B_{ab}=uMu^T+vMv^T-(u c_b+v c_a)uMv^T.
\]
The coefficient of the last term is \(2-f_1^D\) at \(DE\), and \(n-1+f_1^R+f_1^E\) at \(ER\). The symbolic check treats all nine entries of \(M\) as independent. The formula collects both residues around the same endpoint. The quadratic contractions involve the remaining rods, and the four-rod sign argument based on a single factor \(F\) does not give a sign for each one here.

## An exactly vanishing inner corner

Take \(n=3\), \(\lambda_H=1\), \(\lambda_E=1/8\), \(j_i=\omega_i=f_0^D=f_0^E=0\). Define \(T=8f_1^E\) as the unique root in \((112/1000,120/1000)\) of
\[
 225T^8+1140T^7+2124T^6+2196T^5+454T^4-4T^3-52T^2-4T+1=0.
\]
Use
\[
 f_1^D=-\frac{21T^4+38T^3+44T^2+2T-1}{48T^2(T-2)},\qquad
 \lambda_D=\frac{15T^4+30T^3+42T^2+2T-1}{16T^2(T-2)}.
\]
The script obtains the irreducible octic by eliminating \(f_1^D\) and \(\lambda_D\) from the static gauges and \(B_{DE}=0\). It then substitutes the displayed formulas into all twelve matrix symmetry coefficients, all six lower gauges and \(B_{DE}\), checking equality in the quotient number field. Rational root isolation and interval evaluation show \(\lambda_D>0\), all eight required strict residue signs, and \(3<B_{ER}<4\). For orientation, \((\lambda_D,f_1^D,f_1^E,B_{ER})\) is approximately \((0.507510,-0.136290,0.0140963,3.20078)\). The second corner therefore violates balance. [Exact computation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_one_corner.py)

To test every open rod, write \(U_i(y)=\tilde F_{i,33}(y)\) as a sum of four simple fractions in \(y=2k\). The rational function is \(O(1/y)\). Indeed, for a finite rod the two factors external to the spectral product for this adapted diagonal have last rows proportional to \(1/(y-Z_{i-1})\) and \(1/(y-Z_i)\). In the remaining product, the term of order \(y^2\) from \(X_L C_0 X_R^T\) vanishes because the two exterior axial covectors are orthogonal for \(C_0\). The three finite-rod transfers and their inverses have leading term \(I\). For an exterior rod the same decay follows from its asymptotics, or from its exterior row and the same exterior axial orthogonality. Consequently multiplying \(U_i\) by the common denominator gives a polynomial of degree at most three. On each bounded interval map its endpoints affinely to 0 and 1. For the exterior rods put \(y=Z_1-s/(1-s)\) or \(y=Z_4+s/(1-s)\) and clear the positive powers of \(1-s\). Incorporate the fixed sign of the denominator and the reversed horizon sign. Each of the four Bernstein coefficients of each resulting cubic is strictly positive, checked by rational interval arithmetic on the isolated root. Positivity on \(0<s<1\) proves the determinant sign throughout all five open rods, including the two half-lines.

At the balanced \(n=0\) four-rod ring, the surviving corner has zero gap by the exact reduction in the system note. A separate positive-length rotating sample with the *outer* corner balanced appears in the [numerical search](five-rod-search.md).

## A joint identity when \(n=1\) and \(j_2=0\)

**Exact computation.** Set \(h=\lambda_H\), \(d=\lambda_D\), \(e=\lambda_E\), \(X=d+f_1^D\), \(t=f_1^E\) and \(K=j_1(f_0^D+f_0^E-h\omega_2)\). The dependence of both gaps on the time Ernst potentials and \(\omega_2\) is affine through \(K\). Its coefficients in \(B_{DE}, B_{ER}\) are respectively \(-(X+t)/[2de(d+h)]\) and \(X/[2e(d+e)(d+e+h)]\). Eliminating \(K\) gives the identity
\[
  2de(d+h)X B_{DE}+2e(d+e)(d+e+h)(X+t)B_{ER}=N,
\]
where
\[
\begin{aligned}
 N={}&X(X+t)\big[(d+2e+1)t-e(4d+2e+2h+1)\big]\\
 &+eX\big[(d+h)(3d+h)+e(3d+2h)\big]\\
 &+t\big[(d+e)(d+h)(d+2e+h)-e^2\big].
\end{aligned}
\]
The identity holds before imposing matrix symmetry and does not divide by \(X\). Thus on \(B_{ER}=0\), if \(X>0\), the sign of \(B_{DE}\) is exactly the sign of \(N\). The [certified rotating point](five-rod-rotating-corner.md) lies on this locus and has \(N>0\). [Symbolic identity and exact tests](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_conditional.py)

The full rod determinant signs alone cannot prove \(N>0\) on that locus. For an exact test take \(d=e=j_1=1\), \(j_2=0\), \((\omega_1,\omega_2)=(1/4,-1/4)\), \(f^D=(-3/4,1/2)\), \(f^E=(109/24,1/4)\). Here \(h=3/4\), \(X=3/2\), \(t=1/4\), and \(B_{ER}=0\) while \(B_{DE}=-1/84\). All eight endpoint signs hold. On each of the five open rods an exact Sturm count excludes zeros of the signed numerator of degree at most three, which is positive at an interior test point. The first skew residue of \(C_0Q\) is \(1455/154\), so these data fail the matrix equations. Any global conditional sign argument needs further information from those equations. [Exact counterexample to the sign-only implication](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_conditional.py)
