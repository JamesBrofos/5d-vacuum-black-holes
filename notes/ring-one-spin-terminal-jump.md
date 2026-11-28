# The last time jump excludes all singly spinning bubble rings

Assume the native signed symmetric system and the geometric angular lattice: each generator is primitive in the fixed lattice and the absolute determinant at each ordinary corner is one. Consider a one-sided diagram with normalized exterior generators \(R=(1,0),L=(0,1)\), no finite axes on the left, and \(j_2=0\). Suppose at least two finite axes lie on the right. The last two ordinary corners cannot both balance, at any horizon index. Consequently, at any rod count, a fully balanced admissible diagram with a vanishing component of the angular momentum has no extra axes on its ring. In the analytic regular class of the [published exterior inputs](sphere-classification.md), its exterior is Myers–Perry or Pomeransky–Sen’kov. The spacetime need not admit a spin structure. All lengths are positive. This result leaves two nonzero angular momenta open.

## The last time jump from the native transfer

The two terminal balances force the final primitive generator to be \(E=L\), after choosing its sign. Take its angular complement \(R\). Write \(s\) for the sum of all preceding finite axis lengths, \(e>0\) for the last, \(S=s+e\), \(Y=h+s\), \(Z=h+S\), \(z=f_1^E/e\). The positive signed data give \(h\le1\). The first-pole time skew gives \(j_2=h\ell f_0^L\) with \(\ell=-2r_L^+>0\), so \(f_0^L=0\). Write \(j=j_1\), \(\omega=(\omega_1,\omega_2)\), \(t=y+1-h\).

After the horizon, collect the finite axial transfers and the right exterior block into
\[
   P(y)=\begin{pmatrix}-1&\pi(y)\\0&K(y)\end{pmatrix}.
\]
Every finite axis contributes a factor
\[
  \begin{pmatrix}1&-f_i v_i/(y-x_i)\\0&U_i(y)\end{pmatrix},\qquad
  U_i(y)=I+c_i v_i/(y-x_i),
\]
where \(x_i=h+s_i\) is its upper end, \(s_i\) its cumulative finite length, \(v_i\) its angular generator as a row, \(f_i=f_0^{A_i}\), and \(c_i\) the spatial part of its native upper jump column. The determinant of \(U_i\) is \((y-x_{i-1})/(y-x_i)\), with \(x_0=h\). The terminal exterior block has top row \((-1,f_0^R,0)\) and angular block \(K_R=\left(\begin{smallmatrix}y-Z&0\\f_1^R&-1\end{smallmatrix}\right)\).

Since \(j_2=f_0^L=0\), multiplying the original left block, the horizon transfer \(I+(1,-j,0)^T(1,\omega)/(y-h)\), and \(P\) shows that the two time/angular symmetry entries of \(C_0Q\) are exactly
\[
                   t\pi+\omega K=(-j,0).                         \tag{1}
\]
This uses only spectral symmetry; the remaining angular equation can impose further conditions. Induct along the chain. Before axis \(i\), let the current row in place of \(\omega\) in (1) be \(w\). Removing its block replaces this by
\[
              w+\frac{w c_i-t f_i}{y-x_i}v_i
\]
multiplying the remaining angular product. That product is regular at \(x_i\). Its left kernel is exactly the line spanned by \(v_{i+1}\) if another axis follows: the next factor is \(I-c_{i+1}v_{i+1}/\lambda_{i+1}\), all later factors are invertible there. For the last rod the left kernel of \(K_R(Z)\) is \(R\). At a smooth ordinary corner the two generators are linearly independent, so the residue in (1) forces \(w c_i=(1+s_i)f_i\). The updated row is therefore the constant \(w-f_i v_i\).

After the last removal the row is \(w_*\). In (1) read the two components of \(t(f_0^R,0)+w_*K_R=(-j,0)\). They give
\[
   w_*=(\alpha,0),\qquad \alpha=-f_0^R=\frac{j}{1+S}.            \tag{2}
\]
Just before removing E the row is \(w_*+f_E L=(\alpha,f_E)\). In its canonical frame \(c_E=e(-z,1)^T\). The preceding residue rule yields the exact last-jump identity
\[
                    (1+s) f_E=-e z\alpha .                        \tag{3}
\]
It holds for arbitrary preceding rods and arbitrarily large intermediate jumps. No division by either spin or by \(1-h\) occurs.

## Incompatibility of the two balance conditions

Write \(r=\sqrt{1+1/s}\), \(q=\sqrt{1+1/S}\) for the common doubled magnitudes at \(Y,Z\). The [signed terminal time estimate](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/six-rod-terminal-zero.md) and the [angular contraction at the penultimate pole](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-interior-one-side.md) give
\[
 V=1-\alpha^2\ge\frac{h+S}{1+S},\qquad
 f_E^2\ge V\left(\frac1{q-1}-\frac1r\right),\qquad |z|\le1.          \tag{4}
\]
These results were independently reviewed and depend only on the final two balances and positive signed residues earlier in the chain. For the weak angular bound alone, the contraction of the three rows of the last three axes at arguments zero and \(Y\) is nonpositive. Its native value is \(e(e-Zq)(1-z^2)\), with negative coefficient. This directly gives \(z^2\le1\), including equality. The time bound also gives \(\alpha^2<1/(1+S)\). Put
\[
    x=\sqrt{\frac{s}{1+s}}=1/r,\qquad
    y=\sqrt{\frac{S}{1+S}}=1/q,\qquad 0<x<y<1 .
\]
From (3), \(e/(1+s)=(y^2-x^2)/(1-y^2)\), and (4), we obtain the incompatible requirements
\[
      y^2\left(\frac{y}{1-y}-x\right)
           \le f_E^2 \le \frac{(y^2-x^2)^2}{1-y^2}.              \tag{5}
\]
Indeed with \(b=x/y\in(0,1)\) strict separation of the endpoints of (5) is equivalent to
\[
          y(1-b^2)^2 < (1+y)(1-b+yb).
\]
Since \((1-b)(1+b)^2=(1-b^2)(1+b)<2\) and \(2y<1+y\), the left side is strictly less than \((1+y)(1-b)\). This proves the claimed obstruction at every positive horizon length.

If \(j_2=0\) and a finite axis is instead on the left, its exterior corner cannot balance by the [exterior spin estimate](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/general-exterior-spin.md). Reversing the order and swapping the asymptotic circles handles \(j_1=0\). The single finite axis is fixed by the primitive index-zero diagram and LT §5.6 identifies the regular ring. The positive-index cases use the previously established sphere and lens results. [One-axis identification](one-axis-ring.md) · [Sphere hypotheses](sphere-classification.md)

## Controls and verification

The [native checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_one_spin_terminal_jump.py) reproduces the two time symmetry entries before angular symmetry is imposed, then checks the removal steps on signed rotating six- and eight-rod controls, mixed finite frames, the singly spinning balanced four-rod ring and its two-spin counterpart at all four sign choices. On the actual returning six-rod winding a separate interval contraction at \(h=10^{-6},j_2=0\) certifies spectral symmetry, all endpoint and open-rod signs, and a nonzero final time jump between −0.000028 and −0.000027. The three relative gaps are approximately (−0.88242, 0.99998, −0.99857). The four-rod ring has a single ordinary corner, so the comparison needs a genuinely additional axis.

**Status.** Independently reviewed hand proof, exact native checks, and an interval-certified rotating control. For one vanishing asymptotic momentum the regular ring belongs to the singly spinning Emparan–Reall subfamily. For both momenta zero the spherical case is Schwarzschild–Tangherlini.

**Lean.** The [strict scalar separation](../lean/VacuumBlackHoles/RingSingleSpinSeparation.lean) proves the incompatibility of the two native jump bounds at any positive lengths. The hypotheses of this scalar lemma are supplied by the preceding matrix argument. Its axiom report contains only the standard three axioms.
