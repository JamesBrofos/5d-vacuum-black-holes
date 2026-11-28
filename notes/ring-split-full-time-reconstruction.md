# Recovering the full rod diagram from its two exterior time measures

**Independently reviewed hand proof with exact and interval controls.** Fix the ordered positive rod lengths, the horizon position, both native exterior time measures, and one doubled exterior pivot at the leftmost ordinary corner. Assume the normalized signed single-horizon system, both exterior spins nonzero, a finite axis list on each side, strictly positive weights at every ordinary and both horizon-adjacent exterior time poles, and ordinary primitive unimodularity in the fixed asymptotic lattice. There are only finitely many possible complete native exterior transfers, horizon angular velocities, primitive rod lines and jump columns. The direction of each primitive axis may be reversed and its complementary integral vector chosen independently as in the general rod system. The assertion concerns physical axis lines and transfer columns, before choosing these frame representatives. The angles, winding integers and even the diagram on each side need not be prescribed.

The [time-node theorem](ring-exterior-time-nodes.md) recovers finitely many possibilities for the two exterior mixed time–axis functions. The proof below reconstructs the rest of the transfer and then each interior generator from each admissible choice. In particular, when the two mixed numerators are coprime, the extra angular reconstruction has at most one answer.

## The remaining spatial data

Use the physical \((t,R,L)\) order and \(C_0=\operatorname{diag}(-1,1,-1)\), so the left exterior form and transfer are
\[
 F=\begin{pmatrix}P&a&u\\a&B&c\\u&c&A\end{pmatrix},
 \qquad Q=-F C_0 .
\]
The time measures prescribe \(P=Q_{00}, S=(Q^{-1})_{00}\). Write \(r=(Q^{-1})_{10}\), \(b=(Q^{-1})_{20}\). Thus \(u=Q_{20}\) and \(r\) are the exterior mixed readings fixed at this stage. Direct cofactor expansion, using \(\det Q=1\), gives
\[
 ar-ub=PS-1,\qquad r=cu-Aa,\qquad S=c^2-AB,\qquad
 A=(S u^2-r^2)/(PS-1).
\]
Here \(u,r,A\) are nonzero rational functions by their asymptotics. Let \(D_L,D_R\) be the monic native time denominators, which share the two horizon endpoints. Put \(U=D_L u, V=D_R r\). The finite-node theorem shows that their greatest common divisor divides the numerator \(D_L D_R(PS-1)\), all of whose zeros are simple physical-interval time nodes and none of which lies at a physical junction. The time-column support gives polynomials \(D_L a,D_R b\).

Suppose two completions have the same \(u,r\). Their differences obey
\[
 a'-a=u k,\quad b'-b=r k,\quad c'-c=A k,\quad B'-B=(c'+c)k
\]
for a rational function \(k\). From the first two equalities \(Uk,Vk\) are polynomial, so every finite pole of \(k\) is a common zero of \(U,V\). At such a zero \(s\) we have \(A(s)=0\), since the numerator of the displayed formula for \(A\) vanishes at least twice and \(PS-1\) only once. The physical exterior matrix is regular there. Therefore \(c(s)=\pm\sqrt{S(s)}\ne0\). Fix one sign at every common zero. For completions with these same signs, \(c'+c\ne0\) at these nodes. Regularity of \(B'-B\) then makes \(k\) regular at every one of them.

Finally \(c=O(y^{-2})\). Indeed the second row of the upper left exterior inverse is \((0,-1,f^L_1/y)\), the last column of the exterior right block is \(-e_L\), and the collected finite transfer product is \(I+K/y+O(y^{-2})\). Hence the coefficient of \(1/y\) in \(c=Q_{12}\) is \(K_{12}-f^L_1=0\) by the exterior normalization (LT 2020 (214)). The nonzero leading term of \(A\) is \(-1/y\). Thus \(k=(c'-c)/A\to0\). The polynomial \(k\) must vanish, proving uniqueness per finite sign choice. [Original normalized transfers](../scripts/general_rod_system.py)

There is also a direct reconstruction by polynomial equations. Solve the linear Bézout equation \((D_L a)V-U(D_R b)=D_LD_R(PS-1)\) with the native degrees. Compute \(c=(r+Aa)/u\). At a common zero \(s\), if \(A\) vanishes to order \(k_s\), impose that the Taylor jet of \(c\) through order \(k_s-1\) agrees with one of \(\pm\sqrt S\) there. These are linear conditions on the numerator coefficients, because \(S(s)>0\) and its local square-root series is known. Require regularity of \(c\) at all time nodes and \(c=O(y^{-2})\). Where \(A\) vanishes elsewhere require the native pole support of \(B=(c^2-S)/A\). Reject any candidate failing the original support, asymptotics or symmetry. These conditions include each native completion, and the uniqueness argument bounds the output for each choice of signs.

## Reading each generator and its potentials

Read the last native upper pivot and its potential column \((f_0^L,f_1^L,1)^T\) from the first pole of \(F\). Multiply \(Q\) by the left exterior upper block \(X_L\) to obtain the collected finite product followed by the terminal right exterior block. If the remaining finite rods begin at \(x_0\), with first rod of length \(\ell=x_1-x_0\), its first factor is
\[
           I+c v/(y-x_1),\qquad vc=\ell .
\]
Here \(v\) is a canonical physical axial row with initial time coordinate zero, or the horizon row \((1,\omega_1,\omega_2)\). At \(x_0\) every subsequent factor is invertible. The displayed factor has left kernel exactly the native line \(v\), so the current product at \(x_0\) determines the line. Choose its primitive integral representative on an axis and normalize its time coordinate to one on the horizon. At \(x_1\) the residue of the product has column space the line of \(c\). Indeed the following factor has left kernel equal to the next generator there and every later factor is invertible; this includes the terminal exterior block whose left kernel is the final axial generator. Distinct smooth adjacent axial lines are independent; a horizon is independent of both neighboring axes by its nonzero time coordinate. The residue therefore cannot vanish. Its column space and \(v c=\ell>0\) determine \(c\) uniquely. Multiply the current product on the left by \(I-cv/(y-x_0)\) and proceed to the next rod. After the last removal the remaining affine exterior block gives the final potentials. The horizon jump is \((1,-j_1,-j_2)^T\); this supplies another check on the angular momenta. For any chosen integral complement the two Ernst jumps on an axis are then read from its recovered column. This factorization applies to every rod count.

The conclusion is a finite inverse statement for fixed positive time data. A continuous family of such measures and lengths still has to be excluded in order to classify every split ring. The singly spinning four-rod ring has a vanishing exterior spin and hence falls outside the positivity assumptions. The two-spin four-rod family checks the native cofactors and product removal with an empty finite list on one side.

The [reconstruction checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_split_full_time_reconstruction.py) solves the Bézout equation and fixes its remaining polynomial by angular normalization on four exact two-spin sign controls. All nine entries agree with the direct native transfer as rational functions. It then strips the axes and the horizon on these four controls, the singly spinning four-rod ring and a static six-rod split. On a signed rotating seven-rod split, a nonsingular interval linear solve recovers the two missing mixed polynomials from the four time readings and their asymptotic coefficients. The completed matrix agrees with the direct native entries at three regular coordinates, including an interior horizon point.

Independent review checked the common-zero sign ambiguity, including roots of different multiplicities, the remaining polynomial shear and removable poles, and the recovery across the horizon and at the last exterior. An additional native transfer with nine rods, axial sign changes and different complementary vectors gave the same physical lines. [Two-spin balanced Lean control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean) · [Primitive split Lean control](../lean/VacuumBlackHoles/SplitRingWitness.lean)
