# Actual extremal balance sequences at a nonzero second angular velocity

**Exact branch construction, independently reviewed.** At winding one there are positive-length real analytic families of the original symmetric matrix system with both momenta nonzero, \(\omega_2=3/5\) exactly, and \(h=3d\to0\). One balances the inner corner, another the outer corner, and a third has equal raw gaps. All eight endpoint signs and all five open-rod determinant inequalities hold. On either balance surface the complementary raw gap tends to \(2595/512\), and
\[
 \frac{b_{\rm other}}{\sqrt h}\longrightarrow \frac{2595\sqrt{91}}{5824\sqrt3}.
\]
On the equal-raw family each limiting normalized relative gap is half this value. This realizes the [velocity-dependent sum formula](five-rod-extremal-velocity.md) at the specified length ratio. Minimization over length ratios at this velocity is a separate question. [Exact polynomial and power-series check](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_fixed_velocity.py)

## The analytic chart

Use \(\varepsilon>0,\ell=64/91, d=\ell\varepsilon^2, h=3d\). For variables \((T_1,C_1,U_1,V,F,G,B)\) put
\[
 \begin{split}
 e&=B d\varepsilon,\quad j_2=(180/91+T_1\varepsilon)\varepsilon^2,\quad
 j_1=1-(204/91+C_1\varepsilon)\varepsilon^2,\quad
 \omega_1=(1-h-3j_2/5)/j_1,\\
 f_1^D&=-d+F d\varepsilon,\quad f_1^E=G d\varepsilon,\quad
 f_0^D=d+(-46F/91+U_1\varepsilon)d\varepsilon,\quad f_0^E=Vd\varepsilon .
 \end{split}
\]
The common rational centre is
\[
 (-22500/8281,-28060/8281,-1232512/753571,-3/182,2,3/2,3).
\]
Use the six pole skew equations from the [signed zero-velocity chart](five-rod-extremal-surfaces.md). Add, respectively, \(B_{DE}=0,B_{ER}=0\), or \(B_{DE}-B_{ER}=0\). Form each original fraction in coprime numerator/denominator form, substitute the chart and remove the separate powers of \(\varepsilon\) in both. Each resulting denominator is nonzero at the centre. Denote by \(P_i\) the numerators divided by the positive rational content of their values at zero, with rows indexed from zero. The polynomial
\[
 P_4-(20/3)P_0+6825P_1+(22/3)P_2
\]
is divisible by \(\varepsilon\). Replace row 4 by this quotient. This replacement preserves all seven equations for \(\varepsilon>0\). The new polynomial systems vanish at the centre. Their Jacobians in the seven unknowns have determinants \(J,-J,2J\), where \(J=14538428146468933616428646400000000000\). The real analytic implicit function theorem supplies the three branches.

## Signed residues and open intervals

The leading pairs (exponent, coefficient) of the four diagonal pivots are \((0,25/16),(0,-25/16),(1,16/91),(1,64/91)\). The [rank-one recovery](../lean/VacuumBlackHoles/FiveRodExtremalSymmetry.lean) gives all original skew equations and all six lower gauges. In endpoint order the eight leading pairs for the physical residues are
\[
 (0,-25/32),(2,-96/91),(0,8/25),(-2,91/384),
 (-1,-91/128),(-1,91/128),(-1,-91/128),(-1,91/128).
\]
For the diagonal on each rod the checker substitutes the finite Taylor polynomials of the unique implicit solution into the four original spectral residues. It clears the common pole product and homogenizes the resulting cubic on the physical interval. Its four signed Bernstein coefficients are strictly positive to leading order on each of the five rods. This uses the corresponding semi-infinite substitutions on L and R, as in the original branch argument. The first nonzero complementary raw coefficient on the balanced families is \(2595/512\). The two raw coefficients on the last family are \(2595/1024\). The residue sum at either corner is \(91/(64\varepsilon)+O(1)\) in absolute values. These facts give the relative limits above. In particular \(j_2/h\to15/16\) and the values fixed by left matching obey \(\kappa/\sqrt h\to4/5\), \(\mathcal A/(2\pi^2\sqrt h)\to5/4\). [Endpoint matching](five-rod-area-bound.md)

At winding zero no outer-balanced positive-length family exists. On competing winding-zero sequences the inner length is of order \(h^2\); in this construction it equals \(h/3\). At zero limiting velocity the winding-one h=3d sequences have a different raw limit, 15/4. [Winding-zero control](five-rod-zero-sharp-rate.md) · [Lean zero-velocity witness](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/lean/BlackLens/FiveRodExtremalRates.lean)

An independent second implicit chart gives simple compatibility roots and lifted Jacobians 1/6, −1/6 and 1/3. Interpolating each original cleared diagonal at four spectral parameters independently confirms the twenty leading Bernstein signs. Substitution into the winding-zero horizon–D skew gives leading coefficient −1075/364 at order two.
