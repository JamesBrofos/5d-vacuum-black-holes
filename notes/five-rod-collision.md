# The two corner gaps on four single-rod collapse paths

**Exact computation.** Fix the spins and the length of the surviving finite axis at one of the two four-rod controls in the table. Let the other length tend to zero and its jump vanish. On a differentiable path through the stated control with endpoint signs and spectral symmetry, the limiting relative gaps are as follows. These are necessary limits on such paths. The previous continuation found positive-length samples approaching all four controls. [Four-rod controls and continuation](five-rod-system.md) · [Exact coefficient calculation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_collision.py)

| Surviving four rods | Shrinking rod | Five-rod winding | Limit of \((b_{DE},b_{ER})\) |
| --- | --- | ---: | --- |
| Balanced ring, \(j_1=8/7,\ d_{\rm surviving}=9/7\) | D | 1 | \((1,0)\) |
| Same balanced ring | E | 0 | \((-3/5,3/5)\) |
| Static lens, \(m=1,\ t=2,\ d_{\rm surviving}=1\) | D | 2 | \((1,7/11)\) |
| Same static lens | E | 1 | \(((2b-4)/(16b+4),(9b+9)/(5b+13))\), \(b=(3\sqrt2-2)/7\) |

Here \(j_2=0\) throughout. Write \(z\) for the shrinking length, \((a,b)=\lim_{z\downarrow0}(f_0,f_1)_{\rm shrinking}/z\), and \((w,v,f,g)\) for the derivatives at zero of \((\omega_1,\omega_2,f_{0,\rm surviving},f_{1,\rm surviving})\). Both controls have \(\omega_2=f_{0,\rm surviving}=0\). The ring has \(\omega_1=1/2,f_{1,\rm surviving}=0\), and the static lens has \(\omega_1=0,f_{1,\rm surviving}=-1/3\). The residue conventions follow (19)–(20) of the 2021 paper. The transfers are the common-endpoint products from (106), (119) and (143)–(147) of the 2020 paper. [System](five-rod-system.md)

**Shrinking D.** Direct substitution into the matrix products gives the limit of \(z(r_D^-,r_D^+,r_E^-)\) as \((3/2,-3/2,0)\) at the ring and \((1/6,-1/6,0)\) at the static lens. The outer residues have limits \((-2/3,2/3)\) and \((-3/2,1/3)\), respectively. The diverging upper D residue forces \(b_{DE}\to1\) even at the balanced ring.

**Shrinking E.** Substitute the scaled E jump into the twelve skew residues of \(C_0Q\). These are regular rational functions of \(z\), the four surviving parameters and the scaled jump near each control. At the two approaching poles the only potentially singular neighboring inverse distance is paired with the E transfer numerator, which contains \(z\). The zeroth-order coefficients vanish identically in \((a,b)\) at each control. Consequently the first-order conditions only require a limit for the scaled jump. The constant and linear coefficients of affine perturbations compute these constraints even on a differentiable curved path.

At the ring the first-order ideal over the rationals has the single solution
\[
(w,v,f,g,a,b)=(-7/64,0,7/64,-1/2,-7/64,1/2).
\]
The corner residues approach \((-1/3,4/3,-4/3,1/3)\). At the static lens the ideal gives \(w=v=f=a=0,\ 9g=-5b-4,\ 7b^2+4b-2=0\). The limiting upper D residue is \(-3b/2\), which excludes the negative root. The other three limiting corner residues are \((7b+4)/6,-(7b+11)/6,(1-b)/3\). The script computes both first-order ideals by polynomial reduction and substitutes them into all eight endpoint residues. Each open-rod spectral residue comes from a product with at most a simple inverse power of the shrinking separation after its endpoint pole is removed. Its finite limit can therefore depend on the first derivatives of the surviving parameters.

At zero length the two approaching poles must be combined before taking the surviving residues. In particular, deleting E at \(n=0\) recovers the balanced ring even though the *two five-rod relative gaps* tend to opposite nonzero limits. Sequences with other limiting parameters or unbounded jump slopes require separate analysis.

## A full-signature family attaining the E-collapse bound

**Exact computation and analytic implicit function theorem.** At \(n=0\) fix the surviving ring length \(d=9/7\) and angular momenta \((8/7,0)\), and put \(e=z\). Use the six slope variables \((w,v,f,g,a,b)\) from the first-order calculation above as analytic unknowns, multiplying each by \(z\) before adding it to its limiting physical parameter. Impose the 02 and 12 skew entries at the first pole, 01 and 02 at the second pole, and 02 and 12 at the third pole, all divided by \(z\). These equations are analytic near zero, since the collapsing transfer numerator is divisible by \(z\) and the constant skew entries vanish identically in the slope variables. Their six-by-six Jacobian at the ring slopes has determinant \(4/63\). The implicit function theorem supplies a positive-length solution family. The four pivot diagonals tend to \(1/4,-1,3/8,3/8\), so the two skew sum identities and the rank-one pole structure give full spectral symmetry and the lower gauges.

All eight limiting endpoint residues have the required strict signs. To check the five open rods, homogenize the spectral numerator cubic in the two endpoints of each finite rod or in the compactified half-line parameter. Each Laurent residue entering the cubic has a removable limit in the slope coordinates. For each term of a Bernstein coefficient, the explicit pole separations supply its lowest possible order in \(z\). The exact script sums the leading terms at the minimum of these orders and checks strict positivity after the rod's denominator sign. In rod order the four orders for each cubic are \((0,0,0,0),(0,0,0,0),(0,0,0,1),(1,1,1,1),(1,0,0,0)\). Thus all twenty coefficients have the required signs for small positive \(z\). The four limiting corner residues computed above give \((b_{DE},b_{ER})\to(-3/5,3/5)\). In particular \(3/5\) is the sharp universal finite E-collapse bound even among full-signature solutions of the unbalanced equations. [Exact Jacobian and signatures](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_ring_collision_family.py)
