# Two finite axes on opposite sides of the horizon

**Exact computation.** In the order \(L,D,H,E,R\), set \(D=(1,a), E=(b,1)\) for integers \(a,b\). At \(a=b=0\) an algebraic rotating example satisfies the full spectral equations, finite gauges, all eight endpoint signs, and the determinant sign on all five open rods. It balances the right corner and violates left balance. At a second example, reflection exchanges the two corners. [Algebraic verification](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_split_corner.py)

## Boundary equations

Use \(h=1-\omega_1j_1-\omega_2j_2\), fixed mass, and doubled endpoints \(Z=(0,d,d+h,d+h+e)\). The D basis has axial rows \((0,-a,1),(0,1,0)\) in the matrix \(L_D\), so the last row of its inverse is \((0,1,a)\). For E use the usual basis with inverse last row \((0,b,1)\). Write \(f^D=(f_0,f_1), f^E=(g_0,g_1)\). Equations (207), (212), (214) of Lucietti–Tomlinson (2020) give
\[
 f^L=(\omega_2-af_0-g_0,\,-\omega_2j_1+a(d+af_1)-g_1),\qquad
 f^R=(-\omega_1+f_0+bg_0,\,\omega_1j_2+f_1-b(e+bg_1)).
\]
In the angular bases \((u,v)\), the determinant is \(-1\) at D and \(+1\) at E. The first transfer coefficient reproduces all four exterior entries, normalized mass and both angular momenta by direct multiplication. The same common-endpoint product as in (106), (119), (143)–(147) gives twelve skew entries, six lower gauge entries and the eight residues. Their signs, in increasing endpoint order, must be \((-,+,-,-,+,+,-,+)\). The signed gaps are \(B_{LD}=-(r_L^++r_D^-)\) and \(B_{ER}=-(r_E^++r_R^-)\). The horizon is the middle rod for the open-interval tests. [Implementation](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_split.py) · [Rod classification](five-rod-structures.md)

Deleting a finite rod with zero length and jumps cancels the two matching blocks there. Shrinking D leaves the same-side four-rod order with winding \(b\). Shrinking E leaves its reversal with winding \(a\) after the axial generators are exchanged. The script compares all nine entries of the surviving matrices with direct deletion in both cases at the static lens, balanced ring and off-shell rational controls. It compares the four adapted diagonals after coordinate reflection and tests the symmetry, gauges and all six reduced residues at the two on-shell controls.

## Rotating algebraic examples

Fix \(a=b=0, j_2=\omega_2=f_1=g_0=g_1=0\), and write \(j=j_1>0,w=\omega_1,p=f_0,x=jp,J=j^2\). For these inputs the D and H time gauge equations reduce to
\[
 dJ=x(1+e-x),\qquad J=(1+e)(1-h)-(2+e)x.
\]
Take \(e=1\), \(u=x/d=3/5\), so \(J=u(2-ud)\) and \(h=1-u-ud(3-u)/2\). Then \(p=ud/j\) and \(w=(1-h)/j\). The right balance equation reduces to
\[
 (e+h)(d+e+h)^2=e[e^2+e(1+h)+x+h].
\]
It holds at the root near \(d=0.118745\) of \(126d^3+1015d^2-1175d+125=0\). The script works in the exact number field of \(j\), obtained by substituting \(d=(2u-j^2)/u^2\) in this cubic. A rational interval isolates the unique root \(1.07<j<1.08\). It verifies all twelve symmetry and six gauge equations directly, including the unused time and spatial entries. It checks \(B_{ER}=0,B_{LD}<0\), the eight residues and the signed cubic Bernstein coefficients on all five rods. The exterior intervals are compactified before taking their coefficients. Exchanging the finite lengths, interchanging the two spins and velocities, and moving the time jump to E gives the reflected point. The same exact checks there give \(B_{LD}=0,B_{ER}>0\).

The left gap has a fixed sign on this particular ansatz. Indeed \(0<x<1+e\) follows from \(dJ>0\) in the first gauge equation. The two adjacent residues are
\[
 r_L^+=-\frac{d+h}{2(d+e+h)},\qquad
 r_D^-=\frac{d(d+h)+(e+1)d+e+1-x}{2d(d+h)}.
\]
Thus \(|r_L^+|<1/2<r_D^-\). This obstruction uses the displayed restrictions on the two velocities and potentials. The ring at zero D length is available as a separate check and loses the left corner in this limit.

**Numerical.** The survey saved 1,099 accepted points at seven ordered pairs. There are 122, 173, 174, 178, 140, 167 and 145 at \((0,0),(0,1),(1,0),(1,1),(1,-1),(1,2),(-2,2)\), respectively. It used eight length pairs and eight spin directions from static seeds, single-corner solves, and both ring insertions where the surviving winding permits one. Each accepted row passed twelve symmetry tests, the eight residue signs and the five open-rod determinants. Neither a joint nor a near candidate appeared. The smallest sampled complementary gap magnitude on either balance surface at \((0,0)\) was about 0.9741. For \((0,1)\) and \((1,0)\) it was about 0.9745 on the left and right surfaces, respectively. The other four pairs returned no balanced-corner sample. [Survey](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_split_search.py) · [Data](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/five-rod-split.csv)
