# The balanced ring in the published boundary interface

Take the singly spinning balanced ring at \(n=0\) with
\(j_1=8/7,\ \omega_1=1/2,\ \lambda_D=9/7\). The other spin, velocity
and both finite-axis potentials vanish. This is the exact balanced member
of the ring branch of Lucietti–Tomlinson 2021, §3.2 after (64), with
\(v^2=4/7,\ t=1/7=2v^2-1\), used in GeneralTransfer.Witness.ringData. Equations (24)–(25) give
\(\lambda_H=3/7\). In the doubled mass-normalized Weyl coordinate \(y\),
after translation, set \(B=3/7,\ Z=12/7\). The four open rods are
\(y<0,\ 0<y<B,\ B<y<Z,\ Z<y\). The axis directions in that order
with the horizon omitted are \((0,1),(0,1),(1,0)\). The only ordinary
corner has absolute determinant one, and the horizon index is zero.

Use the fixed ordered basis \((\tau,m_1,m_2)\). Write a symmetric
matrix with zero 02 and 12 components as the tuple
\((g_{00},g_{01},g_{11},g_{22})\). Put \(P=7y-3,\ T=7y-12,\ U=7y+4,\ V=7y+9,\ W=7y^2-19y+16\).
The common boundary Gram matrix is

| Rod | Fixed-basis tuple |
| --- | --- |
| \(L\) | \((-U/P,8/P,-W/P,0)\) |
| \(H\) | \((-T/V,2T/V,-4T/V,yP/T)\) |
| \(D\) | \((-(4y-3)/(4y),T/(14y),-TU/(49y),0)\) |
| \(R\) | \((-P/U,0,0,yT/P)\) |

The formulas agree at every shared endpoint. Their common tuples at
\(0,B,Z\) are \((4/3,-8/3,16/3,0)\),
\((3/4,-3/2,3,0)\) and \((-9/16,0,0,0)\).
The field \(\tau+\tfrac12 m_1\) lies in the horizon kernel. On \(L\)
and \(D\), the 01 entry is nonzero on the entire open interval, so
an angular vector in the kernel has zero \(m_1\) component. On \(R\),
\(yT/P>0\), so an angular vector in the kernel has zero \(m_2\)
component. In each case the stated generator annihilates the whole Gram
matrix.

For a direct check of the correspondence with the spectral solution,
use (106), (119) and (124)–(131) of Lucietti–Tomlinson 2020. In
each row below the entries are the six independent components of the
symmetric adapted spectral matrix in order \(00,01,02,11,12,22\).
They follow by multiplying the three original endpoint transitions with
the actual prefix and suffix of that rod. Equivalently, multiplying
each row by \(yPT/49=y(y-B)(y-Z)\) gives its cleared native numerator.

| Rod | Adapted spectral matrix |
| --- | --- |
| \(L\) | \((U/P,-8/P,0,W/P,0,-P/(yT))\) |
| \(H\) | \((W/P,0,-(7y-19)/(2P),-yP/T,0,V/(4yP))\) |
| \(D\) | \(((4y-3)/(4y),-T/(14y),0,TU/(49y),0,-49y/(TP))\) |
| \(R\) | \((W/(yT),0,-8/(yT),-yT/P,0,U/(yT))\) |

The negative Schur complement of entry 22 gives the first two adapted
Gram rows and columns in each case. The first two adapted fields are
\((\tau,m_1)\) on \(L,D\), \((m_1,m_2)\) on \(H\), and \((\tau,m_2)\) on \(R\).
Setting the third adapted field to zero in the Gram pairing and
transforming back gives the first table. The determinants on
\(L,H,D,R\), respectively, are
\(yT/P,\ -4yP/V,\ TP/(49y),\ -yT/U\).
These are the signed reciprocals \(-1/K_{22}\) throughout the stated
intervals with signs \(-,+,-,-\). Both diagonal entries of the horizon
block are positive on \(0<y<B\). All incident determinants tend to
zero at the finite endpoints, by evaluating their rational expressions
with denominators nonzero there. At the ordinary corner \(Z\),
dividing the two determinants by \((y-Z)/2\) yields
\(2P/(7y)\) from \(D\) and \(-14y/U\) from \(R\). The slopes are
\(3/2,-3/2\) and each square is \(-4g_{00}(Z)=9/4\).

A second calculation starts with the regular rotating black ring in
Harmark (6.1)–(6.6), (6.20)–(6.26). The raw rod endpoints are
\(-c\kappa^2,c\kappa^2,\kappa^2\), whose finite rod-length ratio
\((1-c)/(2c)=3\) gives \(c=1/7\) and \(b=2c/(1+c^2)=7/25\).
Both raw angular coordinates have period \(2\pi\epsilon\), where
\(\epsilon=(1+c^2)^{-1/2}\). Use \(m_1=\epsilon\partial_\phi,\quad
m_2=\epsilon\partial_\psi\); these have period \(2\pi\).
Take \(\partial_t\) future directed and Harmark's positive rotation
parameter \(C\). In the normalized metric \(g/\alpha\) the stationary
field is \(\tau=\sqrt\alpha\,\partial_t\), with
\(\alpha=8M/(3\pi)=98\kappa^2/75\). Thus
\(C\kappa\epsilon/\sqrt\alpha=8/25\) and
\(2\kappa^2\epsilon^2/\alpha=3/2\). The normalized Weyl coordinate is
\(y=(3/2)(z/\kappa^2+c)\). In Harmark's \((u,v)\) coordinates,
the restrictions of (6.6) to \(u=-1,v=-7,u=1,v=-1\) give, in rod order,
\[
 y_L=\frac{3(v+7)}{7(v+1)},\quad y_H=\frac{12(u+1)}{7(u+7)},\quad
 y_D=\frac{-24}{7(v-1)},\quad y_R=\frac{3(u+7)}{7(u+1)}.
\]
Consequently \(y_H=(3/14)(1+x)\) in the polar variable
\(x=(7u+1)/(7+u)\), strictly increasing from \(-1\) to \(1\).
Substitution in (6.1) gives all sixteen entries of the first table.
The possible zero of \(F(v)\) in the original expression for
\(g_{\phi\phi}\) is removable after cancellation, as the first table
also shows. [Harmark, §6](https://arxiv.org/pdf/hep-th/0408141)
· [Exact direct metric comparison](../scripts/published_ring_metric.py)

This supplies the boundary Gram of the published ring datum.
A function on the whole Weyl half-plane can take the displayed value
at the second coordinate of each point. Its values on the boundary
are the ones the interface reads. A physical bulk metric requires
its own dependence on both Weyl coordinates. The Lean construction
checks the boundary solution using this extension.
The map from \(S^1\times S^2\) using the polar variable above covers
the entire closed horizon interval.
The full Lean instance pairs these three checked boundary fields with
the topological exclusion of all finite cyclic lens presentations of the
ring. [Balanced ring instance](../lean/VacuumBlackHoles/PublishedExampleWitnesses.lean)
· [Boundary fields](../lean/VacuumBlackHoles/PublishedRingExample.lean)
