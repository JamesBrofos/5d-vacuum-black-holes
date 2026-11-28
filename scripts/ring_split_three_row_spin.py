"""Original three-row Gram projector after the first two smaller-side time measurements."""

from itertools import combinations

from flint import arb, arb_mat
import sympy as sp

from general_index_form import mixed
from ring_exterior_duality import check_arb, check_sympy


def verify(g, exact):
    check = check_sympy if exact else check_arb
    zero = sp.S.Zero if exact else arb(0)
    one = zero+1

    def cast(x):
        return (arb(int(x.p))/int(x.q)) if not exact and isinstance(x,sp.Rational) else x

    def matrix(arr):
        return sp.Matrix(arr) if exact else arb_mat(arr)
    first, second = g.left_axes[:2]
    assert first.direction==(1,0) and first.complement==(0,1)
    c, nc = second.direction
    assert nc==1
    H=g.horizon
    Y=g.z[H]
    s=g.z[1]
    j,j2=g.spins
    rr=g.endpoint_residues()
    P0,P,r0,r=-2*rr[0],2*rr[1],-2*rr[2],2*rr[3]
    z=first.f1/s
    beta=g.rods[0].upper[0]
    tau=first.f0-beta*z
    time=g.time_measure('right')
    mass=sum(((Y-x)*a for x,a in time),zero)
    slack=mass**2+sum(((Y-x)**2*a for x,a in time),zero)-j2**2

    all_dirs=[g.rods[i].inverse[2,1:] for i in range(3)]
    # Use the original first two lower residues and the angular infinity form.
    native=matrix([[cast(all_dirs[i][1]*all_dirs[k][1]-all_dirs[i][0]*all_dirs[k][0])
                    +sum((cast(mixed(g,i,k,g.z[m],m)) for m in range(min(i,k))),zero)
                    for k in range(3)] for i in range(3)])
    def upper_normalized(i,jj):
        return -cast(mixed(g,i,jj,g.z[jj],jj))/(P0 if jj==0 else r0) if i<=jj else zero
    columns=matrix([[upper_normalized(i,0),upper_normalized(i,1),
                     g.spins[0]*all_dirs[i][0]+g.spins[1]*all_dirs[i][1]] for i in range(3)])
    tests=matrix([[1/P0+beta**2,beta*tau,beta*(mass+Y)],
                  [beta*tau,1/r0+tau**2,tau*(mass+Y-s)],
                  [beta*(mass+Y),tau*(mass+Y-s),slack+j2**2]])
    trans=(lambda x:x.T) if exact else (lambda x:x.transpose())
    residual=tests-trans(columns)*native.inv()*columns
    two=matrix([[beta**2+1/P0-1,beta*tau+z,beta*(mass+Y)-j2],
                [beta*tau+z,tau**2+1/r0-z*z-1/(P-1),tau*(mass+Y-s)+z*j2-j/(P-1)],
                [beta*(mass+Y)-j2,tau*(mass+Y-s)+z*j2-j/(P-1),slack-j*j/(P-1)]])
    delta=r-P*z*z/(P-1)
    gamma=c-P*z/(P-1)
    q=matrix([[-one],[z-gamma],[(c-gamma)*j]])
    assert delta>0 and P>1
    expected=two-q*trans(q)/delta
    for i in range(3):
        for k in range(3):
            check(residual[i,k]-expected[i,k])
    for size in range(1,4):
        for indices in combinations(range(3),size):
            minor=matrix([[residual[i,k] for k in indices] for i in indices]).det()
            if not minor>=0:
                check(minor)
    print('upper/lower pivots',*[float(v) for v in (P0,P,r0,r)],'angular increment',float(1/delta),
          'determinant',float(residual.det()))


if __name__=='__main__':
    from general_balanced_corner_controls import alternating
    from ring_seven_projection_gap import positive_control
    from ring_split_first_time import rotating_eight
    from ring_split_horizon_time_projection import control
    for kind,key in [('three','2,-1,-1'),('three','2,-1,0'),('two','2,-1,0')]:
        verify(control(kind,key),False)
    verify(positive_control(),False)
    verify(rotating_eight(),False)
    Q=sp.Rational
    verify(alternating((Q(1,5),Q(2,7),Q(3,8),Q(4,9)),(Q(2,9),Q(5,8),Q(4,11))),True)
