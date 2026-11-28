"""Recover the right singleton time column and its all-count residual spin budget."""
import numpy as np
import sympy as sp
from flint import arb

from general_index_form import mixed_rows
from general_rod_system import verify_signed
from ring_exterior_duality import check_arb, check_sympy
from ring_family import balanced_ring, two_spin_control
from ring_split_horizon_time_projection import control


def verify(g, check, cancelled):
    j1, j2 = g.spins
    b, last = g.right_axes[0].direction
    assert len(g.right_axes) == 1 and last == 1
    beta, f_left = g.rods[0].upper
    negative_alpha, f_right = g.rods[-1].lower
    d, Y, Z = g.z[-3:]
    h, W, e = Y-d, Z-d, Z-Y
    right = g.time_measure('left')
    bY, bZ = [weight for _, weight in right]
    pivots = g.endpoint_residues()
    right_lower, right_upper = 2*pivots[-1], -2*pivots[-2]
    n = -e*W*right_lower*negative_alpha
    shear = f_left-f_right
    if cancelled:
        check(b*j1+j2)
        check(bY)
        check(n-e*j1)

        def H(y):
            return (y-Z)*(y-d-1)+W*bZ

        def denominator(y):
            return (y-d)*(y-Z)

        def physical(y):
            return np.array([H(y), j1, -j1*(f_right+b*(y-Z))], dtype=object)

        def angular(y):
            return np.array([j1*(b*(y-Z)-shear), y*j1], dtype=object)
    else:
        def H(y):
            return (y-Y)*(y-Z)*(y-d-1)+h*bY*(y-Z)+W*bZ*(y-Y)

        def denominator(y):
            return (y-d)*(y-Y)*(y-Z)

        def physical(y):
            N = j1*(y-Z)+n
            return np.array([H(y), N, (y-Z)*(j2*(y-Z)-b*n)-f_right*N], dtype=object)

        def angular(y):
            N = j1*(y-Z)+n
            return np.array([-(y-Z)*(j2*(y-Z)-b*n)-shear*N, y*N], dtype=object)

    samples = [sp.Symbol('y')] if check is check_sympy else [arb(-1), (d+Y)/2, Z+arb(2)/3]
    for y in samples:
        for error in g.adapted(0, y)@physical(y)-np.array([denominator(y),0,0], dtype=object):
            check(error)
    if not g.left_axes:
        return
    assert g.left_axes[0].direction == (1,0)
    check(angular(0)[0]-H(0)*beta)

    if cancelled and len(g.left_axes) >= 2:
        s = g.z[1]
        first = g.left_axes[0]
        assert first.complement == (0,1)
        z = first.f1/s
        check(H(s)*first.f0-s*(j1*(1-b*z)-(1+d+Z-s)*beta*z))
        actual_s = -4*pivots[2]*pivots[3]
        actual_0 = -4*pivots[0]*pivots[1]
        check((d-s)*actual_s-d*actual_0-s*(W*bZ/(Z*(Z-s))-1))

    def row(k):
        return (0, g.rods[0].inverse[0]) if k == -1 else (k, g.rods[k].inverse[2])

    def gram(x, i):
        return np.array([[mixed_rows(g, row(a), row(b), x, i) for b in (-1,0,1)]
                         for a in (-1,0,1)], dtype=object)

    # At zero, the neighboring row has a separate lower residue and its
    # coefficient y*N vanishes. At every other pole the three upper rows apply.
    for i, x in enumerate(g.z[1:], 1):
        for error in gram(x, i)@np.array([H(x), *(-angular(x))], dtype=object):
            check(error)
    M = gram(Y, g.horizon)
    k = M[0,1:]/M[0,0]
    L = angular(Y)
    check(L@k-H(Y))
    at_Z = gram(Z, len(g.z)-1)
    c = shear/Z
    check(at_Z[1,1]+1/right_upper)
    check(at_Z[1,2]-c*at_Z[1,1])
    incoming, outgoing = 2*pivots[1], -2*pivots[0]
    B = (L[0]**2 + (incoming-1)*L[1]**2-H(Y)**2
         - outgoing*(L[0]-beta*H(Y))**2-(L[0]+c*L[1])**2/right_upper)
    measured_B = inner_spin = inner_norm = inner_mass = 0
    v = np.array([-H(Y), *L], dtype=object)
    for i, x in enumerate(g.z[1:g.horizon], 1):
        M = -gram(x, i)
        measured_B += v@M@v
        inner_spin += (Y-x)*(v@M)[0]
        inner_norm += (Y-x)**2*M[0,0]
        inner_mass += (Y-x)*M[0,0]
    check(measured_B-B)
    check(inner_spin-(L@np.array([j2,j1])-Y*outgoing*beta*L[0]-inner_mass*H(Y)))
    slack = B*inner_norm-inner_spin**2
    if not slack >= 0:
        check(slack)


if __name__ == '__main__':
    Q = sp.Rational
    singly = balanced_ring(Q(1,2), Q(25,12))
    for ring, cancelled in [(singly, True), *((two_spin_control(i,j), False)
                           for i in (-1,1) for j in (-1,1))]:
        verify_signed(ring)
        assert not any(ring.balance())
        verify(ring, check_sympy, cancelled)
    for key in ('1,-1,0','2,-1,0','2,1,0','1,-1,1','2,1,1'):
        verify(control('three',key), check_arb, key.endswith(',0'))
    print('The singleton polynomial time inverse and its retained angular mass and spin passed.')
