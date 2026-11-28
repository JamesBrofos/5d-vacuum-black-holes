"""Check nested angular Gram determinants against native signed endpoint data."""

from flint import arb, arb_mat
import sympy as sp

from general_index_form import mixed
from ring_exterior_duality import check_arb, check_sympy
from ring_family import balanced_ring, two_spin_control
from ring_native_reversal import reverse


def inspect(g, exact):
    check = check_sympy if exact else check_arb
    zero = sp.S.Zero if exact else arb(0)
    one = zero+1

    def cast(x):
        if not exact and isinstance(x, sp.Rational):
            return arb(int(x.p))/int(x.q)
        return x

    def det(entries):
        return sp.Matrix(entries).det() if exact else arb_mat(entries).det()

    def nonnegative(x):
        if not x >= 0:
            check(x)

    H = g.horizon
    if H < 2:
        return []
    d, Y = g.z[H-1:H+1]
    time = g.time_measure('right')
    opposite = g.time_measure('left')
    rr = g.endpoint_residues()
    R = len(g.rods)-1
    energy = sum(((w-d)*v for w,v in opposite), zero)
    second = sum(((w-d)**2*v for w,v in opposite), zero)
    spin = g.spins[0]
    kappa, mass, product, incoming = zero, zero, one, one
    values = []
    for i in range(H-1):
        node = g.z[i]
        n = i+1
        dirs = [g.rods[j].inverse[2,1:] for j in range(n)]
        gram = [[cast(dirs[a][1]*dirs[b][1]-dirs[a][0]*dirs[b][0])
                 +sum((cast(mixed(g,a,b,g.z[j],j)) for j in range(min(a,b))), zero)
                 for b in range(n)] for a in range(n)]
        # Each of the first i native lower columns contributes to both the
        # angular Gram and to the angular reading of the right exterior.
        check(det(gram)-incoming*(1-kappa))
        outgoing = -2*rr[2*i]
        mass += time[i][1]
        product *= outgoing
        factor = product/incoming
        slack = (1-kappa)*(1+mass)-factor
        nonnegative(slack)
        values.append((float(factor),float(slack)))
        if i == 1 and g.left_axes[0].direction==(1,0) and g.left_axes[0].complement==(0,1):
            z = g.left_axes[0].f1/g.left_axes[0].length
            check(kappa-1/(2*rr[1]))
            check(cast(mixed(g,R,R,node,i))-z**2/(2*rr[3]))
        kappa += cast(mixed(g,R,R,node,i))
        nonnegative((1-kappa)*(energy**2+second)-spin**2)
        incoming *= 2*rr[2*i+1]
    if all(v==0 for v in g.balance()):
        assert exact
        check(sum(((Y-x)*v for x,v in time[:-1]),zero)
              -sum((((g.z[i+1] if i<H-2 else Y)-g.z[i])*sum(v for _,v in time[:i+1])
                    for i in range(H-1)),zero))
        # Both balanced smooth four-rod controls saturate the prefix cost.
        if len(g.z)==3:
            node=g.z[0]
            pressure=g.pressure(node,'left')
            check((1+time[0][1])**2-pressure)
    return values


if __name__ == '__main__':
    from general_balanced_corner_controls import alternating
    from ring_split_first_time import rotating_eight
    from ring_split_horizon_time_projection import control
    from ring_target_lattice import rational_frame_witness
    from general_rod_system import verify_signed
    Q=sp.Rational
    for model in [control('three','2,-1,0'),control('three','2,-1,-1'),rotating_eight()]:
        for g in (model,reverse(model)):
            print('interval prefix products and slacks',inspect(g,False))
    static=alternating((Q(1,5),Q(2,7),Q(3,8),Q(4,9)),(Q(2,9),Q(5,8),Q(4,11)))
    for g in (static,reverse(static)):
        print('rational prefix products and slacks',inspect(g,True))
    for g in (balanced_ring(Q(1,2),Q(25,12)),two_spin_control()):
        verify_signed(g)
        assert not any(g.balance())
        inspect(reverse(g),True)
    altered=rational_frame_witness()
    verify_signed(altered)
    i=altered.axis_corners()[-1]
    assert not any(altered.balance()) and all(v==0 for _,v in altered.time_measure('left'))
    assert altered.pressure(altered.z[i],'right')>1
    print('Both balanced four-rod controls attain equality; the rescaled static frame violates the smooth pressure floor.')
