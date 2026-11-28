"""Check the three measured pressures and both native right spin readings."""

import sympy as sp

from ring_exterior_duality import check_arb, check_sympy
from ring_split_uniform_span import native as check_angular_costs
from ring_split_uniform_span import nonnegative


def check_native(model, exact=False):
    check = check_sympy if exact else check_arb
    check_angular_costs(model, exact)
    H = model.horizon
    end = len(model.rods) - 1
    residues = model.endpoint_residues()
    P0, P, r0, r, q0, q = [f * residues[i] for i, f in
                            [(0, -2), (1, 2), (2, -2), (3, 2), (-2, -2), (-1, 2)]]
    s = model.z[1]
    d, Y = model.z[H - 1:H + 1]
    Z = model.z[-1]
    l, W, e = d - s, Z - d, Z - Y
    beta, alpha = model.rods[0].upper[0], -model.rods[-1].lower[0]
    j = model.spins[0]
    E0, U = Y * P0 * beta**2, W * q * alpha**2
    E = sum((Y - i) * b for i, b in model.time_measure('right'))
    M = sum((w - d) * b for w, b in model.time_measure('left'))

    # The right native frame has lower time reading -alpha.
    N, remote = 0, 0
    for i, w in enumerate(model.z):
        block = model.adapted(end, w, i)
        if H <= i < end - 1:
            shifted = block[0, 0] + 2 * alpha * block[0, 2] + alpha**2 * block[2, 2]
            N += (w - d) / (Z - w) * shifted
        if i < H - 1:
            remote += (d - w) / (Z - w) * block[2, 2]
    check(N - (1 - alpha**2 + alpha**2 * remote - W * (1 - 1 / (q0 * q))))
    nonnegative(N, exact)
    nonnegative(e * (M - U) * N - (M - alpha * j)**2, exact)
    assert N < 1 / (1 + q * alpha**2)
    t, a, u, y = l / d, s / d, W / d, W / (l + W)
    theta = (1 + u) * (1 - y)
    check(theta - (1 - a * y))
    B = sum(d * (w - d) * b / w for w, b in model.time_measure('left'))
    Bs = sum(l * (w - d) * b / (w - s) for w, b in model.time_measure('left'))
    check(d**2 * P0 * P - d**2 - d - B)
    check(l**2 * r0 * r - l**2 - l - Bs)
    nonnegative(Bs - theta * B, exact)
    assert e * W * q0 * q > W + y * (E - E0) + W / Z * E0
    nonnegative(Y * (l + W) - Z * (Y - s), exact)
    assert 0 < t < 1 and 0 < theta <= 1


def check_algebra():
    g, G, d, t, y = sp.symbols('g G d t y')
    a, l = 1 - t, t * d
    theta = 1 - a * y
    B, Bs = g**2 + d * (2 * g - 1), G**2 + l * (2 * G - 1)
    rem = a * (y * g**2 + d * (1 - 2 * g) * (1 - y))
    assert sp.expand((g - G) * (g + G + 2 * l) + Bs - theta * B - rem) == 0
    b, v = sp.symbols('b v')
    assert sp.expand(1 - v * (2 - v) - (1 - v)**2) == 0
    assert sp.expand((1 - b**2) + b**2 - 1) == 0


if __name__ == '__main__':
    from general_balanced_corner_controls import alternating
    from general_rod_system import verify_signed
    from ring_family import balanced_ring, two_spin_control
    from ring_native_reversal import reverse
    from ring_seven_projection_gap import positive_control
    from ring_split_first_time import rotating_eight
    from ring_split_horizon_time_projection import control
    from ring_target_lattice import rational_frame_witness

    check_algebra()
    for key in ('2,-1,-1', '2,-1,0'):
        check_native(control('three', key))
    check_native(positive_control())
    check_native(rotating_eight())
    Q = sp.Rational
    check_native(alternating((Q(1,5), Q(2,7), Q(3,8), Q(4,9)),
                             (Q(2,9), Q(5,8), Q(4,11))), exact=True)
    for model in (balanced_ring(Q(1,2), Q(25,12)), two_spin_control()):
        verify_signed(model)
        assert not any(model.balance()) and len(model.axis_corners()) == 1
    for model in (reverse(balanced_ring(Q(1,2), Q(25,12))), rational_frame_witness()):
        verify_signed(model)
        assert all(b == 0 for _, b in model.time_measure('left'))
