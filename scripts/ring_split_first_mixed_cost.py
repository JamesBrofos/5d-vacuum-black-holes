"""Native mixed first-turn identity with both horizon poles removed."""

import sympy as sp
from flint import arb

from general_index_form import mixed, mixed_rows
from ring_exterior_duality import check_arb, check_sympy


def verify(model, exact=False):
    check = check_sympy if exact else check_arb
    zero = sp.S.Zero if exact else arb(0)
    first, second, *_ = model.left_axes
    assert first.direction == (1, 0) and first.complement == (0, 1)
    c, n = second.direction
    assert n == 1
    H = model.horizon
    s = model.z[1]
    d, Y = model.z[H-1:H+1]
    ell = d-s
    p = model.endpoint_residues()
    P0, P, r0, r = -2*p[0], 2*p[1], -2*p[2], 2*p[3]
    z = first.f1/s
    w = c-z
    beta = model.rods[0].upper[0]
    tau = first.f0-beta*z
    m_s = (Y-s)*r0*tau
    sigma, j2 = model.spins
    time = (0, model.rods[0].inverse[0])
    directions = (1, c, -1)
    angular = [(i, model.rods[i].inverse[2]) for i in range(3)]
    phi = s**2*(1-z*z)+(P*z*z-P0)*d*Y+(r-r0*w*w)*ell*(Y-s)
    left_time = zero
    left_angular = zero
    right_angular = zero
    cross = zero
    left_mass = zero
    for i, node in enumerate(model.z):
        if i in (0, 1, H-1, H):
            continue
        weight = (d-node)*(Y-node)
        derivative = -sum(directions[a]*directions[b]*mixed(model,a,b,node,i)
                          for a in range(3) for b in range(3))
        if i > H:
            right_angular += weight*derivative
            continue
        angular_time = -sum(v*mixed_rows(model, time, row, node, i)
                            for v, row in zip(directions, angular))
        time_square = -mixed_rows(model, time, time, node, i)
        check(angular_time**2-time_square*derivative)
        left_mass += (Y-node)*time_square
        left_time += weight*time_square
        left_angular += weight*derivative
        cross += weight*angular_time

    check(phi-left_angular-right_angular)
    defect = d*Y*P0*beta-s*(j2+z*sigma)+ell*w*m_s
    check(defect+cross)
    # The unweighted summands contain signed time/angular products. Their
    # two-dimensional Gram minors and the entire opposite angular cost do not.
    slack = left_time*phi-defect**2
    if exact:
        assert slack >= 0
    elif left_time.contains(0):
        check(slack)
    else:
        assert slack > 0
        assert left_time > 0 and right_angular > 0
    print(f"{len(model.rods)} rods, second generator {second.direction}, "
          f"first mixed defect {defect}, angular cost on opposite rods {right_angular}")
    # Combine the s-pole with the rest of the left ordinary time mass. Keep
    # the opposite angular cost explicitly subtracted in the combined bound.
    V = (Y-s)*r0*tau*tau
    angle = ell*ell*(Y-s)*r0*w*w + ell*(phi-right_angular)
    combined_slack = (V+left_mass)*angle-(d*Y*P0*beta-s*(j2+z*sigma))**2
    if exact:
        assert combined_slack >= 0
    elif combined_slack.contains(0):
        check(combined_slack)
    else:
        assert combined_slack > 0


if __name__ == "__main__":
    from general_balanced_corner_controls import alternating
    from general_rod_system import verify_signed
    from ring_family import balanced_ring, two_spin_control
    from ring_split_first_time import rotating_eight
    from ring_split_horizon_time_projection import control
    from ring_seven_projection_gap import positive_control
    for key in ("2,-1,-1", "2,-1,0"):
        verify(control("three", key))
    verify(positive_control())
    verify(rotating_eight())
    Q = sp.Rational
    verify(alternating((Q(1,5),Q(2,7),Q(3,8),Q(4,9)),
                       (Q(2,9),Q(5,8),Q(4,11))), exact=True)
    for model in (balanced_ring(Q(1,2), Q(25,12)), two_spin_control()):
        verify_signed(model)
        assert not any(model.balance()) and len(model.axis_corners()) == 1
