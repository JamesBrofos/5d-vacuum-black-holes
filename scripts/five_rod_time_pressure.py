"""Verify the left time-pole identity and the sign controls in the original matrices."""

import sympy as sp

from five_rod_system import RodSystem, five


def check():
    n, d, e, j, k, w, v, f, x, g, t = sp.symbols("n d e j k w v f x g t")
    rod = five(n, d, e, j, k, w, v, f, x, g, t)
    twice_left = rod.adapted(0, rod.z[0], pole=0)[2, 2]
    skew = rod.symmetry()[1]
    assert sp.cancel(rod.h*(skew + twice_left*(v-f-g)) + k) == 0

    q = sp.Rational
    mp = RodSystem((), (), (), (q(9,35), -q(16,35)), (q(1,3), -q(1,2)))
    assert mp.h == q(24,35) and mp.endpoint_residues()[0] == -q(2,3)
    assert not any(mp.symmetry())
    assert 2*mp.h*mp.endpoint_residues()[0]*(-q(1,2)) == q(16,35)

    for winding, ld, le, xd, te in [(2, 1, 1, -q(1,2), 0),
                                      (0, q(1,6), q(1,2), -q(1,12), q(1,6))]:
        p = five(*map(q, (winding, ld, le, 0, 0, 0, 0, 0, xd, 0, te)))
        assert not any(p.symmetry()) and not any(p.lower_gauges())
        _, _, _, _, dp, em, ep, rm = p.endpoint_residues()
        assert -4*dp*em == 1+1/q(ld)
        assert -4*ep*rm == 1+1/q(ld+le)

    p = five(*map(q, (2, 1, 1, 0, 1, 0, 0, 1, -q(1,2), 0, 0)))
    assert p.h == 1 and p.endpoint_residues()[0] < 0
    assert p.rods[0].upper[0] == -1 and p.symmetry()[1] != 0


if __name__ == "__main__":
    check()
    print("Left time skew, both static pressures, rotating control and failure control verified.")
