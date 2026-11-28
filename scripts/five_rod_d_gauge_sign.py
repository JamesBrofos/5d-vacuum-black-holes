"""Verify the singly spinning D-gauge cofactor in the original endpoint matrices."""

import sympy as sp

from five_rod_system import five


def identities():
    n, d, e, j, w, v, f, x, g, t = sp.symbols("n d e j w v f x g t")
    system = five(n, d, e, j, sp.S.Zero, w, v, f, x, g, t)
    h, s = system.h, d + e
    Y, Z = d + h, s + h
    L = d*t + (d+t)*x
    left, _, _, lower_D, *_ = system.endpoint_residues()
    G = system.lower_gauges()[3]
    assert sp.cancel(2*h*L*lower_D - h*(d+t)*G + d*n*s) == 0
    assert sp.cancel(2*Y*Z*left + h*Y - n*Y*(x+t) + h*t - n*t*x) == 0


def controls():
    q = sp.Rational
    for n, d, e, x, t in [(2,q(1),q(1),-q(1,2),0),
                           (0,q(1,6),q(1,2),-q(1,12),q(1,6))]:
        system = five(n, d, e, q(0), q(0), q(0), q(0), q(0), x, q(0), q(t))
        assert list(system.symmetry()) == [0]*12
        assert list(system.lower_gauges()) == [0]*6
        residues = system.endpoint_residues()
        assert all(s*r > 0 for s,r in zip((-1,-1,1,1,-1,1,-1,1),residues))
        L = d*t+(d+t)*x
        assert 2*system.h*L*residues[3] == -d*n*(d+e)
        print(f"n={n}, L={L}, lower D residue={residues[3]}")


if __name__ == "__main__":
    identities()
    controls()
