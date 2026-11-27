"""Verify the upper horizon residue on the exceptional fiber from notes/n1-horizon-sign.md."""

import sympy as sp

from lens_system import f0, f1, j1, j2, lam_d, n, w1, w2
from residues import residues


def check_horizon_sign():
    w, v, k = sp.symbols("w v k", nonzero=True)
    u = w**2
    q = u*v
    B = k*(u-q)
    X = 1 + (q-u)/B
    d = (q-1)*(1+X)
    point = {n: 1, lam_d: d, j1: (q+B)/w, j2: -B/w, w1: w,
             f0: w-1/w, f1: -d, w2: w-1/w+X/w}
    upper = residues()["H+"].subs(point, simultaneous=True)
    p0 = (1-k)**2*(1+v-k)
    pm = k**3+(1-2*k)*((2-v)*(1-k)+v*(1-v))
    p1 = (1-2*k)*(1-v)*(1-k-k**2)
    multiplier = 2*k**2*u*v*(1-2*k)*(1-u*v)
    assert sp.cancel(multiplier*upper + (1-u)**2*p0 + u*(1-u)*pm + u**2*p1) == 0


if __name__ == "__main__":
    check_horizon_sign()
    print("Exact sign identity for the upper horizon residue on the exceptional fiber passed.")
