"""Check the mixed Ernst charge coefficients against direct five-rod products."""

import numpy as np
import sympy as sp

from five_rod_system import five


def coefficients(model):
    us = [np.outer(rod.basis @ np.array([-rod.upper[0], -rod.upper[1], length]), rod.inverse[2])
          for rod, length in zip(model.rods[1:-1], model.lengths)]
    S = sum(us)
    T = sum(z*U for z,U in zip(model.z[1:],us)) + us[0]@us[1] + us[0]@us[2] + us[1]@us[2]
    assert sp.expand(S[0,2] - model.rods[0].upper[0]) == 0
    assert sp.expand(S[0,1] + model.rods[-1].lower[0]) == 0
    return T[0,2]-S[0,2]*S[2,2], (S@S-T)[0,1]-S[0,1]*S[1,1]+model.z[-1]*S[0,1]


def main():
    y = sp.Symbol("y")
    q = sp.Rational
    coefficients(five(*sp.symbols("n d e j k w v f x g t")))
    for values in [(2,1,1,0,0,0,0,0,-q(1,2),0,0), (0,1,1,1,0,0,0,0,0,0,0),
                   (3,q(1,3),q(2,5),q(3,4),-q(1,3),0,q(1,5),1,q(1,3),-1,0)]:
        model = five(*map(q,values))
        charges = coefficients(model)
        for i,rod in enumerate((0,4)):
            F = model.adapted(rod, y)
            top = F[2,0] if rod==0 else F[0,2]
            assert sp.limit(sp.cancel(y*top/F[2,2]),y, -sp.oo if rod==0 else sp.oo) == -charges[i]
        if values[0]==2:
            assert charges==(0,0)
        if values[0]==0:
            assert charges[1]!=values[3]
        print("winding", values[0], "negative doubled-coordinate coefficients",charges)


if __name__ == "__main__":
    main()
