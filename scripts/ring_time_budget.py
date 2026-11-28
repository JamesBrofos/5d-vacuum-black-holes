"""Distance-weighted exterior time residues and the mixed ring row, in doubled coordinates."""
import sympy as sp

from general_balanced_corner_controls import alternating
from general_index_form import mixed
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control


def zero(value):
    assert not sp.sympify(value).has(sp.Float)
    assert sp.cancel(value) == 0


def check_time_budget(model, signed):
    if signed:
        verify_signed(model)
    i = model.horizon
    a, b = model.z[i-1:i+1]
    first = model.time_measure("right")
    last = model.time_measure("left")
    j1, j2 = model.spins

    def time_pair(rod):
        return rod.f0 * (j1*rod.direction[0] + j2*rod.direction[1])

    m = sum((b-x)*weight for x, weight in first)
    n = sum((x-a)*weight for x, weight in last)
    zero(m - j2*model.rods[0].upper[0] - sum(map(time_pair, model.left_axes)))
    zero(n + j1*model.rods[-1].lower[0] - sum(map(time_pair, model.right_axes)))
    zero(m + n - (1-model.h))
    y = sp.Symbol("y")
    d_left = model.adapted(0, y)[0, 0]
    d_right = model.adapted(len(model.rods)-1, y)[0, 0]
    zero(sp.limit(y**2*(d_left-1-1/y), y, sp.oo) - b - m)
    zero(sp.limit(y**2*(d_right-1+1/y), y, sp.oo) + a - n)
    if signed:
        assert 0 <= m <= 1-model.h and 0 <= n <= 1-model.h
        for idx in model.axis_corners():
            x = model.z[idx]
            side, s = ("right", x-b) if x > b else ("left", a-x)
            p = model.pressure(x, side)
            assert 1+1/s <= p <= 1+1/s+(1-model.h)/(s*(s+model.h))
    return m, n


def check_mixed_ring(model):
    i = model.horizon
    left, right = i-1, i+1
    v = tuple(model.rods[left].inverse[2, 1:])
    assert v == tuple(model.rods[right].inverse[2, 1:])
    assert sum(j*x for j,x in zip(model.spins,v)) == 0
    a, b = model.z[i-1:i+1]
    y = sp.Symbol("y")
    f = sp.cancel(mixed(model, left, right, y))
    zero((y-a)*mixed(model, left, left, y) - (y-b)*f)
    zero((y-b)*mixed(model, right, right, y) - (y-a)*f)
    residues = model.endpoint_residues()
    zero(model.h*f.subs(y,a) + 2*residues[2*i-2])
    zero(model.h*f.subs(y,b) - 2*residues[2*i+1])
    mass = [mixed(model,left,right,x,t) for t,x in enumerate(model.z)]
    assert mass[i-1] == mass[i] == 0
    assert all(w >= 0 for w in mass[:i-1]) and all(w <= 0 for w in mass[i+1:])
    zero(sum(mass) - (v[0]**2 - v[1]**2))
    if len(model.left_axes) == 1 and v == (1,0):
        d = a
        e = model.right_axes[0].length
        p = 2*residues[1]
        q = -2*residues[2*(i+1)]
        zero(mass[0] - d*p/(d+model.h))
        zero(mass[i+1] + e*q/(e+model.h))
        assert 1 + e*q/(e+model.h) <= d*p/(d+model.h)
    return mass


def check_scalar_bound():
    p, q, t = sp.symbols("P Q t")
    u, v = p-1+p/(q-1), q-1+q/(p-1)
    g = t-1+t/(t-1)
    mean = (p+q)/2
    zero(u+v-2*g.subs(t,mean)
         -(p-q)**2*(p+q-1)/((p-1)*(q-1)*(p+q-2)))
    s, k = 1/(p+1)+1/(q+1), (p-1)*(q-1)
    zero(u/(p*p-1)+v/(q*q-1) - s - (2-s)/k)
    zero(2/(t+1)+(2-2/(t+1))/(t-1)**2-2*g/(t*t-1))
    quartic = (1+2*g+20*(2*g/(t*t-1)-1))*(t-1)**2*(t+1)
    zero(quartic-2*(t**2-sp.Rational(21,4)*t+sp.Rational(19,21))**2
         -sp.Rational(43,168)*t**2-sp.Rational(7657,441))


def main():
    check_scalar_bound()
    q = sp.Rational
    single = balanced_ring(q(1,2), q(3,4)+q(4,3))
    signed = [single, two_spin_control(1,1), two_spin_control(-1,1),
              two_spin_control(1,-1), two_spin_control(-1,-1),
              alternating([q(1,3)],[q(2,5),q(5,9)]),
              alternating([q(1,4),q(2,7)],[q(2,5)]),
              alternating([],[q(2,5),q(3,7),q(2,9)])]
    rotating_split = GeneralRodSystem(
        [Axis((1,0),(0,1),q(9,25),q(1,5),0)],
        [Axis((0,1),(1,0),q(1),0,0)], (q(1),q(0)),(q(4,5),q(0)))
    assert check_time_budget(rotating_split, True) == (q(1,5),q(3,5))
    # Rotate an arbitrary split set of native jumps away from the solution variety.
    # The two second-coefficient identities still apply, while sign bounds need Signed.
    offshell = GeneralRodSystem(
        [Axis((1,2),(0,1),q(2,3),q(1,3),q(2,7))],
        [Axis((2,1),(1,0),q(3,4),q(-2,5),q(1,6))],
        (q(1,3),q(1,6)),(q(2,3),q(-2,3)))
    for model in signed:
        print("signed budget", len(model.rods), check_time_budget(model,True))
    print("off-shell coefficient check", check_time_budget(offshell,False))
    for model in [single, *signed[5:]]:
        print("mixed masses", len(model.rods), check_mixed_ring(model))


if __name__ == "__main__":
    main()
