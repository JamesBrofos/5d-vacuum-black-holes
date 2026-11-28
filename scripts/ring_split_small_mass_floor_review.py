"""Independent LT pole, weighted-return and scalar checks of the split mass floor."""

from fractions import Fraction as F
from itertools import combinations
from math import prod

import sympy as sp
from flint import arb

from general_rod_system import Axis, GeneralRodSystem
from ring_seven_projection_gap_review import balanced_controls, interpolate, load_control
from ring_split_first_mixed_cost_review import four_plus_one, reverse_time
from ring_split_first_time import rotating_eight


def zero(value):
    assert value.contains(0) and abs(value) < arb("1e-34"), value


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def square(x):
    # Multiplication includes zero-containing balls in the domain.
    return x*x


def reflect_first_spin(model):
    """Change the sign of physical R, preserving positive signs of the exterior lines."""
    def axis(old):
        p, n = old.direction
        m, q = old.complement
        orientation = -1 if (p, n) == (1, 0) else 1
        return Axis((-orientation*p, orientation*n), (-m, q), old.length,
                    orientation*old.f0, orientation*old.f1)

    j1, j2 = model.spins
    w1, w2 = model.velocities
    return GeneralRodSystem(list(map(axis, model.left_axes)), list(map(axis, model.right_axes)),
                            (-j1, j2), (-w1, w2))


def verify_poles(model):
    """Interpolate ordinary spectral values, including a pivot on every upper column."""
    nodes = model.z
    H, last = model.horizon, len(nodes)
    tL, L, A, R, tR = (0, 0), (0, 2), (1, 2), (last, 2), (last, 0)
    j1, j2 = model.spins
    s, d, Y, Z = nodes[1], nodes[H-1], nodes[H], nodes[-1]
    h, ell = Y-d, d-s
    ids = [i for i in range(last) if i != H]
    pairs = {(R, R), (tR, tR), (A, R)}
    for i in ids:
        own = (i, 2)
        for row in (tL, L, A, own, (i+1, 2)):
            pairs.add(tuple(sorted((row, own))))
        pairs.add(((i+1, 2), (i+1, 2)))
    poles = interpolate(model, sorted(pairs))

    def get(j, k, i):
        return poles[tuple(sorted((j, k)))][i]

    # The upper native pivot is strictly negative at every retained pole, even if
    # the time or the first-axis angular reading vanishes there.
    u, b, pivots = [], [[], []], []
    for i in ids:
        own = (i, 2)
        pivot = -get(own, own, i)
        assert pivot > 0
        root = pivot.sqrt()
        pivots.append(pivot)
        u.append(-get(tL, own, i)/root)
        for angular, amps in zip((L, A), b):
            amps.append(-get(angular, own, i)/root)
    first = model.left_axes[0]
    assert first.direction == (1, 0) and first.complement == (0, 1)
    z = first.f1/s
    tau = first.f0-model.rods[0].upper[0]*z
    P, outgoing = get(A, A, 0), pivots[1]
    assert P > 1
    Q = 1/(P-1)
    zero(u[1]/outgoing.sqrt()-tau)
    zero(b[0][1]/outgoing.sqrt()+z)
    zero(b[1][1]/outgoing.sqrt()-1)
    for j, i in enumerate(ids):
        if i > H:
            zero(u[j])

    left = [(Y-nodes[i])*square(u[k]) for k, i in enumerate(ids) if i < H]
    right = [(nodes[i]-d)*get(tR, tR, i) for i in range(H, last)]
    E, M = sum(left), sum(right)
    zero(E+M+h-1)
    DL = E**2-j2**2+sum((Y-nodes[i])*mass for i, mass in enumerate(left))
    DR = M**2-j1**2+sum((nodes[H+k]-d)*mass for k, mass in enumerate(right))
    zero(DL-DR)

    norms = (1, P-1)
    coeff = [dot(u, arm)/(1+dot(u, u)) for arm in b]
    rows = [[k, *(a-k*clock for a, clock in zip(arm, u))] for k, arm in zip(coeff, b)]
    for i, j in ((0, 0), (0, 1), (1, 1)):
        zero(dot(rows[i], rows[j])-(norms[i] if i == j else 0))
    selector = [u[1]/outgoing.sqrt(), *(arb(i == 1)/outgoing.sqrt() for i in ids)]
    spin = [E, *((Y-nodes[i])*clock for i, clock in zip(ids, u))]
    for v, expected in ((selector, (-z, 1)), (spin, (j2, j1))):
        for row, component in zip(rows, expected):
            zero(dot(row, v)-component)
    def residual(v):
        weights = [dot(row, v)/n for row, n in zip(rows, norms)]
        return [v[i]-sum(w*row[i] for w, row in zip(weights, rows)) for i in range(len(v))]
    sel, full = residual(selector), residual(spin)
    c = tau*(E+Y-s)+z*j2-Q*j1
    angular = tau**2-z**2+1/outgoing-Q
    spin_norm = DL-Q*j1**2
    zero(dot(sel, sel)-angular)
    zero(dot(full, full)-spin_norm)
    zero(dot(sel, full)-c)
    gram = angular*spin_norm-c*c
    zero(gram-sum(square(sel[i]*full[j]-sel[j]*full[i])
                  for i, j in combinations(range(len(sel)), 2)))
    assert gram > 0

    # The return has one joint lower square at zero. Each later mixed residue
    # vanishes because A is before the pole and R is after it.
    zero(get(A, R, 0)-1)
    zero(get(R, R, 0)-1/P)
    for i in range(1, last):
        zero(get(A, R, i))
    def angular_return(i):
        return get(A, A, i)+get(R, R, i)-2*get(A, R, i)
    zero(sum(angular_return(i) for i in range(last)))
    zero(sum(x*angular_return(i) for i, x in enumerate(nodes)))
    left_lower = sum((Y-nodes[i])*get(R, R, i) for i in range(1, H-1))
    lower_horizon_R = -h*get(R, R, H-1)
    opposite_A = -sum((nodes[i]-Y)*get(A, A, i) for i in range(H+1, last))
    opposite_R = sum((nodes[i]-Y)*get(R, R, i) for i in range(H+1, last))
    tail = -sum((Y-nodes[i])*get(A, A, i) for i in range(2, H))
    zero(tail-(Y*(P-1)**2/P-(Y-s)*outgoing+left_lower-lower_horizon_R+opposite_A-opposite_R))
    assert sum(get(R, R, i) for i in range(1, H-1)) < 1
    assert -sum(get(A, A, i) for i in range(H+1, last)) < P-1
    assert Z*P-ell*outgoing > tail and opposite_R > 0
    m = (Y-s)*outgoing*tau
    zero(j1-m-sum((Y-nodes[i])*u[i]*b[1][i] for i in range(2, H)))
    slack = sum(left[2:])*tail-square(j1-m)
    pair_slack = sum((Y-nodes[i])*(Y-nodes[j])*square(u[i]*b[1][j]-u[j]*b[1][i])
                     for i, j in combinations(range(2, H), 2))
    zero(slack-pair_slack)
    if len(model.left_axes) >= 4:
        assert slack > 0 and all(mass > 0 for mass in left[2:-1])
    if len(model.right_axes) > 1:
        assert all(mass > 0 for mass in right[1:-1])

    # Keep the actual two unequal incident pivots at each ordinary node.
    p2 = d*d*pivots[0]*P
    l2 = ell*ell*outgoing*get((2, 2), (2, 2), 1)
    for squared, distance in ((p2, d), (l2, ell)):
        zero(squared-distance**2-distance-sum(
            distance*mass/(distance+nodes[i]-d) for i, mass in zip(range(H, last), right)))
    zero(p2-l2-s*(d+ell+1)-sum(
        s*(nodes[i]-d)*mass/(nodes[i]*(nodes[i]-s)) for i, mass in zip(range(H, last), right)))
    return gram, slack, lower_horizon_R, left[-1], right[0], z, tau


def exact_static():
    """Evaluate the three physical lines of the diagonal ten-rod LT product."""
    lengths = [F(1, 5), F(2, 7), F(3, 8), F(4, 9), F(1), F(2, 9), F(5, 8), F(4, 11)]
    nodes = [F(0)]
    for length in lengths:
        nodes.append(nodes[-1]+length)
    dirs = (2, 1, 2, 1, 2, 0, 2, 1, 2, 1)
    def poles(i, j, line):
        # Each native X entry on this physical line is y-node or -1.
        power = [(int(after == line)-int(before == line))*(int(k >= j)-int(k < i))
                 for k, (before, after) in enumerate(zip(dirs, dirs[1:]))]
        sign = -(-1, 1, -1)[line]*(-1)**sum(abs(e) for e in power)
        return [sign*prod((x-nodes[k])**power[k] for k in range(len(nodes)) if k != p)
                if power[p] == -1 else F(0) for p, x in enumerate(nodes)]
    A, R, AR = poles(1, 1, 1), poles(9, 9, 1), poles(1, 9, 1)
    tL, tR = poles(0, 0, 0), poles(9, 9, 0)
    assert all(v == 0 for v in tL[:5]+tR[5:])
    Y, d, s = nodes[5], nodes[4], nodes[1]
    P, outgoing = A[0], -A[1]
    assert AR == [1]+[0]*8 and R[0] == 1/P
    joint = [a+r-2*c for a, r, c in zip(A, R, AR)]
    assert sum(joint) == dot(nodes, joint) == 0
    tail = -sum((Y-nodes[i])*A[i] for i in (2, 3, 4))
    reverse = sum((Y-nodes[i])*R[i] for i in (1, 2, 3))
    right = sum((x-Y)*(a+r) for x, a, r in zip(nodes[6:], A[6:], R[6:]))
    assert tail == Y*(P-1)**2/P-(Y-s)*outgoing+reverse+(Y-d)*R[4]-right
    assert 0 < tail < nodes[-1]*P-(d-s)*outgoing
    assert sum(R[1:4]) < 1 and -sum(A[6:]) < P-1
    print("Static ten-rod tail cost", tail)


def scalar():
    """Independent rational ceilings, with the two pressure identities cleared symbolically."""
    m = F(1, 10**60)
    B = F(49, 50)
    # W < M/7, hence Y/E-d < (9/7)M/E; apply (2) with sqrt(1+Y/E) < 3/2.
    assert 1-F(8, 7)*m > B
    assert F(9, 7)/B < F(3, 2)
    assert 2+F(3, 2)*m < F(3, 2)**2
    assert F(3, 2)+12/B+16*m/B**2 < 14
    # D < d+14M yields d^3 < Mp(p+15d) < 34M by the outer pressure.
    d, p, a, rho = sp.symbols("d p a rho")
    t = 1-a
    assert sp.cancel(d/(p-d)-(p+d)/((p*p-d*d)/d)) == 0
    assert sp.cancel(1/(1+rho)-(1-rho)-rho**2/(1+rho)) == 0
    assert sp.cancel(1/(1+rho)-t/(t+rho)-a*rho/((1+rho)*(t+rho))) == 0
    assert sp.expand(d**2-(d*t)**2-a*(1+t)*d**2) == 0
    assert 34*m < F(4, 10**20)**3
    assert 2*F(4, 10**20)+m < F(3, 10**10)**2
    g = F(6, 10**10)
    assert g < F(1, 40000)**2 and 2*(g+F(1, 40000)) < F(1, 10000)
    # Linear third moment, including the reflected and unreflected horizon masses.
    assert 1-4*m > (F(1, 2)+2*m)**2
    assert 12/B < 13 and 2/B < 3
    assert 2*m < 1 and 39+6*m < 40
    assert F(1, 9) < F(1, 8) and 4*m < F(1, 144)
    assert 40*F(1, 10000)+6*m < F(1, 16) and (F(1, 3)-F(1, 12))**2 == F(1, 16)


def stronger_scalar():
    """A second use of the mixed bound after x < 13M, proposed in the review."""
    m, B = F(1, 10**9), F(49, 50)
    assert 1-F(8, 7)*m > B and F(9, 7)/B < F(3, 2)
    assert 2+F(3, 2)*m < F(3, 2)**2 and F(3, 2)+12/B+16*m/B**2 < 14
    assert 34*m < F(1, 300)**3
    assert F(1, 300)**2+F(1, 300)+m < F(3, 50)**2
    assert 1-4*m > (F(99, 100)+2*m)**2
    assert F(3, 25) < F(7, 20)**2
    assert (F(3, 25)+F(7, 20))/F(99, 100) < F(1, 2)
    assert 13*F(3, 50) < 1 and m+2 < F(9, 4) and 12/B < 13 and 2/B < 3
    assert m < F(1, 30000)**2
    assert (F(1, 10000)+F(1, 100))/F(99, 100) < F(1, 90)
    assert 13+32*m < 14
    assert 1/(1+6*m*m) > F(49, 50)**2 and 4*m < F(1, 100)**2
    assert F(14, 90)+6*m < (F(49, 100)-F(1, 100))**2


if __name__ == "__main__":
    scalar()
    stronger_scalar()
    exact_static()
    for sheet in ("negative", "zero", "positive"):
        model = load_control(sheet)
        result = verify_poles(model)
        if sheet == "zero":
            for atom in result[3:5]:
                zero(atom)
        else:
            assert all(atom > 0 for atom in result[3:5])
        print(sheet, "selector Gram", result[0].str(9), "tail slack", result[1].str(9))
    eight = rotating_eight()
    for model in (eight, four_plus_one()):
        measured = verify_poles(model)
        assert all(val > 0 for val in measured[:5])
        print(f"{len(model.left_axes)}+{len(model.right_axes)} selector, tail, lower reverse cost",
              *(x.str(9) for x in measured[:3]))
        if len(model.left_axes) == 4:
            for conjugate, zs, ts in ((reflect_first_spin(model), -1, -1),
                                      (reverse_time(model), 1, -1),
                                      (reverse_time(reflect_first_spin(model)), -1, 1)):
                other = verify_poles(conjugate)
                for x, y in zip(measured[:5], other[:5]):
                    zero(x-y)
                zero(other[-2]-zs*measured[-2])
                zero(other[-1]-ts*measured[-1])
    balanced_controls()
    from ring_native_reversal import reverse
    from ring_family import balanced_ring
    from general_rod_system import verify_signed
    ring = reverse(balanced_ring(sp.Rational(1, 2), sp.Rational(25, 12)))
    verify_signed(ring)
    assert not any(ring.balance()) and all(v == 0 for _, v in ring.time_measure("left"))
    print("Mass floor scalar implications, native sign conjugations and boundary controls passed.")
