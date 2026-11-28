"""Independent native pressure, angular return and scalar checks of the span bound."""

from fractions import Fraction as Q
from itertools import accumulate, combinations
from math import prod

import sympy as sp
from flint import arb

from general_rod_system import verify_signed
from ring_family import balanced_ring
from ring_seven_projection_gap_review import balanced_controls, interpolate, load_control
from ring_split_first_mixed_cost_review import four_plus_one, reverse_time
from ring_split_first_time import rotating_eight


def zero(value):
    assert value.contains(0) and abs(value) < arb("1e-32"), value


def native(model):
    """Read signed residues directly by interpolation of LT (106), (119)."""
    nodes = model.z
    H, N = model.horizon, len(nodes)
    s, d, Y, Z = nodes[1], nodes[H-1], nodes[H], nodes[-1]
    ell, h, W, e = d-s, Y-d, Z-d, Z-Y
    left, right = range(H), range(H, N)
    after = range(H, N-1)
    inside, outside = range(1, H-1), range(H+1, N)
    tL, L, A, C = (0, 0), (0, 2), (1, 2), (2, 2)
    last_axis, tR, R = (N-1, 2), (N, 0), (N, 2)
    pairs = [(v, v) for v in (tL, L, A, C, last_axis, tR, R)]
    pairs += [(tL, A), (tL, L), (A, R), (tR, R)]
    raw = interpolate(model, pairs)
    a, r, joint = raw[A, A], raw[R, R], raw[A, R]
    tl, tr, ta, ra = raw[tL, tL], raw[tR, tR], raw[tL, A], raw[tR, R]
    P0, P, inner, inner_in = -raw[L, L][0], a[0], -a[1], raw[C, C][1]
    terminal_out, q = -raw[last_axis, last_axis][-1], r[-1]
    beta, alpha = model.rods[0].upper[0], -model.rods[-1].lower[0]
    j1, j2 = model.spins
    assert all(x > 0 for x in (P0, P-1, inner, inner_in, terminal_out, q))
    E_i = [-(Y-nodes[i])*tl[i] for i in left]
    M_w = [(nodes[i]-d)*tr[i] for i in right]
    E, M = sum(E_i), sum(M_w)
    if len(model.left_axes) == 4:
        assert all(mass > 0 for mass in E_i[2:-1])
    zero(E+M+h-1)
    zero(E_i[0]-Y*P0*beta**2)
    zero(M_w[-1]-W*q*alpha**2)
    zero(j1+sum((Y-nodes[i])*ta[i] for i in left))
    zero(j2+sum((Y-nodes[i])*raw[tL, L][i] for i in left))
    zero(j1+sum((nodes[i]-d)*ra[i] for i in right))
    zero(ra[-1]+q*alpha)
    zero(E**2-j2**2+sum((Y-nodes[i])*mass for i, mass in zip(left, E_i))
         -(M**2-j1**2+sum((nodes[i]-d)*mass for i, mass in zip(right, M_w))))

    # The two rows at zero lie on one lower column. The two rows at Y lie on
    # separate positive columns. Only the R column contributes to its spin.
    zero(joint[0]-1)
    zero(r[0]-1/P)
    for v in joint[1:]:
        zero(v)
    z0 = [aa+rr-2*ar for aa, rr, ar in zip(a, r, joint)]
    zero(sum(z0))
    zero(sum(x*z for x, z in zip(nodes, z0)))
    tail = sum((nodes[i]-d)*r[i] for i in after)
    near = sum((d-nodes[i])*r[i] for i in inside)
    far = sum((nodes[i]-d)*(-a[i]) for i in outside)
    other_left = sum((d-nodes[i])*(-a[i]) for i in range(2, H-1))
    base = d*(P-1)**2/P-ell*inner-W*q
    zero(tail-(base+near+far-h*a[H]-other_left))
    left_norm = 1-sum(r[i] for i in inside)
    right_norm = P-1+sum(a[i] for i in outside)
    assert left_norm > 0 and right_norm > 0 and h*a[H] > 0
    cap = base+ell+W*(P-1)
    zero(cap-tail-ell*left_norm-W*right_norm-h*a[H]-other_left
         -sum((nodes[i]-s)*r[i] for i in inside)
         -sum((Z-nodes[i])*(-a[i]) for i in outside))
    assert cap > tail
    assert (d+W)*P-ell*inner-W*q > cap

    # The right spin has no additional unweighted mixed term. Lagrange's
    # identity tests the whole Cauchy slack for unequal measured pivots.
    for i in right:
        zero(tr[i]*r[i]-ra[i]**2)
    slack = (M-M_w[-1])*tail-(j1-W*q*alpha)**2
    zero(slack-sum((nodes[i]-d)*(nodes[k]-d)*(
        tr[i]*r[k]+tr[k]*r[i]-2*ra[i]*ra[k]) for i, k in combinations(after, 2)))
    if len(after) == 1:
        zero(slack)
    else:
        assert slack > 0 and all(v > 0 for v in M_w)
        assert arb("0.0019846544") < slack < arb("0.0019846545")

    # The upper A coefficient at zero vanishes: its actual positive diagonal
    # there is the lower residue P. The opposite A squares still cost norm.
    upper = [i for i in range(1, N) if i != H]
    zero(P-1+sum(a[i] for i in upper)+sum(ta[i] for i in upper)**2/(1-sum(tl[i] for i in left)))
    V = E-E_i[0]
    second = sum((Y-nodes[i])*E_i[i] for i in range(1, H))
    gram = (P-1)*(V**2/(1+P0*beta**2)+second)-j1**2
    relaxed = (P-1)*V*(V/(1+P0*beta**2)+Y-s)-j1**2
    assert gram > 0
    zero(relaxed-gram-(P-1)*sum((nodes[i]-s)*E_i[i] for i in range(1, H)))

    # Comparisons of the honest pressure sums before passing to any limit.
    t, u, lam = ell/d, W/d, ell/(ell+W)
    p2 = d*d*P0*P
    l2 = ell*ell*inner*inner_in
    k2 = W*W*terminal_out*q
    first = [d*mass/nodes[i] for i, mass in zip(right, M_w)]
    rho = [(nodes[i]-d)/d for i in right]
    zero(p2-d*d-d-sum(first))
    zero(l2-ell*ell-ell-sum(ell*mass/(nodes[i]-s) for i, mass in zip(right, M_w)))
    zero(l2-ell*ell-ell-(1+u)*lam*sum(first)
         -sum(weight*t*(1-t)*(u-b)/((t+b)*(t+u)) for b, weight in zip(rho, first)))
    zero(e*k2/W-W*(1+e)-sum(W*mass/(Z-nodes[i]) for i, mass in zip(left, E_i)))
    zero(e*k2/W-W*(1+e)-W/Z*E_i[0]-(1-lam)*V
         -sum(W*(nodes[i]-s)*E_i[i]/((Z-nodes[i])*(Z-s)) for i in range(1, H)))
    return tail, h*a[H], slack, gram


def scalar():
    """Check rational endpoints and the sign identities in an independent partition."""
    m, p, u, t, rho, eta, b, c = sp.symbols("m p u t rho eta b c")
    assert sp.cancel(t*(1+rho)/(t+rho)-t*(1+u)/(t+u)
                     -t*(1-t)*(u-rho)/((t+rho)*(t+u))) == 0
    assert sp.expand((1-eta)*m*m-(b*(1-m-(1+eta*u)*p)+c*(1+eta*u)*p)
                     -(m*m-b*(1-m-p)-c*p)+eta*(m*m-(b-c)*u*p)) == 0
    assert sp.cancel(u/(1+u)-u*(b-u/(1+u))-u*(1-b)) == 0
    y = sp.symbols("y")
    assert sp.cancel(1-(1+u-y)**2/(1+u)-(2*y-u-y*y/(1+u))) == 0
    cut, top = Q(3, 10), Q(1, 2)
    assert 1-cut-cut**2 > top
    assert cut < Q(11, 20)**2 and cut*Q(11, 20) == Q(33, 200)
    assert 2-Q(11, 20)-2*Q(33, 200) > Q(11, 10)
    assert 1-cut-Q(11, 20) == Q(3, 20)
    assert Q(11, 10)*Q(3, 20) == Q(33, 200)
    assert sp.expand(4*m*(1-m-m*m)-(1-m)-(1-2*m)*(2*m*m+3*m-1)) == 0
    assert 2*cut**2+3*cut-1 > 0
    mid = Q(1, 3)
    assert mid**2/(1-mid-mid**2) == Q(1, 5)
    assert (1-2*mid)/(1-mid) == top and (1-2*top)/(1-top) == 0
    assert cut > top**2 and mid < Q(3, 5)**2
    assert (1+Q(1, 5)-top)**2 < top
    assert 1-cut-top == Q(1, 5)
    assert Q(1, 5)*(Q(1, 5)+Q(3, 25)) == Q(8, 125) < cut**2

    # The increased floor uses the earlier native inequalities; work with
    # rational ceilings tighter than the strict inequalities in the note.
    m0, Emin = Q(1, 10**9), Q(49, 50)
    assert 1-Q(8, 7)*m0 > Emin
    assert Q(9, 7)/Emin < Q(3, 2) and 2+Q(3, 2)*m0 < Q(3, 2)**2
    assert Q(3, 2)+12/Emin+16*m0/Emin**2 < 14
    assert 2*(2+15) == 34 and 34*m0 < Q(1, 300)**3
    assert Q(1, 300)**2+Q(1, 300)+m0 < Q(3, 50)**2
    assert 1-4*m0 > (Q(99, 100)+2*m0)**2
    gap, g0 = Q(99, 100), Q(3, 25)
    assert g0 < Q(7, 20)**2 and (g0+Q(7, 20))/gap < top
    assert 12/Emin < 13 and 2/Emin < 3 and 13*Q(3, 50) < 1
    assert m0+2 < Q(9, 4) and 9*m0 < Q(1, 10**4)**2
    assert (Q(1, 10**4)+Q(1, 100))/gap < Q(1, 90) and 13+32*m0 < 14
    assert Q(1)/(1+6*m0**2) > Q(49, 50)**2 and 4*m0 < Q(1, 100)**2
    assert Q(14, 90)+6*m0 < Q(48, 100)**2


def static():
    """Evaluate the scalar diagonal transitions of the ten-rod rational control."""
    lengths = (Q(1, 5), Q(2, 7), Q(3, 8), Q(4, 9), Q(1), Q(2, 9), Q(5, 8), Q(4, 11))
    nodes = tuple(accumulate(lengths, initial=Q(0)))
    axis = (2, 1, 2, 1, 2, 0, 2, 1, 2, 1)

    def poles(i, j, coord):
        # Each scalar entry of X is y-node on its own direction and -1 otherwise.
        exponents = [(int(q == coord)-int(p == coord))*(int(k >= j)-int(k < i))
                     for k, (p, q) in enumerate(zip(axis, axis[1:]))]
        sign = -(-1, 1, -1)[coord]*(-1)**sum(abs(e) for e in exponents)
        return [sign*prod((x-nodes[k])**e for k, e in enumerate(exponents) if k != z)
                if exponents[z] == -1 else Q(0) for z, x in enumerate(nodes)]

    a, r, joint = poles(1, 1, 1), poles(9, 9, 1), poles(1, 9, 1)
    tl, tr = poles(0, 0, 0), poles(9, 9, 0)
    assert not any(tl[:5]) and not any(tr[5:])
    assert joint == [1]+[0]*8 and a[0]*r[0] == 1
    s, d, Y, Z = nodes[1], nodes[4], nodes[5], nodes[-1]
    ell, W = d-s, Z-d
    returns = [aa+rr-2*c for aa, rr, c in zip(a, r, joint)]
    assert sum(returns) == sum(x*entry for x, entry in zip(nodes, returns)) == 0
    base = d*(a[0]-1)**2/a[0]+ell*a[1]-W*r[-1]
    right_tail = sum((nodes[i]-d)*r[i] for i in (5, 6, 7))
    near = sum((d-nodes[i])*r[i] for i in (1, 2, 3))
    far = -sum((nodes[i]-d)*a[i] for i in (6, 7, 8))
    assert right_tail == (base+near+far-(Y-d)*a[5]
                          +sum((d-nodes[i])*a[i] for i in (2, 3)))
    assert 0 < right_tail == Q(4301000, 7404831) < base+ell+W*(a[0]-1)
    print("Static ten-rod right angular tail", right_tail, "with both time masses zero")


def boundary():
    """Check shrinking balanced four-rod families in both spin sectors."""
    balanced_controls()
    z = sp.symbols("z", positive=True)
    t = sp.symbols("t")
    d = (1-z)/(z*(t+z))
    h = d*(t-2+z)
    w2sq = t**2*(z**2-(t-2)*(1-z))/(z*(t-1+z)*(t-2+2*z))
    for lt, span in [(1-z+1/(1-z), (1-z)/(z*(2-z))), (2, (1-z*z)/(z*(2+z)))]:
        assert sp.cancel((d+h).subs(t, lt)-span) == 0
        assert sp.limit(span, z, 1, dir="-") == 0
    assert sp.cancel(w2sq.subs(t, 1-z+1/(1-z))) == 0
    assert sp.cancel(w2sq.subs(t, 2)-2/(1+z)) == 0
    model = balanced_ring(sp.Rational(3, 4), 2)
    verify_signed(model)
    assert not any(model.balance()) and all(spin > 0 for spin in model.spins)
    assert len(model.axis_corners()) == 1 and sp.cancel(sum(model.lengths)-sp.Rational(175, 369)) == 0


if __name__ == "__main__":
    scalar()
    static()
    boundary()
    models = [load_control(sheet) for sheet in ("negative", "zero", "positive")]
    eight = four_plus_one()
    models += [rotating_eight(), eight, reverse_time(eight)]
    outputs = []
    for model in models:
        result = native(model)
        outputs.append(result)
        print(f"{len(model.left_axes)}+{len(model.right_axes)} right tail, upper horizon A, "
              "right Cauchy slack and finite-axis Gram slack",
              *(x.str(10) for x in result))
    for original, reflected in zip(outputs[-2], outputs[-1]):
        zero(original-reflected)
    print("All native, scalar, stronger time floor and boundary checks passed.")
