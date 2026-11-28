"""Independent contractions and controls for the mixed diagonal spin cost."""

from itertools import accumulate, combinations, combinations_with_replacement
from math import prod

import sympy as sp
from flint import arb, arb_mat

from general_rod_search import Diagram, complement
from general_rod_system import Axis, GeneralRodSystem
from ring_gauge_interval import certify
from ring_seven_projection_gap_review import balanced_controls, interpolate, load_control
from ring_split_first_time import rotating_eight
from ring_split_horizon_time_projection import control


def symbolic():
    s, x, d, Y, c, z, p0, p, r0, r = sp.symbols("s x d Y c z p0 p r0 r")
    w = c-z
    L, A, C = sp.eye(3).columnspace()

    def square(v):
        return v*v.T

    def kernel(y):
        return sp.Matrix([y, c*(y-s)+s*z, s-y])

    pole0 = -p0*square(L)+p*square(A+w*C)
    poles = -r0*square(A-z*L)+r*square(C)
    infinity = square(A+c*C)-square(L+C)
    phi = s**2*(1-z*z)+(p*z*z-p0)*d*Y+(r-r0*w*w)*(d-s)*(Y-s)
    assert sp.expand((kernel(d).T*(pole0+poles-infinity)*kernel(Y))[0]-phi) == 0
    assert all(sp.expand(t) == 0 for t in kernel(x)-x*kernel(x).diff(x)-s*(C-w*A))
    assert sp.expand(((d-s)**2*(Y-s)*r0*w*w+(d-s)*phi).subs({p0:p, r0:r})
                     -(d-s)*((d-s)*(Y-s)*r-(p*d*Y-s*s)*(1-z*z))) == 0


def exact_static():
    """Evaluate LT (106), (119) on each of the three physical coordinate lines."""
    q = sp.Rational
    y = sp.Symbol("y")
    lengths = (q(1,6),q(2,7),q(3,8),q(4,9),q(1),q(5,11))
    nodes = tuple(accumulate(lengths, initial=q(0)))
    direction = (2,1,2,1,2,0,2,1)  # coordinate 0 is time, 1 is R, 2 is L
    metric = (-1,1,-1)

    def residue(i, j, line, pole):
        transitions = []
        for k,x in enumerate(nodes):
            before = y-x if direction[k] == line else -sp.S.One
            after = y-x if direction[k+1] == line else -sp.S.One
            transitions.append(after/before)
        scalar = -metric[line]*prod(transitions[j:])/prod(transitions[:i])
        return sp.cancel((y-nodes[pole])*scalar).subs(y,nodes[pole])

    ends = [tuple(residue(i,i,direction[i],k)/2 for i in (k,k+1)) for k in range(7)]
    assert ends == [
        (-q(7352961,73634234),q(287185,64218)),(-q(28382,8547),q(9068367,63235096)),
        (-q(246411,850072),q(3602,1881)),(-q(27824,13761),q(178893,445184)),
        (-q(416009,570368),-q(1,2)),(q(1,2),q(329989,220688)),
        (-q(5444423,2667908),q(10671632,27222115))]
    assert all(residue(0,0,0,k)==0 for k in (0,1,2,3,4,6))
    s, d, Y = nodes[1], nodes[4], nodes[5]
    cost = []
    for k,x in enumerate(nodes):
        angular = -residue(0,0,2,k)+2*residue(0,2,2,k)-residue(2,2,2,k)
        cost.append((d-x)*(Y-x)*angular)
    N, Q = sum(cost[2:4]), cost[6]
    phi = s*s+2*ends[0][0]*d*Y+2*ends[1][1]*(d-s)*(Y-s)
    assert N == q(9249779,78840576) and Q == q(53061120,77261806793)
    assert N+Q == phi == q(221617272667,1877963827968)
    print("Static 4+1 exact angular costs", N, Q, "and zero time costs")


def four_plus_one():
    """An independent control with two intervening upper angular and time readings."""
    left, right = ((1,0), (1,1), (2,1), (3,1)), ((3,1),)
    seed = """0.04784205502814751 0.02744610343262815 0.05830579389178792
    0.37233212712162267 0.020941750422396557 0.2688140159419183 -0.806447482044022
    1.433966834511752 -0.7397005133867016 0.02296874271479855 0.01647761387621034
    -0.022882480679150868 0.004344944440990945 -0.020146377194118985 -0.012685865599496112
    0.07600770932724847 -0.12059797163246391 -0.014244801517424608 -0.00023096631068525268""".split()
    native, box = certify(Diagram("mixed cost four plus one", left, right),
                          {"h":"0.018", "parameters":seed})
    lengths = native["lengths"][0]
    j, omega2, *jump = box
    ratio = arb(seed[6])/arb(seed[5])
    axes = [Axis(v, complement(v), ell, *jump[2*i:2*i+2])
            for i, (v, ell) in enumerate(zip(left+right, [*lengths[:4], lengths[5]]))]
    return GeneralRodSystem(axes[:4], axes[4:], (j, ratio*j), ((1-lengths[4])/j-ratio*omega2, omega2))


def reverse_time(model):
    def flip(axis):
        return Axis(axis.direction, axis.complement, axis.length, -axis.f0, axis.f1)
    return GeneralRodSystem(tuple(map(flip, model.left_axes)), tuple(map(flip, model.right_axes)),
                            tuple(-v for v in model.spins), tuple(-v for v in model.velocities))


def zero(x):
    assert x.contains(0) and abs(x) < arb("1e-35"), x


def check_native(model, *, projection_zero=False):
    """Recover every pole by polynomial interpolation at regular spectral points."""
    rows = ((0,0), (0,2), (1,2), (2,2))  # t_L, L, A and C
    entries = interpolate(model, list(combinations_with_replacement(rows, 2)))
    nodes = model.z
    matrices = [arb_mat([[entries[tuple(sorted((i,j)))][k] for j in rows] for i in rows])
                for k in range(len(nodes))]
    s = nodes[1]
    H = model.horizon
    d, Y = nodes[H-1:H+1]
    ell = d-s
    j1, j2 = model.spins
    first, second = model.left_axes[:2]
    c, n = second.direction
    assert first.direction == (1,0) and first.complement == (0,1) and n == 1
    z = first.f1/s
    w = c-z
    beta = model.rods[0].upper[0]
    tau = first.f0-beta*z
    p0, p = -matrices[0][1,1], matrices[0][2,2]
    r0, r = -matrices[1][2,2], matrices[1][3,3]
    m = (Y-s)*r0*tau
    for read in (p0, p, r0, r):
        assert read > 0
    zero(matrices[0][0,1]+p0*beta)
    zero(matrices[1][0,1]-r0*z*tau)
    zero(matrices[1][0,2]+r0*tau)
    for j, spin in enumerate((j2, j1, c*j1+j2), 1):
        zero(sum(P[0,j] for P in matrices))
        zero(sum((x-Y)*P[0,j] for x,P in zip(nodes, matrices))-spin)

    tangent = arb_mat([[0],[1],[c],[-1]])
    angular, mixed, time = [], [], []
    for k,(x,P) in enumerate(zip(nodes,matrices)):
        if k >= 2:
            kernel = arb_mat([[0],[x],[c*(x-s)+s*z],[s-x]])
            for val in (P*kernel).entries():
                zero(val)
        angular.append(-(tangent.transpose()*P*tangent)[0,0])
        mixed.append(-(P*tangent)[0,0])
        time.append(-P[0,0])
        if k >= 2:
            zero(angular[-1]*time[-1]-mixed[-1]**2)
        if k > H:
            zero(time[-1])
            zero(mixed[-1])

    inside = range(2,H-1)
    outside = range(H+1,len(nodes))
    def weight(i):
        return (d-nodes[i])*(Y-nodes[i])
    N = sum(weight(i)*angular[i] for i in inside)
    M = sum(weight(i)*time[i] for i in inside)
    Q = sum(weight(i)*angular[i] for i in outside)
    cross = sum(weight(i)*mixed[i] for i in inside)
    phi = s*s*(1-z*z)+(p*z*z-p0)*d*Y+(r-r0*w*w)*ell*(Y-s)
    F = d*Y*p0*beta-s*(j2+z*j1)
    defect = F+ell*w*m
    zero(N+Q-phi)
    zero(defect+cross)
    zero(M*(phi-Q)-defect**2-sum(
        weight(i)*weight(j)*(time[i]*angular[j]+time[j]*angular[i]-2*mixed[i]*mixed[j])
        for i,j in combinations(inside,2)))
    assert Q > 0
    if inside:
        assert M>0 and N>0 and abs(defect)>0
    else:
        zero(defect)
    if len(inside) <= 1:
        zero(M*(phi-Q)-defect**2)
    else:
        assert all(time[i]>0 and angular[i]>0 for i in inside)
        assert M*(phi-Q)-defect**2 > 0

    # Use the actual first-node upper branch; the lower C residue is excluded.
    time_mass = sum((Y-nodes[i])*time[i] for i in range(1,H-1))
    exact_brace = ell**2*(Y-s)*r0*w*w+sum(
        (d-nodes[i])*weight(i)*angular[i] for i in inside)
    brace = ell**2*(Y-s)*r0*w*w+ell*(phi-Q)
    zero(brace-exact_brace-sum((nodes[i]-s)*weight(i)*angular[i] for i in inside))
    assert exact_brace > 0
    if inside:
        assert brace > exact_brace and time_mass*exact_brace-F**2 > 0
    else:
        zero(brace-exact_brace)
        zero(time_mass*exact_brace-F**2)
    assert angular[H-1]>0 and angular[H]<0
    if projection_zero:
        zero(mixed[H-1])
    else:
        assert abs(mixed[H-1])>0 and abs(mixed[H])>0
    print(f"{len(model.left_axes)}+{len(model.right_axes)}",
          "defect", defect.str(9), "Q", Q.str(9), "sharp slack", (M*(phi-Q)-defect**2).str(9),
          "lower/upper signed time-angular readings", mixed[H-1].str(9), mixed[H].str(9))
    return defect


if __name__ == "__main__":
    symbolic()
    exact_static()
    for sheet in ("negative", "zero", "positive"):
        check_native(load_control(sheet), projection_zero=sheet=="zero")
    check_native(control("two","1,-1,-1"))
    check_native(rotating_eight())
    four = four_plus_one()
    zero(check_native(four)+check_native(reverse_time(four)))
    balanced_controls()
