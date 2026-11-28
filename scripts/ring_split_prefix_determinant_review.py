"""Independent rational cover and LT interpolation for the split prefix inequalities."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, lcm, prod

import sympy as sp
from flint import arb, arb_mat

from ring_seven_projection_gap_review import interpolate


def scalar_cover():
    """Recompute the two measured inverse-form entries for both signed turns."""
    x, y, z = sp.symbols("x y z")
    P, r = 1/x, 1/y
    v = 1-x
    h = v-y*z*z
    for sign in (-1, 1):
        jump = sign*z
        m, n = sp.Matrix([0, 1, sign]), sp.Matrix([1, 0, 1])
        ell, unit = sp.Matrix([0, 1, sign-jump]), sp.Matrix([0, 0, 1])
        D = n*n.T-m*m.T+P*ell*ell.T+r*unit*unit.T
        images = sp.Matrix([[1,-jump],[0,1],[0,0]])
        required = images.T*D.inv()*images-sp.diag(x,y)
        q = sp.Rational
        trial = sp.Matrix([-q(99,100),sign*q(9,10)])
        trial_gram = trial*trial.T-required.subs({x:q(1,4),y:q(10,51),z:q(73,100)})
        assert trial_gram[0,0]>0 and trial_gram.det()>0
        tests = tuple(sp.cancel(expr) for expr in (
            h*(1-required[0,0]), v*h*(1-required[1,1]), -h*required.det()))
        assert all(sp.denom(q) == 1 for q in tests)
        if sign == -1:
            negative_turn = tests
        else:
            assert tests == negative_turn

    # On a counterexample the first two polynomials are positive and the last
    # nonnegative. A negative Bernstein upper bound for any one excludes a box.
    X, T, Z = sp.symbols("X T Z")
    sub_x = (20+9*X)/58
    cube = {x:sub_x, y:sub_x*T, z:(1+Z)/2}
    polynomials = [sp.Poly(q.subs(cube, simultaneous=True), X,T,Z) for q in tests]
    degrees = tuple(max(p.degree(variable) for p in polynomials) for variable in (X,T,Z))
    indices = list(product(*(range(d+1) for d in degrees)))

    def bernstein(poly):
        coefficients = []
        for corner in indices:
            coefficients.append(sum(Fraction(a)*prod(
                Fraction(comb(i,k),comb(d,k)) for i,k,d in zip(corner,power,degrees))
                for power,a in poly.terms() if all(k<=i for k,i in zip(power,corner))))
        scale = lcm(*(q.denominator for q in coefficients))
        return dict(zip(indices, (int(scale*q) for q in coefficients)))

    def halve(grid, axis):
        # A common positive factor 2^degree clears all de Casteljau halves.
        low, high = {}, {}
        degree = degrees[axis]
        for start in indices:
            if start[axis] != 0:
                continue
            def key(j):
                return start[:axis]+(j,)+start[axis+1:]
            line = [grid[key(j)] for j in range(degree+1)]
            for j in range(degree+1):
                low[key(j)] = line[0] << (degree-j)
                high[key(degree-j)] = line[-1] << (degree-j)
                line = [a+b for a,b in zip(line,line[1:])]
        return low, high

    pending = [(tuple(map(bernstein, polynomials)), 0)]
    leaves, depth, volume = 0, 0, Fraction(0)
    while pending:
        grids, level = pending.pop()
        if any(max(grid.values()) < 0 for grid in grids):
            leaves += 1
            depth = max(depth, level)
            volume += Fraction(1, 2**level)
        else:
            assert level < 64, "unresolved rational box"
            halves = [halve(grid, level%3) for grid in grids]
            pending.extend((part,level+1) for part in zip(*halves))
    assert volume == 1
    print(f"Both jump signs, {leaves} rational boxes, depth {depth}, volume {volume}.")


def zero(value):
    assert value.contains(0) and abs(value) < arb("1e-30"), value


def equal(left, right):
    for error in (left-right).entries():
        zero(error)


def column(values):
    return arb_mat([[v] for v in values])


def submatrix(matrix, rows, cols):
    return arb_mat([[matrix[i,j] for j in cols] for i in rows])


def physical(model):
    """Get signed square roots and off-diagonal entries from LT at regular points."""
    N, H = len(model.z), model.horizon
    tL, tR = (0,0), (N,0)
    rows = [tL, tR, *((i,2) for i in range(N+1) if i != H)]
    poles = interpolate(model, [tuple(sorted(pair)) for pair in combinations_with_replacement(rows,2)])

    def entry(i, a, b):
        return poles[tuple(sorted((a,b)))][i]

    nodes = list(model.z)
    d, Y = nodes[H-1:H+1]
    angular = [(i,2) for i in range(H)]
    axes = [i for i in range(N) if i != H]
    # Each upper pole uses its own physical axis row to fix its column sign.
    upper = {i:-entry(i,(i,2),(i,2)) for i in axes}
    u = [-entry(i,tL,(i,2))/upper[i].sqrt() for i in axes]
    B = arb_mat([[-entry(i,a,(i,2))/upper[i].sqrt() for i in axes] for a in angular])
    for j,i in enumerate(axes):
        if i>H:
            zero(u[j])
    unit = arb(1)
    time = column(u)
    theta = B*time/(unit+(time.transpose()*time)[0,0])
    reduced = B-theta*time.transpose()
    C = arb_mat([[theta[i,0], *(reduced[i,j] for j in range(len(axes)))] for i in range(H)])
    left_mass = sum((Y-nodes[i])*u[j]*u[j] for j,i in enumerate(axes) if i<H)
    right_mass = sum((nodes[i]-d)*entry(i,tR,tR) for i in range(H,N))
    right_norm = right_mass**2+sum((nodes[i]-d)**2*entry(i,tR,tR) for i in range(H,N))
    zero(left_mass+right_mass+Y-d-1)
    directions = [tuple(map(int,model.rods[i].inverse[2,1:])) for i in range(H)]
    remote, cuts, weighted = [], [], arb(0)
    for i in range(H):
        positive = [entry(j,(j+1,2),(j+1,2)) for j in range(i)]
        tri = arb_mat([[directions[a][1], *(entry(j,(a,2),(j+1,2))/positive[j].sqrt()
                          for j in range(i))] for a in range(i+1)])
        m = column([p for p,_ in directions[:i+1]])
        K = sum((c*c for c in remote), arb(0))
        equal(m,tri*column([0,*remote]))
        D = tri*tri.transpose()-m*m.transpose()
        Ckeep = submatrix(C, range(i+1), range(C.ncols()))
        equal(D,Ckeep*Ckeep.transpose())
        zero(D.det()-(1-K)*prod(positive))
        assert 1-K>0 and (1-K)*right_norm-model.spins[0]**2>0
        common = prod(upper[j] for j in range(i+1))/prod(positive)
        A = sum(q*q for q in u[:i+1])
        slack = (1+A)*(1-K)-common
        if i<H-1:
            assert slack>0
            cuts.append(slack)
            next_x = nodes[i+1] if i<H-2 else Y
            weighted += (next_x-nodes[i])*A
            native = entry(i,(i+1,2),(i+1,2))
            c = entry(i,(N,2),(i+1,2))/native.sqrt()
            zero(c*c-entry(i,(N,2),(N,2)))
            remote.append(c)
        if i==2:
            C3, D3 = Ckeep, D
    zero(weighted-(left_mass-(Y-d)*u[H-1]*u[H-1]))
    print(f"{H-1}+{N-H-1} native prefix slacks",*[value.str(6) for value in cuts])
    if H<3 or directions[1]!=(1,0) or model.left_axes[0].complement!=(0,1) or directions[2][1]!=1:
        return
    c, _ = directions[2]
    z = model.left_axes[0].f1/nodes[1]
    beta = model.rods[0].upper[0]
    tau = model.left_axes[0].f0-beta*z
    W = arb_mat([[u[0]/upper[0].sqrt(), u[1]/upper[1].sqrt(), left_mass],
                 *[[int(j==0)/upper[0].sqrt(), int(j==1)/upper[1].sqrt(),
                    (Y-nodes[i])*u[j] if i<H else 0] for j,i in enumerate(axes)]])
    j1,j2 = model.spins
    images = arb_mat([[1,-z,j2],[0,1,j1],[0,0,c*j1+j2]])
    equal(C3*W,images)
    off = W-C3.transpose()*D3.inv()*images
    actual = off.transpose()*off
    equal(actual,W.transpose()*W-images.transpose()*D3.inv()*images)
    P,r = entry(0,(1,2),(1,2)),entry(1,(2,2),(2,2))
    gamma, delta = c-P*z/(P-1),r-P*z*z/(P-1)
    assert P>1 and delta>0
    S = left_mass**2+sum((Y-nodes[i])**2*u[j]*u[j] for j,i in enumerate(axes) if i<H)-j2**2
    rhs = arb_mat([[beta**2+1/upper[0]-1,beta*tau+z,beta*(left_mass+Y)-j2],
                   [beta*tau+z,tau**2+1/upper[1]-z*z-1/(P-1),tau*(left_mass+Y-nodes[1])+z*j2-j1/(P-1)],
                   [beta*(left_mass+Y)-j2,tau*(left_mass+Y-nodes[1])+z*j2-j1/(P-1),S-j1*j1/(P-1)]])
    v = column([-1,z-gamma,(c-gamma)*j1])
    equal(actual,rhs-v*v.transpose()/delta)
    print("Jump",z.str(6),"three measured residual determinant",actual.det().str(7))


def controls():
    from general_rod_system import verify_signed
    from ring_family import balanced_ring, two_spin_control
    from ring_native_reversal import reverse
    from ring_target_lattice import rational_frame_witness

    q = sp.Rational
    for ring, p in ((balanced_ring(q(1,2),q(25,12)),q(4,3)),(two_spin_control(),q(9,5))):
        model = reverse(ring)
        verify_signed(model)
        assert len(model.axis_corners())==1 and not any(model.balance())
        time = model.time_measure("right")
        Y = model.z[model.horizon]
        assert 1+time[0][1] == p and model.pressure(model.z[0],"left") == p**2
        assert sum((Y-x)*v for x,v in time)-model.h*time[-1][1] == Y*(p-1)
    altered = rational_frame_witness()
    verify_signed(altered)
    assert not any(altered.balance())
    i = altered.axis_corners()[-1]
    D = sp.Matrix([altered.rods[j].inverse[2,1:] for j in (i,i+1)]).det()
    pressure = altered.pressure(altered.z[i],"right")
    assert abs(D)==q(22,91) and pressure>1 and all(weight==0 for _,weight in altered.time_measure("left"))
    assert pressure==q(49,4) and D**2*pressure==q(11,13)**2
    print("Both smooth four-rod controls saturate the position and pivot costs.",
          "Rescaled exterior pressure",pressure,"squared angular determinant",D**2)


if __name__ == "__main__":
    from ring_native_reversal import reverse
    from ring_seven_projection_gap_review import load_control
    from ring_split_first_mixed_cost_review import four_plus_one
    from ring_split_first_time import rotating_eight
    from ring_split_small_mass_floor_review import reflect_first_spin

    scalar_cover()
    controls()
    for model in (load_control("zero"), rotating_eight(), four_plus_one()):
        physical(model)
        physical(reverse(model))
        physical(reflect_first_spin(model))
