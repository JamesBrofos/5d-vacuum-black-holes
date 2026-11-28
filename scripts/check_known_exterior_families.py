"""Compare the classified rod data to independent exact black-hole metrics.

Harmark, hep-th/0408141 (5.11)–(5.20), (6.20)–(6.27).
Pomeransky–Sen'kov, hep-th/0612005 (1)–(7), (12), with the parameter
change in Chen–Hong–Teo, arXiv:1108.1849 (B.4), and Lucietti–Tomlinson,
arXiv:2008.12761 (243)–(244), (256)–(259), (266)–(270), (274).
"""

import sympy as sp

from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control
from ring_native_reversal import reverse


Q = sp.Rational
weyl = sp.Symbol("y")


def equal(left, right):
    difference = sp.sympify(left - right)
    assert not difference.has(sp.Float) and sp.cancel(difference) == 0, difference


def native_gram(model, index):
    matrix = sp.Matrix(model.adapted(index, weyl)).applyfunc(sp.cancel)
    block = -matrix[:2, :2] + matrix[:2, 2:] * matrix[2:, :2] / matrix[2, 2]
    frame = sp.Matrix(model.rods[index].basis)
    return (frame * sp.diag(block, 0) * frame.T).applyfunc(sp.cancel)


def check_gram(model, index, physical):
    for actual, expected in zip(native_gram(model, index), physical, strict=True):
        equal(actual, expected)


def mp_data(u, v):
    # LT (243), in units rho_0 = 1. By Harmark (5.18) j_i = a_i/rho_0.
    den = 1 - u**2 * v**2
    a = u * (1 - v**2) / den
    b = v * (1 - u**2) / den
    return a, b, (1 - u**2) * (1 - v**2) / den


def check_spheres():
    u, v = sp.symbols("u v")
    a, b, h = mp_data(u, v)
    rho0 = sp.Symbol("rho0", positive=True)
    mass = 3*sp.pi*rho0**2/8
    for spin in (a, b):
        angular = sp.pi*rho0**3*spin/4
        equal(sp.sqrt(27*sp.pi/32)*angular/mass**Q(3, 2), spin)
    # The larger horizon root of (5.12). Both signs are fixed since
    # |u|, |v| < 1 make h and the squared radius positive.
    rplus2 = (1 - a**2 - b**2 + h) / 2
    equal((rplus2 + a**2) * (rplus2 + b**2), rplus2)
    equal(h**2, (1 - (a + b)**2) * (1 - (a - b)**2))
    equal(u * (rplus2 + a**2), a)
    equal(v * (rplus2 + b**2), b)
    print("Myers–Perry family: horizon length, both angular velocities and signed momenta agree.")

    for u, v in [(Q(0), Q(0)), (Q(1, 2), Q(0)), (Q(0), Q(-1, 2)), (Q(1, 3), Q(-1, 2))]:
        a, b, h = mp_data(u, v)
        model = GeneralRodSystem([], [], (a, b), (u, v))
        equal(model.h, h)
        residues = verify_signed(model)
        assert len(model.balance()) == 0
        if (u, v) == (Q(1, 3), Q(-1, 2)):
            assert residues == (Q(-2, 3), Q(-4, 9), Q(3, 8), Q(9, 16))
        rplus2 = (1 - a**2 - b**2 + h) / 2
        # (5.13) on left axis, horizon and right axis, respectively.
        for i, (r2, cosine) in enumerate([
            (rplus2 - weyl, -1), (rplus2, 2 * weyl / h - 1), (rplus2 + weyl - h, 1)
        ]):
            sine2, cosine2 = (1 - cosine) * Q(1, 2), (1 + cosine) * Q(1, 2)
            sigma = r2 + a**2 * cosine2 + b**2 * sine2
            form = sp.Matrix([1, -a * sine2, -b * cosine2])
            gram = sp.diag(-1, (r2 + a**2) * sine2, (r2 + b**2) * cosine2) + form * form.T / sigma
            check_gram(model, i, gram)
            if i == model.horizon:
                assert gram[1, 1].subs(weyl, h/2) > 0
        print(f"Three-rod metric and all open-rod signs: j=({a},{b}), h={h}, residues={residues}")


def ring_chart(mu, nu):
    # Return omega_1 squared and t from LT (274); nu = 0 is the ER edge.
    return (2 * (mu + nu) / ((1 + mu) * (1 + nu)),
            2 * (1 + mu**2) * (1 - nu) / ((1 - mu**2) * (1 + nu)))


def ps_weyl(x, y, lam, n):
    # Physical PS (7), with arbitrary overall scale set to k = 1.
    return sp.factor((1 - x*y) * (2 + (x+y)*lam + 2*x*y*n) / ((x-y)**2 * (1-n)))


def check_ring_invariants():
    mu, nu = sp.symbols("mu nu")
    k = sp.Symbol("k", positive=True)
    lam, n = mu+nu, mu*nu  # CHT (B.4).
    mass = 3 * sp.pi * k**2 * lam / (1 - lam + n)
    alpha = 8 * mass / (3 * sp.pi)
    nodes = [k**2*ps_weyl(x, y, lam, n) for x, y in [(-1, -1/mu), (1, -1/mu), (1, -1)]]
    for actual, expected in zip(nodes, [-(mu-nu)/(1-n), (mu-nu)/(1-n), 1], strict=True):
        equal(actual, k**2*expected)
    w1sq, t = ring_chart(mu, nu)
    # Each right-hand side is strictly positive for 0 < nu < mu < 1.
    equal(1-w1sq, (1-mu)*(1-nu)/((1+mu)*(1+nu)))
    equal(t-2+w1sq, 2*(mu-nu)/((1-mu)*(1+nu)))
    equal((1-w1sq)+1/(1-w1sq)-t, 4*nu*(1+mu)/((1-mu)*(1-nu**2)))
    d = sp.factor((1-w1sq)/(w1sq*(t+w1sq)))
    h = sp.factor(d*(t-2+w1sq))
    equal(h, 2*(nodes[1]-nodes[0])/alpha)
    equal(d, 2*(nodes[2]-nodes[1])/alpha)

    # Compare j_i^2 from PS (12) to LT (267)–(268) as rational functions.
    # Both positive roots in the original marking are fixed by the signs below.
    norm2 = 27*sp.pi/(32*mass**3)
    root2 = (1+n)**2-lam**2
    phi_factor = 1+lam-6*n+lam*n+n**2
    jphi2 = norm2 * root2 * (2*sp.pi*k**3*lam*phi_factor/((1-n)**2*(1-lam+n)**2))**2
    jpsi2 = norm2 * n * root2 * (4*sp.pi*k**3*lam/((1-n)**2*(1-lam+n)))**2
    w2sq = sp.factor(t**2*(w1sq**2-(t-2)*(1-w1sq))/(w1sq*(t-1+w1sq)*(t-2+2*w1sq)))
    j1sq = sp.factor((1+(t-1+2*w1sq)*(t-1+w1sq))**2/(w1sq*(t+w1sq)**4))
    j2sq = sp.factor(w2sq*((t-1+w1sq)*(t-2+2*w1sq)/(t*(t+w1sq)**2))**2)
    equal(jphi2, j1sq)
    equal(jpsi2, j2sq)
    # With mu=p², nu=q², the only potentially indefinite PS spin factor
    # is a sum of nonnegative terms with a strictly positive first term.
    p, q = sp.symbols("p q", positive=True)
    equal(phi_factor.subs({mu:p**2, nu:q**2}),
          (1-(p*q)**2)**2 + (p-q)**2*(1+(p*q)**2) + 2*p*q*(1-p*q)**2)
    print("Pomeransky–Sen'kov family: both physical intervals and both signed momenta agree.")
    # Inverse chart (275)–(276) for the native Lean witness. Its original
    # PS parameters are algebraic, while all four comparison invariants are rational.
    point = {mu:(17-4*sp.sqrt(15))/7, nu:(47-12*sp.sqrt(15))/7, k:1}
    control = two_spin_control()
    for physical, native in [
        (jphi2, control.spins[0]**2), (jpsi2, control.spins[1]**2),
        (2*(nodes[1]-nodes[0])/alpha, control.h),
        (2*(nodes[2]-nodes[1])/alpha, control.right_axes[0].length),
    ]:
        equal(sp.factor(physical).subs(point), native)
    print("Two-spin Lean witness from PS charges and Weyl intervals: j=(13/14,1/7), h=5/28, d=15/28.")

    # The whole ER boundary, independently in Harmark's c = mu.
    # His angles have period 2*pi*epsilon; canonical z rescales by epsilon².
    c = mu
    er = {nu: 0}
    equal(w1sq.subs(er), 2*c/(1+c))
    equal(t.subs(er), (1-w1sq.subs(er)) + 1/(1-w1sq.subs(er)))
    equal(w2sq.subs(er), 0)
    equal(j2sq.subs(er), 0)
    equal(j1sq.subs(er), (1+c)**3/(8*c))  # Harmark (6.27).
    alpha_er = 8*c/((1-c)*(1+c**2))  # (6.26), kappa = 1.
    eps2 = 1/(1+c**2)                # (6.21).
    equal(w1sq.subs(er), alpha_er*(1-c)/(4*(1+c)*eps2))  # (6.24).
    equal(h.subs(er), 4*c*eps2/alpha_er)
    equal(d.subs(er), 2*(1-c)*eps2/alpha_er)
    thin, fat = Q(1, 3), (2*sp.sqrt(13)-5)/3
    for member, length in [(thin, Q(1, 3)), (fat, (4-sp.sqrt(13))/3)]:
        equal(j1sq.subs({mu:member, nu:0}), Q(8, 9))
        equal(h.subs({mu:member, nu:0}), length)
    mp_j1, mp_j2, mp_h = mp_data(sp.sqrt(8)/3, Q(0))
    equal(mp_j1**2, Q(8, 9))
    equal(mp_j2, 0)
    equal(mp_h, Q(1, 9))
    assert 0 < thin < Q(1, 2) < fat < 1
    print("Emparan–Reall boundary: both intervals, spin and angular velocity agree.")
    print("At j1²=8/9, j2=0: MP, thin ER, fat ER have h=1/9, 1/3, (4-sqrt(13))/3.")


def check_ps_horizon_collar():
    # CCG, arXiv:0911.0802v2 (5.10). The inner root uses D = a-b.
    # Interchanging the two roots after polynomial simplification gives the
    # outer-horizon value of the very same polynomial in x,y,lambda,nu.
    a, b, k = sp.symbols("a b k", positive=True)
    x = sp.Symbol("x", real=True)
    lam, n, disc = a+b, a*b, a-b
    qx = 1 + lam*x + n*x**2
    bracket = (lam*n*(x**2*n*(disc-1) - 2*x*(disc+3*n) - 2*disc + 3)
               + lam**2*(n*(x*(x*n+2*disc-2)-4) - disc)
               + n*(disc - n*(x*(x*disc+2*x*n+2*disc-4)-2))
               + lam**3*(2*x*n+disc-1) + lam**4)
    equal(bracket, 2*a**3*(a-1)*(1+b*x)**2)
    theta_inner = lam**2*(lam+n+1)**2*qx*bracket/n**3
    minus_theta = (2*(1-b)*(1+a)**2*(1+b)**2*(a+b)**2
                   * (1+a*x)**3*(1+b*x)/a**3)
    equal(-theta_inner.xreplace({a:b, b:a}), minus_theta)

    # lim g^yy / [-g^tt (y-y_h)^2] in the horizon collar, using CS (2.1).
    yh = -1/a
    prefactor = ((1-n)**2*(1-lam+n)*(x-yh)**2*(yh**2-1)*(1-yh)*qx
                 / (2*k**2*minus_theta))
    sigma = 2*k*a*(1+b)*(a+b) / ((1-a*b)*(1-a)*(a-b))
    equal(prefactor * (a-b)**2, 1/sigma**2)
    print("PS outer horizon: exact negative temporal numerator and uniform causal-speed limit.")


def ps_metric(x, y, lam, n, alpha):
    # PS (1)–(3), ordered (t,phi,psi). Change to mostly plus and normalize
    # each angular field by 1/sqrt(alpha); t is unit at infinity.
    def G(u):
        return (1-u**2)*(1+lam*u+n*u**2)

    def H(u, v):
        return (1+lam**2-n**2 + 2*lam*n*(1-u**2)*v + 2*u*lam*(1-v**2*n**2)
                + u**2*v**2*n*(1-lam**2-n**2))

    def F(u, v):
        even = ((1-n)**2-lam**2)*(1+n)
        first = G(u)*(1-v**2)*(even+v*lam*(1-lam**2+2*n-3*n**2))
        second = G(v)*(2*lam**2 + u*lam*((1-n)**2+lam**2) + u**2*even
                       + u**3*lam*(1-lam**2-3*n**2+2*n**3)
                       + u**4*(1-n)*n*(1-lam**2-n**2))
        return 2*(first+second)/((u-v)**2*(1-n)**2)

    cross = (2*(1-x**2)*(1-y**2)*lam*sp.sqrt(n)/((x-y)*(1-n)**2)
             * (1+lam**2-n**2+2*(x+y)*lam*n-x*y*n*(1-lam**2-n**2)))
    coupling = -2*lam*sp.sqrt(((1+n)**2-lam**2)/alpha)/H(y, x)
    omega_phi = coupling*(1+y)/(1-lam+n)*(1+lam-n+x**2*y*n*(1-lam-n)+2*n*x*(1-y))
    omega_psi = coupling*(1-x**2)*y*sp.sqrt(n)
    form = sp.Matrix([1, omega_phi, omega_psi])
    angular = sp.Matrix([[-F(x, y), -cross], [-cross, F(y, x)]])/(alpha*H(y, x))
    return (-H(y, x)/H(x, y)*form*form.T + sp.diag(0, angular)).applyfunc(sp.cancel)


def check_ps_grams(mu, nu):
    lam, n = mu+nu, mu*nu
    alpha = 8*lam/(1-lam+n)
    z0 = ps_weyl(-1, -1/mu, lam, n)
    z = sp.Symbol("s")
    grams = []
    for x, y in [(-1, z), (z, -1/mu), (1, z), (z, -1)]:
        coordinate = sp.factor(2*(ps_weyl(x, y, lam, n)-z0)/alpha)
        inverse, = sp.solve(coordinate - weyl, z)
        grams.append(ps_metric(x, y, lam, n, alpha).subs(z, inverse).applyfunc(sp.cancel))
    w1sq, t = ring_chart(mu, nu)
    swap = sp.Matrix([[1,0,0],[0,0,1],[0,1,0]])
    for sign1 in (-1, 1):
        for sign2 in ((-1, 1) if nu else (1,)):
            model = balanced_ring(sign1*sp.sqrt(w1sq), t, sign2)
            signs = sp.diag(1, sign1, sign2)
            marked = [signs*g*signs for g in grams]
            mirrored = [swap*g.subs(weyl, model.z[-1]-weyl)*swap for g in reversed(marked)]
            # Flip just the finite primitive representative with its two adapted
            # potentials. This is independent of the spatial coordinate reversals.
            axis, = model.right_axes
            flipped_axis = Axis(tuple(-e for e in axis.direction), axis.complement,
                                axis.length, -axis.f0, -axis.f1)
            flipped = GeneralRodSystem([], [flipped_axis], model.spins, model.velocities)
            for datum, matrices in [(model, marked), (flipped, marked),
                                    (reverse(model), mirrored), (reverse(flipped), mirrored)]:
                verify_signed(datum)
                assert tuple(datum.balance()) == (0,)
                middle = (datum.z[datum.horizon-1] + datum.z[datum.horizon])/2
                assert matrices[datum.horizon][1, 1].subs(weyl, middle) > 0
                for i, gram in enumerate(matrices):
                    check_gram(datum, i, gram)
    print(f"Four-rod PS metric, all spin and generator signs and both Weyl orders: mu={mu}, nu={nu},"
          f" j={model.spins}, h={model.h}, d={model.right_axes[0].length}")


if __name__ == "__main__":
    check_spheres()
    check_ring_invariants()
    check_ps_horizon_collar()
    check_ps_grams(Q(1, 7), Q(0))
    check_ps_grams(Q(7, 32), Q(1, 14))
