"""Exact BZ coordinate, seed, Kerr, and two-spin Myers–Perry, and balanced ring controls."""

import sympy as sp


def zero(matrix):
    assert all(sp.cancel(entry) == 0 for entry in matrix), matrix


def finite_at(matrix,symbol,value):
    result = matrix.applyfunc(sp.cancel).subs(symbol,value)
    assert not any(e.has(sp.nan,sp.zoo,sp.oo,-sp.oo) for e in result)
    return result


def coordinate_and_seed_checks():
    t, lam, nu, u, v, current_t, current_z = sp.symbols('t L N u v T Z')
    den = lam**2 + t
    at = (2 * t * current_t + lam * current_z) / (2 * den)
    az = (t * current_z - 2 * lam * t * current_t) / den
    for expression in [(-nu * at - az / 2).subs(t, -lam * nu) + nu * current_t,
                       (-lam * at - az / 2).subs(t, -lam * nu) + current_z / 2]:
        assert sp.cancel(expression) == 0
    gu, gv = sp.symbols('G_u G_v')
    corner = {t: u*v, current_t: (gu + gv)/(u + v),
              current_z: 2*(u*gu - v*gv)/(u + v)}
    assert sp.cancel(((v*at + az/2)*den).subs(corner) - (u*v*gu - lam*v*gv)) == 0
    assert sp.cancel(((u*at - az/2)*den).subs(corner) - (lam*u*gu + u*v*gv)) == 0

    p = sp.Symbol('p')
    pt, pz = p/(p*p+t), -2*p*p/(p*p+t)
    for actual, expected in [(pt - lam/(lam**2+t), at), (pz + 2*lam**2/(lam**2+t), az)]:
        assert sp.cancel(actual - (p-lam)*expected.subs({current_t: pt/p, current_z: pz/p})) == 0


def tangherlini():
    a, b, z, k = sp.symbols('a b z k')
    bp = sp.diag(-(k-a)/(k-b), 2*(b-k), 2*(k-a))
    # Columns specify p_a, p_b, bar(p_a), and the finite quotient p_a/p_b on the rod.
    rows = [(2*(a-z), 2*(b-z), 0, (a-z)/(b-z)),
            (0, 2*(b-z), 2*(a-z), 0), (0, 0, 2*(a-z), (z-b)/(z-a))]
    plus_rods = []
    for pa, pb, bar, quotient in rows:
        lam = 2*(k-z)
        plus = sp.diag(-(pa-lam)/(pb-lam), pb-lam, lam-bar).applyfunc(sp.cancel)
        g = sp.diag(-quotient, pb, -bar)
        minus = (g * plus.inv().T * bp).applyfunc(sp.cancel)
        zero(finite_at(plus,k,z)-finite_at(minus,k,z))
        plus_rods.append(plus)
    for i, endpoint in enumerate([a,b]):
        zero(finite_at(plus_rods[i],z,endpoint)-finite_at(plus_rods[i+1],z,endpoint))
    # At z=a (and generic k>a), lambda is even in rho, while -bar(p_a)=rho.
    d, rho = sp.symbols('d rho', positive=True)
    assert sp.limit(sp.diff(rho + d + sp.sqrt(d*d+rho*rho),rho),rho,0) == 1
    # In the fixed-k projection the open-rod node and an interior branch point
    # each have their own square-root obstruction to differentiability.
    assert sp.sqrt(rho*rho) == rho
    radial_root = sp.I*d + sp.sqrt(rho*rho-d*d)
    assert sp.limit(sp.diff(radial_root,rho),rho,d,dir='+') == sp.oo


def dressed_frame(seed, lam, poles, vectors, t):
    gram = seed.subs(lam, 0)
    inner = vectors * gram * vectors.T
    gamma = sp.Matrix(len(poles), len(poles), lambda i,j: sp.factor(inner[i,j]/(t+poles[i]*poles[j])))
    n = gram*vectors.T*sp.diag(*(1/p for p in poles))*gamma.inv().applyfunc(sp.factor)
    residues = n*sp.diag(*(1/(lam-p) for p in poles))*vectors
    return (sp.eye(gram.rows)+residues)*seed


def prolate_rod_limits(frame, x, y, lam):
    k, h = sp.symbols('k h')
    t = (x*x-1)*(1-y*y)
    rods = []
    for coordinate, endpoint in [(x,1), (y,1), (y,-1)]:
        z0 = (x*y).subs(coordinate,endpoint)
        # On the plus side lambda has a nonzero limit. On the other side lambda/t
        # tends to -1/[2(k-z)]; h keeps this independent coordinate until after t=0.
        plus = frame.subs(lam,2*(k-x*y)).applyfunc(sp.cancel).subs(coordinate,endpoint).applyfunc(sp.cancel)
        minus = frame.subs(lam,t*h).applyfunc(sp.cancel).subs(coordinate,endpoint).applyfunc(sp.cancel)
        minus = minus.subs(h,-1/(2*(k-z0))).applyfunc(sp.cancel)
        assert not any(value.has(sp.nan,sp.zoo) for value in (*plus,*minus))
        zero(finite_at(plus,k,z0)-finite_at(minus,k,z0))
        rods.append(plus)
    for end, axis in [(1,rods[1]), (-1,rods[2])]:
        zero(finite_at(rods[0],y,end)-finite_at(axis,x,1))


def kerr():
    x,y,b,lam = sp.symbols('x y b L')
    t = (x*x-1)*(1-y*y)
    p,q = -(1+x)*(1+y),(1+x)*(1-y)
    seed = sp.diag(-1,t-2*x*y*lam-lam**2)
    vectors = sp.Matrix([[1,b/p],[1,-b/q]])
    # Half the coordinate horizon length is one. The right factor fixes the
    # conventional condition Psi(0)=g in the new constant Killing basis.
    mass = (1+b*b)/(1-b*b)
    spin = -2*b/(1-b*b)
    change = sp.Matrix([[1,-2*spin],[0,1]])
    frame = dressed_frame(seed,lam,[p,q],vectors,t)
    frame = ((q-lam)/((x-1)*(1-y)-lam)*change.T*frame*change).applyfunc(sp.factor)
    radius = x+mass
    sigma = radius**2+spin**2*y*y
    gt = -2*mass*spin*radius*(1-y*y)/sigma
    g = sp.Matrix([[-1+2*mass*radius/sigma,gt], [gt,(1-y*y)*(
        radius**2+spin**2+2*mass*spin**2*radius*(1-y*y)/sigma)]])
    zero(frame.subs(lam,0)-g)
    prolate_rod_limits(frame,x,y,lam)


def myers_perry():
    x,y,lam = sp.symbols('x y L')
    pa,pb,t = (x-1)*(1-y),(x+1)*(1-y),(x*x-1)*(1-y*y)
    tp,tm,pp,pm = sp.Rational(1,2),sp.Rational(2,3),sp.S.One,sp.Rational(5,3)
    seed = sp.diag(1,lam+t/pa,pb-lam)
    assert (pp*pm)**2 - 16*(tp*tm)**2 == 1
    vectors = sp.Matrix([[tp,0,pp/(pb-pa)],[tm,pm*pb*pa/(t*(pb-pa)),0]])
    change = sp.Matrix([[-1,4*tm*pp,4*tp*pm],[0,pp*pm,-4*tp*tm],[0,-4*tm*tp,pp*pm]])
    frame = dressed_frame(seed,lam,[pa,-t/pb],vectors,t)
    frame = (-(pa-lam)/(pb-lam)*change.T*frame*change).applyfunc(sp.factor)
    a,b,m = 4*tm*pp,4*tp*pm,4*(4*tp**2+pp**2)*(4*tm**2+pm**2)
    w = 4*x+(a*a-b*b)*y+m
    gt1,gt2 = -a*m*(1-y)/w,-b*m*(1+y)/w
    g12 = a*b*m*(1-y*y)/(2*w)
    g11 = (1-y)/4*(4*x+m+a*a-b*b+2*a*a*m*(1-y)/w)
    g22 = (1+y)/4*(4*x+m-a*a+b*b+2*b*b*m*(1+y)/w)
    metric = sp.Matrix([[-(4*x+(a*a-b*b)*y-m)/w,gt1,gt2],[gt1,g11,g12],[gt2,g12,g22]])
    zero(frame.subs(lam,0)-metric)
    k = x*y+(lam**2-t)/(2*lam)
    assert sp.cancel(frame.det()-2*lam*(k+1)**2/(k-1)) == 0
    prolate_rod_limits(frame,x,y,lam)


def ps_jet(test_spectral_value, direction):
    """Directional derivative at a balanced Chen–Hong–Teo point, at fixed k."""
    Q = sp.Rational
    e = sp.Symbol('epsilon')
    t0 = Q(41330471,9605960100)
    ps = [Q(161,49005), Q(637,98010), Q(64883,4312440), Q(14651,49005)]
    def velocity(value):
        return (value if direction == 't' else -2*value**2)/(value**2+t0)
    def linearize(matrix):
        return matrix.applyfunc(lambda f:f.subs(e,0)+e*sp.diff(f,e).subs(e,0))
    def spectral_motion(value):
        return value+e*velocity(value)
    t = t0 + (e if direction == 't' else 0)
    p1,p2,p3,p4 = map(spectral_motion,ps)
    lam = spectral_motion(test_spectral_value)
    poles = [p1,p2,p3]
    c1,c2,c3 = 1,Q(8,13),Q(26,121)
    vectors = linearize(sp.Matrix([
        [-c1*(p4-p1)/(p3-p1),1/(p2-p1),0],
        [0,c2*(t/p4+p2)/(p1-p2),(p4-p2)/(p3-p2)],
        [-(t/p4+p3)/(p1-p3),0,c3/(p2-p3)]]))
    def seed(l):
        return linearize(sp.diag((p1-l)*(p3-l)/((p4-l)*(t/p4+l)),
            -(p1-l)*(p2-l)/(t/p4+l),-(p2-l)*(p3-l)/(p4-l)))
    g0 = seed(0)
    numerator = linearize(vectors*g0*vectors.T)
    gamma = linearize(sp.Matrix(3,3,lambda i,j:numerator[i,j]/(t+poles[i]*poles[j])))
    inv = gamma.subs(e,0).inv()
    inverse_jet = inv-e*inv*gamma.diff(e)*inv
    n = linearize(linearize(g0*vectors.T*linearize(sp.diag(*(1/p for p in poles))))*inverse_jet)
    residue = linearize(n*linearize(sp.diag(*(1/(lam-p) for p in poles)))*vectors)
    frame = linearize((sp.eye(3)+residue)*seed(lam))
    return frame.subs(e,0),frame.diff(e)


def ps_point():
    Q = sp.Rational
    t,z,kappa_squared = Q(41330471,9605960100), Q(3995173,17249760), Q(15925,42592)
    p = [Q(161,49005), Q(637,98010), Q(64883,4312440), Q(14651,49005)]
    a = [Q(i,42592) for i in (-17955,-4095,4095,15925)]
    assert all(2*(aj-z)*pj == pj**2-t for aj,pj in zip(a,p))
    mu,nu = Q(1,3),Q(1,12)
    alpha,beta = 1,nu*(mu**2-1)/(mu*(nu**2-1))
    zz = lambda i,j: a[i-1]-a[j-1]
    assert a[1] == -(mu-nu)/(1-mu*nu)*kappa_squared and a[2] == -a[1] and a[3] == kappa_squared
    assert a[0] == a[3]-zz(4,2)**2/zz(4,3)*alpha*beta/(alpha+beta-1)
    assert zz(3,1)/(2*zz(2,1)*zz(4,1)) == 1
    assert zz(2,1)*zz(4,2)**2*alpha*beta/(zz(3,2)*zz(4,1)*zz(4,3)) == Q(8,13)**2
    assert 2*zz(3,2)*zz(4,3)*beta/(zz(3,1)*alpha) == Q(26,121)**2
    l = 2*mu/(1+mu**2)
    Phi = 1-l*mu-l*nu+mu*nu
    Psi = mu-l*nu+mu*nu-l*mu**2
    Xi = mu+l*nu-mu*nu-l*mu**2
    def H(x,y):
        return (Phi*Psi+nu*(l-mu)*(1+l)*Phi+nu*Psi*Xi*x*x*y*y
            +nu*(mu+nu)*(l-mu)*(1-l*mu)*(1-l*mu*x*x*y*y)
            +l*(mu+nu)*(1-l*mu-nu*(l-mu)*x*y)*((1-l*mu)*x+nu*(l-mu)*y))
    x,y = Q(5,6),Q(-5,3)
    assert t == 4*kappa_squared**2*(1-x*x)*(y*y-1)*(1+mu*x)*(1+mu*y)*(1+nu*x)*(1+nu*y)/((1-mu*nu)**2*(x-y)**4)
    assert z == kappa_squared*(1-x*y)*(2+(mu+nu)*(x+y)+2*mu*nu*x*y)/((1-mu*nu)*(x-y)**2)
    lam = sp.Integer(3)
    g,gt = ps_jet(sp.S.Zero,'t')
    assert g[0,0] == -H(y,x)/H(x,y) and g.det() == -t
    _,gz = ps_jet(sp.S.Zero,'z')
    u,v = 2*t*gt*g.inv(), gz*g.inv()
    frames = []
    for root in (lam,-t/lam):
        psi,dt = ps_jet(root,'t')
        _,dz = ps_jet(root,'z')
        assert 2*(root**2+t)*dt == (u+root*v)*psi
        assert (root**2+t)*dz == (t*v-root*u)*psi
        spectral_k = z+(root**2-t)/(2*root)
        f = 2*(spectral_k-a[0])*(spectral_k-a[1])*(spectral_k-a[2])/(spectral_k-a[3])**2
        assert psi.det() == root*f
        frames.append(psi)
    bilinear = frames[1].T*g.inv()*frames[0]
    assert bilinear == bilinear.T and bilinear.det() != 0


if __name__ == '__main__':
    coordinate_and_seed_checks()
    tangherlini()
    kerr()
    myers_perry()
    ps_point()
    print('PASS: BZ coordinates, seed, Tangherlini, Kerr, Myers–Perry, balanced ring point')
