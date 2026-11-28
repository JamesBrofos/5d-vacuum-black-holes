"""Original six-rod spatial transports and the single-spin determinant certificate."""

import sympy as sp
from sympy.polys.domains import ZZ
from sympy.polys.rings import ring

from five_rod_system import RodSystem


def spatial_transports():
    d, D, e, h, x, w, z = sp.symbols('d D e h x w z')
    X, Y, Z = h+d, h+d+D, h+d+D+e
    y, p, r, u = sp.symbols('y p r u')
    cols = [sp.Matrix([-x, d+2*x]), sp.Matrix([-D*(w-1), D*w]),
            sp.Matrix([-e*z, e])]
    rows = [sp.Matrix([[m, 1]]) for m in (2, 1, 0)]
    pole = [X, Y, Z]
    transfer = [sp.eye(2) + col*row/(y-P) for col, row, P in zip(cols, rows, pole)]
    left = sp.Matrix([[0, 1]])
    right = left.T
    k = (D-(D+e*z)*w)/(D+e)
    eta = 1-w-k
    prefixes, suffixes = [], []
    for i in range(3):
        prefix, suffix = left, rows[i]
        for T in transfer[:i]:
            prefix = prefix*T.subs(y, pole[i])
        for T in transfer[i+1:]:
            suffix = suffix*T.subs(y, pole[i])
        prefixes.append((prefix*cols[i])[0])
        suffixes.append((suffix*right)[0])
    assert all(sp.cancel(a-b)==0 for a,b in zip(suffixes, (-k, z, 1)))
    core = d+2*x
    coeff = (e*(1-2*z)+(1-z)*D*(2-w))/(D+e)
    expected = [core, D*w+core*(2-w), e+(1-z)*D*w+core*coeff]
    assert all(sp.cancel(a-b)==0 for a,b in zip(prefixes, expected))
    assert sp.cancel((1-z)*(2-w)-coeff-eta)==0
    assert sp.cancel(eta-e*(1-(1-z)*w)/(D+e))==0
    assert sp.cancel(z*w+k-D*eta/e)==0
    # The earlier D lower column at X in the last three axis rows, from (119).
    data = RodSystem((2,1,0), (d,D,e), ((0,x),(0,D*(w-1)),(0,e*z)), (0,0), (0,0))
    DD, EE = data.rods[3:5]
    col = sp.Matrix(EE.inverse)*sp.Matrix(data.transition(3,1+d,True))*sp.Matrix(DD.basis)*sp.Matrix([0,0,1])
    assert (col-sp.Matrix([0,-D*(w-1),w])).applyfunc(sp.cancel)==sp.zeros(3,1)
    RR = sp.Matrix([[0,-1/(X-Z),e*z/(X-Z)]])
    assert sp.cancel((RR*col)[0]-k)==0
    # Nonzero angular velocities and time jumps test the reduced spatial transfer
    # against the original 3-by-3 collected product, away from the equations.
    Q = sp.Rational
    sample = RodSystem((2,1,0), (Q(1,3),Q(2,7),Q(5,8)),
                       ((Q(4,9),Q(-2,9)),(Q(-1,7),Q(3,10)),(Q(1,5),Q(3,11))),
                       (Q(2,5),Q(0)), (Q(1,2),Q(2,11)))
    L, H, *finite, R = sample.rods
    points = list(sample.z[2:])
    vals = {h:sample.h,d:sample.lengths[1],D:sample.lengths[2],e:sample.lengths[3],
            x:finite[0].upper[1],w:1+finite[1].upper[1]/sample.lengths[2],
            z:finite[2].upper[1]/sample.lengths[3]}
    axes = [sp.Matrix(f.basis)*sp.Matrix([-f.upper[0],-f.upper[1],length])
            for f,length in zip(finite,sample.lengths[1:])]
    axes_rows = [sp.Matrix([f.inverse[2]]) for f in finite]
    T = [sp.eye(3)+v*l/(y-P) for P,v,l in zip(points,axes,axes_rows)]
    T_H = sp.eye(3)+(sp.Matrix(H.basis)*sp.Matrix([-H.upper[0],-H.upper[1],sample.h]))*sp.Matrix([H.inverse[2]])/(y-sample.h)
    for i,P in enumerate(points):
        pref = sp.Matrix(L.x(L.upper, P, True))*T_H.subs(y,P)
        for t in T[:i]:
            pref = pref*t.subs(y,P)
        assert (pref*axes[i])[2]*P==prefixes[i].subs(vals)
        suff = axes_rows[i]
        for t in T[i+1:]:
            suff = suff*t.subs(y,P)
        assert -(suff*sp.Matrix(R.x(R.lower,P-points[-1])))[2]==suffixes[i].subs(vals)
    print('Six-rod prefix, suffix, and earlier lower columns agree with the original transfers.')


def determinant_certificate():
    # Positive coordinates u-2, r-u-1, p-r, v-1, zw-v, w(1-z).
    pol, U, R, P, V, T, B = ring('U,R,P,V,T,B', ZZ)
    u = 2+U
    r = u+1+R
    p = r+P
    v = 1+V
    w = v+T+B
    wz = v+T
    # diag(w,1,w) times M times diag(w,1,w), using three upper triangles.
    DD = (r-p)*w**2+u*B**2
    DE = u*B-w-p*w**2
    DR = w**2*(1+p*v)
    EE = u-1-r-p*w**2
    ER = r*wz+p*w**2*v
    RR = (1-u)*w**2-r*wz**2-p*w**2*v**2
    certificate = DD*EE*RR+2*DE*DR*ER-DD*ER**2-EE*DR**2-RR*DE**2
    assert len(certificate)==1160 and min(certificate.values())==1
    assert all(c>0 for c in certificate.values())
    # Recompute the six polynomials independently from the displayed unscaled M.
    q, rr, uu, zz, ww, vv = sp.symbols('p r u z w v')
    A = sp.Matrix([[rr+uu*(1-zz)**2,uu*(1-zz)-1,1],
                   [uu*(1-zz)-1,uu-1-rr,rr*zz], [1,rr*zz,1-uu-rr*zz**2]])
    c = sp.Matrix([1,ww,-vv]); scale=sp.diag(ww,1,ww)
    orig = scale*(A-q*c*c.T)*scale
    new = dict(zip((q,rr,uu,zz,ww,vv),(p.as_expr(),r.as_expr(),u.as_expr(),
               wz.as_expr()/w.as_expr(),w.as_expr(),v.as_expr())))
    for index,entry in zip(((0,0),(0,1),(0,2),(1,1),(1,2),(2,2)),(DD,DE,DR,EE,ER,RR)):
        assert pol.from_expr(sp.cancel(orig[index].subs(new, simultaneous=True)))==entry
    print('The scaled determinant has 1,160 strictly positive integer coefficients.')


def controls():
    Q = sp.Rational
    h,s,S = Q(1,1000), Q(1,99), Q(1,8)
    d = s-Q(1,9999)
    r,u,z = Q(10),Q(3),Q(99,100)
    p2 = 1+1/d
    # Time and the previous scalar contractions hold at this point. The new
    # v bound and left squared norm already rule out every real choice of w.
    assert r*(h+s)<(u-1)*(h+S)
    assert p2>r*r and r*(r-u)**2>u*(u-1)
    ring_case = RodSystem((0,), (Q(9,7),), ((Q(0),Q(0)),), (Q(8,7),Q(0)), (Q(1,2),Q(0)))
    residues = 2*ring_case.endpoint_residues()
    assert -residues[-2]==residues[-1]==Q(4,3)
    assert -residues[0]+1/residues[-1]==1
    print('The previous strict scalar point fails the new necessary bound for every w; the single-corner ring balances.')


if __name__=='__main__':
    spatial_transports()
    determinant_certificate()
    controls()
