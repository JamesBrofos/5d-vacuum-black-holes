"""Exact dyadic-box exclusion of the seven-rod winding-two minus turn at zero projection."""
from fractions import Fraction as F
from collections import Counter

def exclude_box(box):
    (x,X),(z,Z),(r,R),(k,K),(alpha,Alpha)=box
    b=1-3*X/5
    # tau >= z, a >= (1-z^2)^2 (1-rho*k/tau).
    a=(1-Z*Z)**2*max(0,1-R*K/z)
    m=min(2-z-a*(2-z-(1-z)*R),(F(7,5)+F(13,18)*Alpha-r*z-k)/b)
    if m<=0 or m*K<max(0,r-1,1-R)**2:
        return 'affine, angular and third moment'
    N=alpha+r*z+k+m*b
    G=m*alpha*(1+x)+b
    if m*(1-x*x)*G <= N*(b*x*G+alpha**2*b*b*(1+x)):
        return 'first pressure'
    return None

def certify_inequalities():
    box=tuple((F(a),F(b)) for a,b in ((0,F(1,2)),(F(1,2),1),(0,F(5,2)),(0,1),(1,3)))
    work=[(box,0)]; counts=Counter(); depth_max=0
    while work:
        box,depth=work.pop()
        reason=exclude_box(box)
        if reason:
            counts[reason]+=1;depth_max=max(depth_max,depth);continue
        if depth >= 40:
            raise ArithmeticError(f'Unresolved rational box {box}')
        i=max(range(5),key=lambda j:(box[j][1]-box[j][0])*(5,7,2,4,3)[j])
        l,h=box[i];m=(l+h)/2
        for side in ((l,m),(m,h)):
            work.append((box[:i]+(side,)+box[i+1:],depth+1))
    assert sum(counts.values()) == 2023 and depth_max == 31
    print('Exact terminal boxes',dict(counts),'maximum bisection depth',depth_max)


def verify_signed_moments(g):
    from general_index_form import mixed
    from ring_exterior_duality import check_arb
    A,B,D = g.left_axes
    assert (A.direction,B.direction,D.direction) == ((1,0),(1,1),(2,1))
    s,t,d,Y,Z = g.z[1:]
    sigma = g.spins[0]
    beta = g.rods[0].upper[0]
    z,tau = A.f1/s,A.f0-beta*A.f1/s
    p = g.endpoint_residues()
    first_pivot,r,r1 = -2*p[0],-2*p[2],-2*p[4]
    rho = (Y-s)*r*tau/sigma
    a = (t-s)/t
    amp = mixed(g,1,2,t,2)/mixed(g,2,2,t,2)
    other = mixed(g,0,2,t,2)/mixed(g,2,2,t,2)
    check_arb(amp-rho+1)
    check_arb(other-a+(a+(1-a)*z)*amp)
    check_arb(-Y*first_pivot*beta/sigma-(1-a)*(2-z)-a*(1-z)*rho)
    T = (Y-t)*g.time_measure('right')[2][1]
    k = T/sigma
    check_arb(k*(Y-t)*r1-sigma)
    U=(Z-d)*g.time_measure('left')[-1][1]
    E=[(Y-node)*weight for node,weight in g.time_measure('right')[:-1]]
    check_arb(3*sigma**2-sum((1+d-node)*e for node,e in zip(g.z[:3],E))+(1+Z-Y)*U)
    for pos,i in ((0,0),(s,1),(t,2)):
        product=(-2*p[2*i])*(2*p[2*i+1])
        check_arb((d-pos)*(product-1)-1-U/(Z-pos))


def controls():
    import sympy as sp
    from general_rod_system import verify_signed
    from ring_family import balanced_ring,two_spin_control
    from ring_split_horizon_time_projection import control
    verify_signed_moments(control('three','2,-1,0'))
    for ring in (balanced_ring(sp.Rational(1,2),sp.Rational(25,12)),two_spin_control()):
        verify_signed(ring)
        assert len(ring.axis_corners())==1 and not any(ring.balance())


if __name__=='__main__':
    certify_inequalities()
    controls()
