"""Independent original-matrix and scalar checks for the split-ring pressure proof."""

import json
from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path

import sympy as sp
from flint import arb

from general_rod_search import Diagram, complement
from general_rod_system import Axis, GeneralRodSystem
from ring_gauge_interval import certify
from ring_seven_projection_gap_review import balanced_controls, interpolate, load_control
from ring_split_first_mixed_cost_review import four_plus_one, reverse_time


def exact_identities():
    s, d, h, W, i, xi = sp.symbols('s d h W i xi')
    P, r, g, G, x, v = sp.symbols('P r g G x v')
    l, Y, Z = d-s, d+h, d+W
    a, y = s/d, W/(l+W)
    theta = 1-a*y
    B, Bs = g**2+d*(2*g-1), G**2+l*(2*G-1)

    def equal(left, right):
        assert sp.factor(left-right) == 0

    # Keep the endpoint factors for zero weights and for the endpoint nodes.
    equal(l/(xi-s)-theta*d/xi, s*l*(Z-xi)/(xi*(xi-s)*(Z-s)))
    equal(W/(Z-i)-y, W*(i-s)/((Z-i)*(Z-s)))
    equal(Y*(l+W)-Z*(Y-s), s*(W-h))
    equal(Y/xi-(Y-s)/(xi-s), s*(xi-Y)/(xi*(xi-s)))
    equal(Y*(d+1)-(Y-s)*(l+1)-P*s*s, s*(1+Y+l-P*s))
    equal((G-g*theta)*(G+g*theta+2*l)-(Bs-theta*B),
          a*(g**2*theta*y+d*(2*g*theta-(1-y))))
    equal(1-(1-v)*v*4, (1-2*v)**2)
    equal(1-v*(2-v), (1-v)**2)
    m, u, w, delta = sp.symbols('m u w delta')
    equal(((m-delta*w)**2-(u-delta**2)*m).subs(u,m-w*w),
          m*(w-delta)**2+delta**2*w*w)

    # Test the spectrum-derived bounds after clearing the positive denominators.
    equal((1-v)/3-(sp.Rational(1,2)-v), (4*v-1)/6)
    factor = sp.Rational(13,24)-2*x/3
    equal(factor, (1-x)*sp.Rational(2,3)-sp.Rational(1,8))
    equal(g*factor-sp.Rational(13,24)*(g-(1-g)*x), x*(13-29*g)/24)
    q = Fraction
    assert (1-2*q(2,5))/q(2,5) == q(1,2)
    assert q(1,5)*(1-q(1,5)) == q(2,5)**2
    assert q(1,5)**2/(1-q(1,5)-q(1,5)**2) == q(1,19)
    assert (q(3,4)**2-q(8,7)*q(1,5)**2)-q(7,10)**2 == q(3,112)
    assert q(13,24)/q(2,5)-(1+q(1,19))*(q(15,14)+q(8,49)) == q(2435,44688)


def three_plus_two():
    file = Path(__file__).resolve().parents[1]/'data'/'ring-split-count-eight-32-plus.json'
    run = json.loads(file.read_text())['runs']['2']
    left, right = [tuple(map(tuple, run[side])) for side in ('left','right')]
    row = run['closest']
    data, box = certify(Diagram('independent eight-rod pressure control', left, right), row)
    lengths = data['lengths'][0]
    n, count = len(left), len(left)+len(right)
    h = lengths[n]
    j, omega2, *jumps = box
    ratio = arb(str(row['parameters'][count+1]))/arb(str(row['parameters'][count]))
    axes = [Axis(v, complement(v), lengths[i+int(i>=n)], *jumps[2*i:2*i+2])
            for i, v in enumerate(left+right)]
    return GeneralRodSystem(axes[:n], axes[n:], (j,j*ratio), ((1-h)/j-ratio*omega2,omega2))


def flip_second_coordinate(model):
    """Reflect the L coordinate and orient the first two axes again as R and (c,1)."""
    def flip(axis):
        p,n = axis.direction
        b,m = axis.complement
        epsilon = -1 if n else 1
        delta = -1 if not b else 1
        return Axis((epsilon*p,-epsilon*n), (delta*b,-delta*m), axis.length,
                    epsilon*axis.f0, epsilon*delta*axis.f1)

    j1,j2 = model.spins
    w1,w2 = model.velocities
    return GeneralRodSystem(tuple(map(flip,model.left_axes)), tuple(map(flip,model.right_axes)),
                            (j1,-j2), (w1,-w2))


def zero(value):
    assert value.contains(0) and abs(value)<arb('1e-35'), value


def positive_or_zero(value):
    if not value>0:
        zero(value)


def spectral(model, name):
    """Interpolate the doubled residues by LT (106),(119) away from every endpoint."""
    H = model.horizon
    nodes = model.z
    last = len(nodes)
    before, after = range(H), range(H,last)
    remote = range(H+1,last)
    first, second = model.left_axes[:2]
    c,n = second.direction
    assert first.direction==(1,0) and first.complement==(0,1) and n==1 and abs(c)==1
    tl,L,A,C,tr,R,F = (0,0),(0,2),(1,2),(2,2),(last,0),(last,2),(last-1,2)
    pairs = list(combinations_with_replacement(sorted((tl,L,A,C,tr,R,F)),2))
    entries = interpolate(model,pairs)

    def read(i,j,k):
        return entries[tuple(sorted((i,j)))][k]

    s,d,Y,Z = nodes[1],nodes[H-1],nodes[H],nodes[-1]
    l,W,e = d-s,Z-d,Z-Y
    h = Y-d
    P0,P,r0,r,q0,q = (-read(L,L,0),read(A,A,0),-read(A,A,1),read(C,C,1),
                        -read(F,F,last-1),read(R,R,last-1))
    # Interpolation is in y=2k. The native endpoint function returns residues in k.
    expected = model.endpoint_residues()
    for doubled, ref in zip((P0,P,r0,r,q0,q),
                            (-expected[0],expected[1],-expected[2],expected[3],-expected[-2],expected[-1])):
        zero(doubled-2*ref)
        assert doubled>0
    j,j2 = model.spins
    beta,alpha = model.rods[0].upper[0],-model.rods[-1].lower[0]
    z = first.f1/s
    tau = first.f0-beta*z
    w = c-z
    E = {k:-(Y-nodes[k])*read(tl,tl,k) for k in before}
    M = {k:(nodes[k]-d)*read(tr,tr,k) for k in after}
    EL,ER = sum(E.values()),sum(M.values())
    for atom in (*E.values(),*M.values()):
        positive_or_zero(atom)
    if name=='seven zero':
        zero(E[H-1])
        zero(M[H])
    zero(EL+ER-1+h)
    zero(E[0]-Y*P0*beta**2)
    zero(E[1]-(Y-s)*r0*tau**2)
    zero(M[last-1]-W*q*alpha**2)

    # Check each native spin before squaring. A signed time reversal changes both sides.
    for axis,spin,start in ((L,j2,0),(A,j,1),(C,c*j+j2,2)):
        zero(spin+sum((Y-nodes[k])*read(tl,axis,k) for k in range(start,H)))
    zero(j+sum((nodes[k]-d)*read(tr,R,k) for k in after))
    zero(EL**2-j2**2+sum((Y-nodes[k])*E[k] for k in before)
         -ER**2+j**2-sum((nodes[k]-d)*M[k] for k in after))
    zero(read(C,C,0)-P*w*w)
    zero(read(C,C,1)-r)
    angular = 1-c*c+sum(read(C,C,k) for k in range(2))
    den = 1-sum(read(tl,tl,k) for k in range(2))
    zero(den-1-P0*beta**2-r0*tau**2)
    tail = sum(E[k] for k in range(2,H))
    tail2 = sum((Y-nodes[k])*E[k] for k in range(2,H))
    positive_or_zero(angular*(tail**2+den*tail2)-den*(c*j+j2)**2)

    def shifted(k):
        return read(tr,tr,k)+2*alpha*read(tr,R,k)+alpha**2*read(R,R,k)

    N = sum((nodes[k]-d)*shifted(k)/(Z-nodes[k]) for k in range(H,last-1))
    Nremote = sum((d-nodes[k])*read(R,R,k)/(Z-nodes[k]) for k in range(H-1))
    zero(N-1+alpha**2-alpha**2*Nremote+W*(1-1/(q0*q)))
    positive_or_zero(N)
    positive_or_zero(e*(ER-M[last-1])*N-(ER-alpha*j)**2)
    assert N<1/(1+q*alpha**2)
    right_angular = sum((nodes[k]-d)*read(R,R,k) for k in after)
    spent = sum((nodes[k]-d)*(read(A,A,k)+read(R,R,k)-2*read(A,R,k)) for k in range(last))
    zero(spent)
    zero(read(A,A,0)+read(R,R,0)-2*read(A,R,0)-(P-1)**2/P)
    positive_or_zero(ER*right_angular-j*j)
    positive_or_zero(d*(P-1)**2/P-l*r0+l+W*(P-1)-right_angular)

    B = sum(d*M[k]/nodes[k] for k in after)
    Bs = sum(l*M[k]/(nodes[k]-s) for k in after)
    y,theta = W/(Z-s),l*Z/(d*(Z-s))
    zero(d*d*(P0*P-1)-d-B)
    zero(l*l*(r0*r-1)-l-Bs)
    zero(Bs-theta*B-sum(s*l*(Z-nodes[k])*M[k]/(nodes[k]*(nodes[k]-s)*(Z-s)) for k in after))
    zero(e*W*q0*q-e*W-W-sum(W*E[k]/(Z-nodes[k]) for k in before))
    zero(e*W*q0*q-e*W-W-y*(EL-E[0])-W/Z*E[0]
         -sum(W*(nodes[k]-s)*E[k]/((Z-nodes[k])*(Z-s)) for k in range(1,H)))
    pressure_tail = sum(s*M[k]*(nodes[k]-Y)/(nodes[k]*(nodes[k]-s)) for k in after)
    zero(P0*P*d*Y-r0*r*l*(Y-s)-P*s*s-s*(1+Y+l-P*s)-pressure_tail)
    if len(model.right_axes)==2:
        assert arb('0.0238450')<pressure_tail<arb('0.0238451')
    direction = ((L,1),(A,c),(C,-1))
    phi = s*s*(1-z*z)+(P*z*z-P0)*d*Y+(r-r0*w*w)*l*(Y-s)
    left_cost, right_cost = arb(0),arb(0)
    for k in (*range(2,H-1),*remote):
        contraction = sum(v*w*read(a,b,k) for a,v in direction for b,w in direction)
        cost = -(d-nodes[k])*(Y-nodes[k])*contraction
        positive_or_zero(cost)
        if k<H:
            left_cost += cost
        else:
            right_cost += cost
    zero(phi-left_cost-right_cost)
    print(name, 'c', c, 'weighted angle', right_angular.str(8),
          'ordinary correction to (8)',pressure_tail.str(8))
    return (ER,phi,(ER-alpha*j)**2,angular,den)


if __name__=='__main__':
    exact_identities()
    for sheet in ('negative','zero','positive'):
        m=load_control(sheet)
        spectral(m,'seven '+sheet)
    eight=three_plus_two()
    canonical=spectral(eight,'eight 3+2')
    for data,name in ((flip_second_coordinate(eight),'eight reflected angular generator'),
                      (reverse_time(eight),'eight reversed spin'),
                      (reverse_time(flip_second_coordinate(eight)),'eight both reversals')):
        for v,w in zip(canonical,spectral(data,name)):
            zero(v-w)
    spectral(four_plus_one(),'eight 4+1')
    balanced_controls()
