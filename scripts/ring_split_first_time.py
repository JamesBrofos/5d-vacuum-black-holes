"""Two-sided ordinary masses in the signed split-ring moment and first-time obstruction."""
import sympy as sp

from ring_doubleton_classification import bernstein


def scalar():
    M,t,w=sp.symbols('M t w')
    threshold=sp.Rational(13,25)
    assert (1-threshold**2)**2<2*threshold**2 and 2*threshold**2<1
    polynomial=M*(1-t-M/2)**2*(1-t**2*M)-(1-(1+t)*M)*(M*(1+t**3)-t)
    boxes=[]
    assert bernstein(polynomial.subs(t,threshold*w),(M,w),boxes)==(4,3)
    assert len(boxes)==8
    print('Exact bidegree (4,3) certificate:',boxes)


def verify(model,exact=False):
    from flint import arb
    from general_index_form import mixed,mixed_rows
    from ring_exterior_duality import check_arb,check_sympy
    check=check_sympy if exact else check_arb
    zero=sp.S.Zero if exact else arb(0)
    H=model.horizon;N=len(model.rods)-1
    residues=model.endpoint_residues()
    P0,P,r0,r1,q0,q1=[residues[i]*f for i,f in ((0,-2),(1,2),(2,-2),(3,2),(-2,-2),(-1,2))]
    s=model.z[1]; d,Y=model.z[H-1:H+1]; Z=model.z[-1]
    l,h,W=d-s,Y-d,Z-d
    left=model.time_measure('right'); right=model.time_measure('left')
    beta=model.rods[0].upper[0]; alpha=-model.rods[-1].lower[0]
    A=model.left_axes[0]; assert A.direction==(1,0) and A.complement==(0,1)
    tau=A.f0-beta*A.f1/s
    m=(Y-s)*r0*tau; u=W*q1*alpha
    E0=Y*left[0][1]; V=(Y-s)*left[1][1]; U=W*right[-1][1]
    X=h*left[-1][1]; B=h*right[0][1]
    S=sum(((Y-x)*a for x,a in left[2:-1]),zero)
    R=sum(((x-d)*a for x,a in right[1:-1]),zero)
    check(E0+U+V+X+B+S+R-(1-h))
    assert (l+h)**2*r0*r1>B+l/(l+W)*(U+R)
    assert W**2*q0*q1>X+W/(l+W)*(V+S)

    tl=(0,model.rods[0].inverse[0]); axis=(1,model.rods[1].inverse[2])
    j=model.spins[0]
    G=zero
    for i in range(2,H):
        pos=model.z[i]
        tt,ta,aa=[-mixed_rows(model,one,two,pos,i) for one,two in
                  ((tl,tl),(tl,axis),(axis,axis))]
        G+=(Y-pos)/(pos-s)*(tt-2*tau*ta+tau*tau*aa)
    remote=sum(((model.z[i]-Y)/(model.z[i]-s)*(-mixed(model,1,1,model.z[i],i))
                for i in range(H+1,N)),zero)
    check(G-1-tau*tau+Y/s*(P*tau*tau-P0*beta*beta)+(l+h)*(1-1/(r0*r1))-tau*tau*remote)
    spin_slack=l*(S+X)*G-(S+X-tau*(j-m))**2
    if exact:
        assert spin_slack>=0
    elif len(model.left_axes) == 2:
        check(spin_slack)
    else:
        assert spin_slack>0

    def squares(i):
        return mixed(model,N,N,model.z[i],i),mixed(model,1,1,model.z[i],i)
    for pivot,index,sgn in ((d,H,1),(Y,H-1,-1)):
        budget=pivot*(P-1)**2/P
        for i in range(1,H-1):
            R_sq,A_sq=squares(i)
            budget-=(pivot-model.z[i])*(-A_sq-R_sq)
        for i in range(H+1,N):
            R_sq,A_sq=squares(i)
            budget-=(model.z[i]-pivot)*(R_sq+A_sq)
        check(budget-h*sgn*sum(squares(index)))
    left_cost=sum(((Y-model.z[i])*(-squares(i)[1]) for i in range(2,H)),zero)
    right_cost=sum(((model.z[i]-d)*squares(i)[0] for i in range(H,N-1)),zero)
    for slack in ((S+X)*left_cost-(j-m)**2,(B+R)*right_cost-(j-u)**2):
        if exact:
            assert slack>=0
        elif slack.contains(0):
            check(slack)
        else:
            assert slack>0
    if len(model.left_axes)>2 and len(model.right_axes)>1 and not exact:
        assert R>0 and S>0
        print('Both additional ordinary time masses are positive:',float(S),float(R))


def rotating_eight():
    from flint import arb
    from general_rod_search import Diagram,R,L,complement
    from general_rod_system import Axis,GeneralRodSystem
    from ring_gauge_interval import certify
    model=Diagram('eight rod split tails',(R,L,R),(R,L))
    numbers=('0.27 0.33 0.18 0.23 0.41 0.13 -0.2 0.16983860884266924 -0.22621042003299524 '
             '0.012841423399314345 0.00019905296420522287 -0.04712880122758921 '
             '0.00329028093538125 0.023601358757297124 0.001512461297786241 '
             '0.03146755411655226 0.004786703356129022 -0.04191402207598594 '
             '0.000872144868546593').split()
    data,box=certify(model,dict(parameters=numbers,h='0.932678896843854'))
    h=arb('0.932678896843854')
    j,w2,*jumps=box
    ratio=-arb(20)/13
    rods=[Axis(v,complement(v),arb(numbers[i]),*jumps[2*i:2*i+2])
          for i,v in enumerate((*model.left,*model.right))]
    return GeneralRodSystem(rods[:3],rods[3:],(j,j*ratio),((1-h)/j-ratio*w2,w2))


if __name__=='__main__':
    scalar()
    from ring_split_horizon_time_projection import control
    for kind,key in (('three','2,-1,0'),('three','2,1,1'),('two','2,-1,0'),('two','1,1,-1')):
        verify(control(kind,key))
    verify(rotating_eight())
    from general_balanced_corner_controls import alternating
    Q=sp.Rational
    verify(alternating((Q(1,5),Q(2,7),Q(3,8),Q(4,9)),(Q(2,9),Q(5,8),Q(4,11))),True)
    from ring_family import balanced_ring,two_spin_control
    from general_rod_system import verify_signed
    for ring in (balanced_ring(Q(1,2),Q(25,12)),two_spin_control()):
        verify_signed(ring)
        assert len(ring.axis_corners())==1 and not any(ring.balance())
