"""Recover every native parameter of the six-rod returning ring from exterior readings."""
from ring_exterior_duality import check_arb
from ring_partial_interval import certified_returning_controls
from general_index_form import mixed_rows


def recover(h,d,b,e,gamma,z,t,j2,w1,omega_j,upper_mixed_last,lower_pen,lower_end):
    """Use the canonical complement L on D=(1,1) and R on A,E=L."""
    S=d+b+e
    Z=h+S
    j1=omega_j/w1
    w2=(1-h-omega_j)/j2
    delta=upper_mixed_last/lower_end
    alpha=(1-delta)/w1
    beta=gamma/j2
    Ef0=(-t/lower_pen-delta*z)/w1
    Df0=w1-alpha
    Af0=w2-beta-Df0-Ef0
    Ef1=e*z
    Df1=b*t
    rho_minus_g=(alpha*(Z*(1+S)+gamma)-j1*Z)/j2
    Af1=rho_minus_g-j2*w1-j1*w2+b-Ef1
    return [d,b,e,j1,j2,w1,w2,Af0,Af1,Df0,Df1,Ef0,Ef1]


def check():
    for ring in certified_returning_controls():
        h=ring.h
        axis,D,E=ring.right_axes
        d,b,e=(x.length for x in (axis,D,E))
        w1,w2=ring.velocities
        j1,j2=ring.spins
        gamma=j2*ring.rods[0].upper[0]
        rr=ring.endpoint_residues()
        T=-4*rr[0]*rr[2]
        row=len(ring.rods)-1
        V=(row,ring.rods[row].inverse[2]+w1*ring.rods[row].inverse[0])
        R=(row,ring.rods[row].inverse[2])
        x=[ring.z[i] for i in ring.axis_corners()]
        m=[mixed_rows(ring,R,V,y,i) for i,y in zip(ring.axis_corners(),x)]
        u=[mixed_rows(ring,V,V,y,i) for i,y in zip(ring.axis_corners(),x)]
        ww=1-sum(u)
        momentum=ww*(1-h-gamma)+sum(y*(v-k) for y,v,k in zip(x,m,u))
        gs=-1 if j2<0 else 1
        recovered=recover(h,d,b,e,gamma,E.f1/e,D.f1/b,gs*(T*gamma*(h+gamma)).sqrt(),
                          (1 if w1>0 else -1)*ww.sqrt(),momentum,m[-1],2*rr[-3],2*rr[-1])
        for a,b0 in zip(recovered,[d,b,e,j1,j2,w1,w2,axis.f0,axis.f1,D.f0,D.f1,E.f0,E.f1]):
            check_arb(a-b0)
    print('All thirteen native parameters recovered on three signed six-rod controls.')


if __name__=='__main__':
    check()
