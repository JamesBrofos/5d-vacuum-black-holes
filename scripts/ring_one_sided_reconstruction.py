"""Recover any returning one-sided native ring from ordinary angular readings and two signs."""
import numpy as np
import sympy as sp
from flint import arb

from general_index_form import mixed
from general_rod_system import Axis
from ring_exterior_duality import check_arb,check_sympy
from ring_family import two_spin_control
from ring_partial_interval import certified_returning_controls


def spatial_jump(axis):
    return axis.rod().basis[1:,1:]@np.array([-axis.f1,axis.length],dtype=object)


def angular_readings(axes):
    """Products in physical generator order; first spatial jump does not enter."""
    s=list(np.cumsum([a.length for a in axes]))
    c=[spatial_jump(a) for a in axes]
    v=[np.array(a.direction,dtype=object) for a in axes]
    eye=np.eye(2,dtype=int)
    def product(start,stop,y):
        out=eye
        for j in range(start,stop):
            out=out@(eye+np.outer(c[j],v[j])/(y-s[j]))
        return out
    left=np.array([0,1],dtype=object)
    g=[v[i]@product(i+1,len(axes),s[i])@left for i in range(len(axes))]
    n=[1,*(v[0]@product(1,i,s[i])@c[i]/(s[i]-s[0]) for i in range(1,len(axes)))]
    return g,n


def root(x):
    if isinstance(x,arb):
        return x.sqrt()
    if isinstance(x,(float,np.floating)):
        if x<=0:
            raise ValueError("The projected native chart needs positive time and angular radicands.")
        return np.sqrt(x)
    return sp.sqrt(x)


def reconstruct(axes,h,gamma,primary_velocity_sign,second_spin_sign,outgoing,incoming):
    """The first and last axes use L as axis and R as complementary generator."""
    assert axes[0].direction==axes[-1].direction==(0,1)
    assert axes[0].complement==axes[-1].complement==(1,0)
    S=sum(a.length for a in axes)
    x=[h+s for s in np.cumsum([a.length for a in axes])]
    Z=x[-1]
    g,n=angular_readings(axes)
    c2=[a*a/p for a,p in zip(g,outgoing)]
    u=[a*a/p for a,p in zip(n,incoming)]
    m=[a*b for a,b in zip(g,n)]
    T,w=1-sum(c2),1-sum(u)
    omega1=primary_velocity_sign*root(w)
    j2=second_spin_sign*root(T*gamma*(h+gamma))
    j1=(w*(1-h-gamma)+sum(y*(a-b) for y,a,b in zip(x,m,u)))/omega1
    omega2=(1-h-omega1*j1)/j2
    delta=m[-1]/incoming[-1]
    alpha=(1-delta)/omega1
    D=lambda y:y*(y+1-h)+gamma
    c=[spatial_jump(a) for a in axes]
    other=sum(col[1]*a.direction[0]+col[0]*a.direction[1] for col,a in zip(c[1:],axes[1:]))
    f1=(alpha*D(Z)-j1*Z)/j2-j2*omega1-j1*omega2+other
    c[0]=np.array([-f1,axes[0].length],dtype=object)
    slope=np.array([alpha,0],dtype=object)
    constant=np.array([alpha*(1+S)-j1,j2],dtype=object)
    times=[]
    for a,lower,col in reversed(list(zip(axes,[h,*x[:-1]],c))):
        rate=slope@col
        f=(lower*rate+constant@col)/D(lower)
        times.append(f)
        v=np.array(a.direction,dtype=object)
        slope=slope+f*v
        constant=constant+(f*(1-h+lower)-rate)*v
    return (j1,j2,omega1,omega2,f1,*times[::-1])


def balanced_reconstruction(axes,h,gamma,velocity_sign,second_spin_sign):
    s=np.cumsum([a.length for a in axes])
    pivots=[root(1+1/v+gamma/(v*(h+v))) for v in s]
    return reconstruct(axes,h,gamma,velocity_sign,second_spin_sign,pivots,pivots)


def verify(model,check):
    axes=model.right_axes
    initial=[Axis(a.direction,a.complement,a.length,0,0 if i==0 else a.f1) for i,a in enumerate(axes)]
    g,n=angular_readings(initial)
    for idx,a,nu in zip(model.axis_corners(),g,n):
        y=model.z[idx]
        check(-mixed(model,0,idx,y,idx)-a)
        check(-mixed(model,0,2,y,idx)-a*nu)
    res=model.endpoint_residues()
    p=[-2*res[2*i] for i in model.axis_corners()]
    l=[2*res[2*i+1] for i in model.axis_corners()]
    j1,j2=model.spins
    w1,w2=model.velocities
    recovered=reconstruct(initial,model.h,j2*model.rods[0].upper[0],1 if w1>0 else -1,
                          1 if j2>0 else -1,p,l)
    for a,b in zip(recovered,[j1,j2,w1,w2,axes[0].f1,*(v.f0 for v in axes)]):
        check(a-b)


if __name__=='__main__':
    for a in (-1,1):
        for b in (-1,1):
            verify(two_spin_control(a,b),check_sympy)
    for m in certified_returning_controls():
        verify(m,check_arb)
    from ring_terminal_cross_kernel import seven_controls
    for _,m in seven_controls():
        verify(m,check_arb)
    print('Angular-only one-sided recovery passed the four spin orientations and five signed six- and seven-rod controls.')
