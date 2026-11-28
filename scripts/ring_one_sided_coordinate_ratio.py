"""Certify the scalar interval cutoff for Y/Z using the native two-terminal horizon row."""
from flint import arb,ctx

from general_index_form import mixed
from ring_exterior_duality import check_arb
from ring_partial_interval import certified_returning_controls
from ring_terminal_cross_kernel import seven_controls


def scalar():
    ctx.prec=192
    m=arb(1)/40
    for i in range(128):
        a,b=arb(i)/256,arb(i+1)/256
        u=(1-a)/(1+a)
        D=u/(1+(1-(m*u).sqrt()).sqrt())**4
        B=b*(1+2*m)
        upper=(B+(B*B+4*D).sqrt())/2
        lower=(1-m)**2/(1+m*(1-a))
        assert upper<1 and (1-upper.sqrt())**2+lower-1>arb(1)/6000


def native(g):
    n=len(g.z)
    Y,Z=g.z[-2:]
    j2=g.spins[1];omega=g.velocities[0]
    z=g.right_axes[-1].f1/(Z-Y)
    # On an ordinary upper square the shifted H projection is obtained directly
    # from s*m=(s+epsilon)c²+j₂cw before any balance substitutions.
    eps=g.h+j2*g.velocities[1]
    vals=[]
    for idx,coord in ((n-2,Y),(n-1,Z)):
        c2=-mixed(g,0,0,coord,idx)
        mass=-mixed(g,0,2,coord,idx)
        vals.append(((coord-g.h)*mass/c2-(coord-g.h+eps))/j2)
    check_arb(z*(Y*vals[0]-Z*vals[1])-omega*(Z-Y))


if __name__=='__main__':
    scalar()
    for g in certified_returning_controls():native(g)
    for _,g in seven_controls():native(g)
    print('All 128 pressure-ratio boxes clear 1/6000; the native horizon relation passes on five rotating controls.')
