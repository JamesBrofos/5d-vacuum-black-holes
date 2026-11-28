"""The horizon determinant reads the weighted difference of its adjacent axis rows."""
import sympy as sp

from general_balanced_corner_controls import alternating
from general_index_form import mixed
from general_rod_system import verify_signed
from ring_family import balanced_ring, two_spin_control


def energy(model):
    H=model.horizon
    D,E=H-1,H+1
    v=sp.Matrix(model.rods[D].inverse[2,1:])
    assert list(v) == list(model.rods[E].inverse[2,1:])
    d,Y=model.z[D:E]
    h=Y-d
    midpoint=(Y+d)/2
    P=sp.eye(2).row_join(-sp.Matrix(model.spins)/2)
    matrix=-P*sp.Matrix(model.adapted(H,midpoint))*P.T
    p=verify_signed(model)
    c=(1/(4*p[2*D]*p[2*D+1])+1/(4*p[2*H]*p[2*H+1]))/2
    total=sp.S.Zero
    differences=[]
    endpoints=[sp.S.Zero,sp.S.Zero]
    for i in model.axis_corners():
        x=model.z[i]
        sign=1 if x<d else -1
        diff=sign*(mixed(model,D,D,x,i)-2*mixed(model,D,E,x,i)+mixed(model,E,E,x,i))
        assert diff>=0
        row=sp.Matrix([[v[0],v[1],-(x-d)/h*(v.T*sp.Matrix(model.spins))[0]]])
        value=sign*(row*sp.Matrix(model.adapted(H,x,i))*row.T)[0]
        assert value==((x-d)*(x-Y)/h)**2*diff
        total+=abs((x-d)*(x-Y)/(midpoint-x))*diff
        differences.append(diff)
        endpoints[0]+=abs(x-d)*diff
        endpoints[1]+=abs(x-Y)*diff
    J=(v.T*sp.Matrix(model.spins))[0]
    assert endpoints[0]==h*2*p[2*H+1]+2*p[2*H]*J**2/h
    assert endpoints[1]==-h*2*p[2*D]-2*p[2*D+1]*J**2/h
    assert (v.T*matrix*v)[0]*4==total
    assert c*total<=4*matrix.det()<=1
    if len(model.left_axes)==2 and len(model.right_axes)==1:
        s,_,_=model.left_axes[0].length,model.left_axes[1].length,model.right_axes[0].length
        z=model.left_axes[0].f1/s
        b=model.right_axes[0].direction[0]
        P0,r,q=2*p[1],2*p[3],-2*p[-2]
        Z=model.z[-1]
        g=s/(Z-s)
        cross=-mixed(model,1,E,Z,len(model.z)-1)
        assert differences==[(P0*(b-z)-b-cross)**2/P0,
                            (r-g-b*z-(1+g)*z*cross)**2/r,
                            (1+g+(b+g*z)*cross-q)**2/q]
    print(len(model.rods),"rods; midpoint weighted energy",total,"multiplier",c)


def rotating(b,spin_ratio,h,seed):
    import numpy as np
    from flint import arb
    from general_rod_search import Diagram,Kernel,complement
    from general_rod_system import Axis,GeneralRodSystem
    from ring_gauge_interval import certify
    diagram=Diagram("six spatial energy",((1,0),(b,1)),((b,1),))
    row=dict(h=h,parameters=[1,1,1,"0.01",format(spin_ratio/100, ".12g"),*seed])
    data,box=certify(diagram,row)
    k=Kernel(diagram)
    j1,w2=box[:2]
    spin_ratio=arb(str(spin_ratio))
    j2=spin_ratio*j1
    h=arb(h)
    w1=(1-h-w2*j2)/j1
    jumps=list(box[2:])
    axes=[Axis(v,complement(v),arb(1),jumps[2*i],jumps[2*i+1])
          for i,v in enumerate((*diagram.left,*diagram.right))]
    model=GeneralRodSystem(axes[:2],axes[2:],(j1,j2),(w1,w2))
    H,D,E=3,2,4
    r=data['residues'][0]
    d,Y=model.z[D:E]
    mid=(Y+d)/2
    s=arb(1)
    gg=s/(model.z[-1]-s)
    J=(b+spin_ratio)*j1
    ca=k.base[1]@np.array([-jumps[0],-jumps[1],s],dtype=object)
    z=-ca[2]/s
    P,R,Q=2*r[1],2*r[3],-2*r[-2]
    cross=-mixed(model,1,E,model.z[-1],4)
    squares=[(P*(b-z)-b-cross)**2/P,(R-gg-b*z-(1+gg)*z*cross)**2/R,
             (1+gg+(b+gg*z)*cross-Q)**2/Q]
    sums=[arb(0),arb(0)]
    def check(value):
        assert value.contains(0) and abs(value)<arb("1e-45"),value
    for i,pred in zip(model.axis_corners(),squares):
        x=model.z[i]
        sign=1 if x<d else -1
        delta=sign*(mixed(model,D,D,x,i)-2*mixed(model,D,E,x,i)+mixed(model,E,E,x,i))
        check(delta-pred)
        projection=np.array([b,1,-(x-d)*J/h],dtype=object)
        weight=sign*(projection@model.adapted(H,x,i)@projection)
        check(weight-((x-d)*(x-Y)/h)**2*delta)
        sums[0]+=abs(x-d)*delta
        sums[1]+=abs(x-Y)*delta
    check(sums[0]-h*2*r[2*H+1]-2*r[2*H]*J**2/h)
    check(sums[1]+h*2*r[2*D]+2*r[2*D+1]*J**2/h)
    print("rotating endpoint energies",sums[0].str(14),sums[1].str(14))


if __name__=="__main__":
    q=sp.Rational
    for model in (balanced_ring(q(1,2),q(25,12)),two_spin_control(),
                  alternating((q(2,5),q(5,7)),(q(1,8),)),
                  alternating((q(1,6),q(2,7),q(3,8),q(4,9)), (q(5,11),))):
        energy(model)
    seed=[.0114204,-.0107170,.00353013,.363021,-.000259178,
          -.331949,-.00199164,-.160721]
    rotating(2,-2,"0.99967146",seed)
    rotating(2,-1.999,"0.99967146",seed)
