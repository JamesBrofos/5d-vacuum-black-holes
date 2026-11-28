"""The first finite-axis time row, its shifted value and its angular Schur bound."""
import numpy as np
from flint import arb

from general_index_form import mixed, mixed_rows
from general_rod_search import Diagram,Kernel,complement
from general_rod_system import Axis,GeneralRodSystem
from ring_gauge_interval import certify


def check(b,ratio,target,seed):
    diagram=Diagram("six inner time",((1,0),(b,1)),((b,1),))
    data,box=certify(diagram,dict(h=target,parameters=[1,1,1,"0.01",format(ratio/100,".12g"),*seed]))
    j1,w2=box[:2]
    j2=arb(str(ratio))*j1
    J=(b+arb(str(ratio)))*j1
    s,l,h,e=data['lengths'][0];d=s+l;Y=d+h;Z=Y+e
    r=data['residues'][0]
    P0,P,r0,R,q=-2*r[0],2*r[1],-2*r[2],2*r[3],-2*r[-2]
    beta=data['up'][0,0,0]
    w1=(1-arb(target)-w2*j2)/j1
    axes=[Axis(v,complement(v),arb(1),box[2+2*i],box[3+2*i])
          for i,v in enumerate((*diagram.left,*diagram.right))]
    model=GeneralRodSystem(axes[:2],axes[2:],(j1,j2),(w1,w2))
    ca=Kernel(diagram).base[1]@np.array([-box[2],-box[3],s],dtype=object)
    cd=Kernel(diagram).base[2]@np.array([-box[4],-box[5],l],dtype=object)
    z,f=-ca[2]/s,-cd[1]
    tau=(j1+f*J/l)/((l+h)*r0)
    cross=-mixed(model,1,4,model.z[-1],4)
    t=(0,model.rods[0].inverse[0]); A=(1,model.rods[1].inverse[2])
    idx=2;yd=model.z[idx]
    theta=-(mixed_rows(model,t,t,yd,idx)-2*tau*mixed_rows(model,t,A,yd,idx)+tau*tau*mixed_rows(model,A,A,yd,idx))
    val=(Y/s)*(P*tau*tau-P0*beta*beta)+(h/l)*theta
    rhs=1+tau*tau-(l+h)*(1-1/(r0*R))+e/(Z-s)*tau*tau*cross*cross/q
    def zero(x):
        assert x.contains(0) and abs(x)<arb("1e-40"),x
    zero(val-rhs)
    # Rank one of the four native rows after the far square and the time slot.
    UL=np.array([1,0,0],dtype=object); UA=np.array([-z,1,0],dtype=object)
    AD=np.array([0,1,b-z],dtype=object);DD=np.array([0,0,1],dtype=object)
    m=np.array([0,1,b],dtype=object);n=np.array([1,0,1],dtype=object)
    g=s/(Z-s);tail=np.array([1,cross,1+g+(b+g*z)*cross],dtype=object)
    C=1+P0*beta*beta+r0*tau*tau
    vec=P0*beta*UL+r0*tau*UA
    schur=P*np.outer(AD,AD)+R*np.outer(DD,DD)+np.outer(n,n)-np.outer(m,m)
    schur-=P0*np.outer(UL,UL)+r0*np.outer(UA,UA)+np.outer(tail,tail)/q
    schur+=np.outer(vec,vec)/C
    tl=-4*r[4]*r[6]
    zero(schur[2,2]-tl*C)
    for i in [0,1]:
        for j in [0,1]:
            zero(schur[i,j]*schur[2,2]-schur[i,2]*schur[j,2])
    print("Interior shifted identity and all Schur minors hold on b =",b,"J/j1 =",b+ratio)


if __name__=="__main__":
    check(1,-.999,"0.99983734",
          [.0101879,-.00607845,.00242758,.243005,.0000547774,-.433335,-.00133557,-.147722])
    check(2,-1.999,"0.99967146",
          [.0114204,-.0107170,.00353013,.363021,-.000259178,-.331949,-.00199164,-.160721])
