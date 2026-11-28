"""First two native angular moments on the full physical lattice relation space."""
import sympy as sp
from general_balanced_corner_controls import alternating
from general_index_form import mixed
from general_rod_system import verify_signed
from ring_family import balanced_ring,two_spin_control


def exact_all_relations(model):
    verify_signed(model)
    rods=[i for i in range(len(model.rods)) if i!=model.horizon]
    lattice=sp.Matrix([list(model.rods[i].inverse[2,1:]) for i in rods])
    basis=sp.Matrix.hstack(*lattice.T.nullspace())
    projected=[basis.T*sp.Matrix(len(rods),len(rods),lambda a,b:mixed(model,rods[a],rods[b],x,k))*basis
               for k,x in enumerate(model.z)]
    for power in (0,1):
        assert sum((x**power*m for x,m in zip(model.z,projected)),sp.zeros(basis.cols))==sp.zeros(basis.cols)
    print(len(model.rods),'rods, both moments on the full',basis.cols,'dimensional relation space')


def spinning(b,h_text,ratio,seed):
    from flint import arb
    import numpy as np
    from general_index_form import mixed_rows
    from general_rod_search import Diagram,complement
    from general_rod_system import Axis,GeneralRodSystem
    from ring_exterior_duality import check_arb
    from ring_gauge_interval import certify

    diag=Diagram('repeated exterior axis and full angular relations',((1,0),(b,1)),((b,1),))
    data,box=certify(diag,dict(h=h_text,parameters=[1,1,1,'0.01',ratio,*seed]))
    j1,w2=box[:2];j2=j1*arb(ratio)*100
    s,l,h,e=data['lengths'][0];W=e+h;w1=(1-h-w2*j2)/j1
    axes=[Axis(v,complement(v),length,box[2+2*i],box[3+2*i])
          for i,(v,length) in enumerate(zip((*diag.left,*diag.right),(s,l,e)))]
    model=GeneralRodSystem(axes[:2],axes[2:],(j1,j2),(w1,w2))
    ps=data['residues'][0];_,_,d,Y,Z=model.z
    P,r0,r,q,qR=2*ps[1],-2*ps[2],2*ps[3],-2*ps[-2],2*ps[-1]
    z=axes[0].f1/s;g=s/(l+W)
    C=-mixed(model,1,4,Z,4)
    tL=(0,model.rods[0].inverse[0]);tR=(5,model.rods[5].inverse[0])
    A=(1,model.rods[1].inverse[2]);R=(5,model.rods[5].inverse[2])
    ms=-(l+h)*mixed_rows(model,tL,A,s,1)
    mZ=-W*mixed_rows(model,tR,R,Z,4)
    X=-h*mixed_rows(model,tL,tL,d,2);B=h*mixed_rows(model,tR,tR,Y,3)
    XC=h*mixed_rows(model,tL,tL,Y,3);BC=-h*mixed_rows(model,tR,tR,d,2)
    check_arb(d*(P-1)**2/P-l*(r0-z*z/r)-W*(qR-C*C/q)
              -(j1-l*ms/(l+h))**2/XC-(j1-mZ)**2/B)
    check_arb(Y*(P-1)**2/P-(l+h)*(r0-z*z/r)-e*(qR-C*C/q)
              -(j1-ms)**2/X-(j1-e*mZ/W)**2/BC)

    # Restrict arbitrary native residue matrices to a basis of the three relations.
    rods=(0,1,2,4,5)
    basis=np.array([[0,1,0],[1,b,0],[0,-1,1],[0,0,-1],[-1,0,0]],dtype=object)
    matrices=[]
    for k,x in enumerate(model.z):
        mat=np.empty((5,5),dtype=object)
        for i,p in enumerate(rods):
            for j,n in enumerate(rods):
                val=mixed(model,p,n,x,k)
                mat[i,j]=arb(str(val)) if isinstance(val,sp.Basic) else val
        matrices.append(basis.T@mat@basis)
    for power in (0,1):
        result=sum(mat*x**power for mat,x in zip(matrices,model.z))
        for val in result.flat: check_arb(val)
    delta=[(P*(b-z)-b-C)/P.sqrt(),(r-g-b*z-(1+g)*z*C)/r.sqrt(),
           (1+g+(b+g*z)*C-q)/q.sqrt()]
    def outer(vals):
        a=np.array(vals,dtype=object)
        return np.outer(a,a)
    inside=[outer([(P-1)/P.sqrt(),z*P.sqrt(),delta[0]]),
            outer([-z/r.sqrt(),-r.sqrt(),delta[1]]),
            outer([C/q.sqrt(),-g*(1+z*C)/q.sqrt(),delta[2]])]
    outside=[-2*ps[0]*outer([0,1,0]),r0*outer([1,b-z,0]),qR*outer([1,0,0])]
    for weights,hor,sign in (((d,l,W),3,1),((Y,l+h,e),2,-1)):
        diff=sum((inn-out)*w for inn,out,w in zip(inside,outside,weights))-sign*h*matrices[hor]
        for val in diff.flat: check_arb(val)
    print('Two complete three-by-three endpoint identities and all four time costs, winding',b,ratio)


if __name__=='__main__':
    q=sp.Rational
    for model in (balanced_ring(q(1,2),q(25,12)),two_spin_control(),
                  alternating((q(2,5),q(5,7)),(q(1,8),)),
                  alternating((q(2,5),q(5,7)),(q(1,8),q(3,7))),
                  alternating((q(1,6),q(2,7),q(3,8),q(4,9)),(q(5,11),))):
        exact_all_relations(model)
    spinning(1,'0.99983734','-.00999',
             [.0101879,-.00607845,.00242758,.243005,.0000547774,-.433335,-.00133557,-.147722])
    spinning(2,'0.99967146','-.02001',
             [.0114204,-.0107170,.00353013,.363021,-.000259178,-.331949,-.00199164,-.160721])
