"""Isolate the two horizon time squares with the affine three-axis row."""
import sympy as sp


def formal_checks():
    s,l,h,e,P,r,z,w,X,C,M,I=sp.symbols('s l h e P r z w X C M I', positive=True)
    d=s+l;Y=d+h;W=e+h;Z=d+W
    def phi(i,j):
        return (P*i*j-s*s)*(z*z-1)+r*(s-i)*(s-j)*(1-w*w)
    assert sp.cancel(phi(d,Z)/l-phi(Y,Z)/(l+h)-h*s*(P*Z-s)*(z*z-1)/(l*(l+h)))==0
    A=e/((l+h)*(X+h*C)); B=W/(l*X)
    rhs=e*W*h*(M/Y)**2/((l+W)*X+W*(l+h)*C)
    assert sp.factor(A*B/(B-A)*(h*M/Y)**2-rhs)==0
    a,c,k,y=sp.symbols('a c k y')
    assert sp.factor(a*c*k**2/(c-a)-a*(y+k)**2+c*y*y
                     -(c-a)*(y-a*k/(c-a))**2)==0


def native(b,h_text,ratios,seed):
    from flint import arb
    from general_index_form import mixed_rows
    from general_rod_search import Diagram,complement
    from general_rod_system import Axis,GeneralRodSystem
    from ring_exterior_duality import check_arb
    from ring_gauge_interval import certify

    diagram=Diagram('affine three-axis time',((1,0),(b,1)),((b,1),))
    for ratio in ratios:
        data,box=certify(diagram,dict(h=h_text,parameters=[1,1,1,'0.01',ratio,*seed]))
        j1,w2=box[:2];j2=j1*arb(ratio)*100
        s,l,h,e=data['lengths'][0];W=e+h
        w1=(1-h-w2*j2)/j1
        axes=[Axis(v,complement(v),length,box[2+2*i],box[3+2*i])
              for i,(v,length) in enumerate(zip((*diagram.left,*diagram.right),(s,l,e)))]
        model=GeneralRodSystem(axes[:2],axes[2:],(j1,j2),(w1,w2))
        _,_,d,Y,Z=model.z;z=axes[0].f1/s;w=b-z
        p=data['residues'][0]
        P0,P,r0,r=-2*p[0],2*p[1],-2*p[2],2*p[3]
        t=(0,model.rods[0].inverse[0])
        X=-h*mixed_rows(model,t,t,d,2)
        Cplus=h*mixed_rows(model,t,t,Y,3)
        beta=data['up'][0,0,0]
        M=-Y*P0*beta; I=-j2-z*j1
        def phi(i,j):
            return s*s*(1-z*z)+(P*z*z-P0)*i*j+(r-r0*w*w)*(s-i)*(s-j)
        check_arb(W*(s/l)**2*(I-M)**2-X*phi(Y,Z))
        check_arb(e*(s/(l+h))**2*(I-d*M/Y)**2-Cplus*phi(d,Z))
        assert X>0 and Cplus>X
        k1=(l+h)**2*r0*r
        qR=-4*p[-2]*p[-1]
        rt=(5,model.rods[5].inverse[0])
        B=h*mixed_rows(model,rt,rt,Y,3)
        U=W*mixed_rows(model,rt,rt,Z,4)
        V=-(l+h)*mixed_rows(model,t,t,s,1)
        assert k1>B+l/(l+W)*U
        assert W*W*qR>X+W/(l+W)*V+W/Z*(Y*P0*beta**2)
        print('Both isolated mixed squares and both horizon-mass comparisons verified at winding',b,'ratio',ratio)


if __name__=='__main__':
    from ring_family import balanced_ring,two_spin_control
    from general_rod_system import verify_signed
    for model in (balanced_ring(sp.Rational(1,2),sp.Rational(25,12)),two_spin_control()):
        verify_signed(model)
        assert not any(model.balance()) and len(model.axis_corners())==1
    formal_checks()
    native(1,'0.99983734',('-.00999','-.01001'),
           [.0101879,-.00607845,.00242758,.243005,.0000547774,-.433335,-.00133557,-.147722])
    native(2,'0.99967146',('-.01999','-.02001'),
           [.0114204,-.0107170,.00353013,.363021,-.000259178,-.331949,-.00199164,-.160721])
