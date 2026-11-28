"""Limit comparisons and off-balance horizon energy at higher winding."""
import sympy as sp


def scalar():
    M,b,x=sp.symbols('M b x',positive=True)
    for j,expected in [(1-3*M,(4*M-1)*(3*M**2+M-1)),(3*M-1,5*M**2-5*M+1)]:
        assert sp.factor(M*(1-M)*((1-2*M)**2/M+(M-j)**2/(1-M)-1)-expected)==0
    for numerator in [(b+2)*M-1,1-b*M]:
        derivative=sp.factor(sp.diff(numerator**2/(1-M),M)*(1-M)**2/numerator)
        expected=2*b+3-(b+2)*M if numerator.coeff(M)>0 else 1-2*b+b*M
        assert sp.expand(derivative-expected)==0
    assert sp.Rational(5,24)>sp.Rational(3,8)**2
    higher=5*b*b-6*(b+2)
    negative=5*(2*b-sp.Rational(5,4))**2-6*(b+2)
    for poly,base in ((higher,3),(negative,2)):
        assert all(c>0 for c in sp.Poly(poly.subs(b,x+base),x).all_coeffs())


def native():
    from flint import arb
    from general_index_form import mixed,mixed_rows
    from general_rod_search import Diagram,complement
    from general_rod_system import Axis,GeneralRodSystem
    from ring_exterior_duality import check_arb
    from ring_gauge_interval import certify
    diag=Diagram('higher winding collapse endpoint energy',((1,0),(2,1)),((2,1),))
    seed=[.0114204,-.0107170,.00353013,.363021,-.000259178,-.331949,-.00199164,-.160721]
    for ratio in ('-.01999','-.02001'):
        data,box=certify(diag,dict(h='0.99967146',parameters=[1,1,1,'0.01',ratio,*seed]))
        j1,w2=box[:2];j2=j1*arb(ratio)*100
        s,l,h,e=data['lengths'][0];W=e+h;w1=(1-h-w2*j2)/j1
        axes=[Axis(v,complement(v),length,box[2+2*i],box[3+2*i])
              for i,(v,length) in enumerate(zip((*diag.left,*diag.right),(s,l,e)))]
        model=GeneralRodSystem(axes[:2],axes[2:],(j1,j2),(w1,w2))
        ps=data['residues'][0]
        left=(0,model.rods[0].inverse[0]);right=(5,model.rods[5].inverse[0])
        _,_,d,Y,Z=model.z;J=2*j1+j2;Tleft=-4*ps[4]*ps[6];Tright=-4*ps[5]*ps[7]
        X=-h*mixed_rows(model,left,left,d,2)
        B=h*mixed_rows(model,right,right,Y,3)
        U=W*mixed_rows(model,right,right,Z,4)
        E0=-Y*mixed_rows(model,left,left,model.z[0],0)
        V=-(l+h)*mixed_rows(model,left,left,model.z[1],1)
        Cl=1+E0/Y+V/(l+h);Cr=1+U/W
        energy=arb(0)
        for i in (0,1,4):
            x=model.z[i];sign=1 if i!=4 else -1
            sq=sign*(mixed(model,2,2,x,i)-2*mixed(model,2,4,x,i)+mixed(model,4,4,x,i))
            energy+=abs(x-d)*sq
        check_arb(energy-(Tright*(h*Cr+B)+Tleft*X))
        check_arb(J**2-Tright*B*(B+h*Cr));check_arb(J**2-Tleft*X*(X+h*Cl))
        rho_l=(-ps[0]/ps[1])*(-ps[2]/ps[3]);rho_r=-ps[-2]/ps[-1]
        check_arb(Tleft*rho_l-Tright/rho_r)
        assert Tleft*rho_l<1 and Tright/rho_r<1 and X<(-4*ps[-2]*ps[-1])*W**2
        assert energy<max(1/rho_l,rho_r)
        print('Native unequal-magnitude energies and both horizon radicals agree:',ratio)


if __name__=='__main__':
    from ring_family import balanced_ring,two_spin_control
    from general_rod_system import verify_signed
    scalar()
    for model in (balanced_ring(sp.Rational(1,2),sp.Rational(25,12)),two_spin_control()):
        verify_signed(model)
        assert not any(model.balance()) and len(model.axis_corners())==1
    native()
