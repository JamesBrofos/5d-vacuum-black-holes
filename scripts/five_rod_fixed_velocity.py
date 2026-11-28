"""Signed winding-one analytic branches with second angular velocity 3/5."""
import sympy as sp
from flint import ctx, fmpq_series
from five_rod_system import five, C
from five_rod_extremal_surfaces import (
    as_flint, d, determinant_bernstein, e, f, g, h, implicit_jets, j, leading,
    normalized, s, series_scalar, shift, t, unknown, x,
)

speed=sp.Rational(3,5)
ell=sp.Rational(64,91)
second=sp.symbols('j2')
coordinates=(h,d,e,j,second,f,x,g,t)
center=tuple(map(sp.Rational,('-22500/8281','-28060/8281','-1232512/753571',
                              '-3/182',2,'3/2',3)))


def chart(epsilon, coords, number):
    """The chart in the original parameters, over rationals or exact jets."""
    T1,C1,U1,V,F,G,B=coords
    length=number(ell)*epsilon**2
    T=number(sp.Rational(180,91))+epsilon*T1
    cost=number(sp.Rational(204,91))+epsilon*C1
    U=-number(sp.Rational(46,91))*F+epsilon*U1
    return (3*length,length,B*length*epsilon,1-cost*epsilon**2,T*epsilon**2,
            length+U*length*epsilon,-length+F*length*epsilon,V*length*epsilon,G*length*epsilon)


def polynomials(model):
    skew=model.symmetry()
    gaps=model.balance()
    rows=[skew[1],skew[3],skew[4],skew[7],skew[1]-skew[2],skew[7]-skew[8],
          *gaps,gaps[0]-gaps[1]]
    substitution=dict(zip(coordinates,chart(s,unknown,sp.Rational),strict=True))
    center_point={s:0,**dict(zip(unknown,center))}
    equations=[]
    for row in rows:
        _,num,den=normalized(row,substitution)
        assert den.subs(center_point)!=0
        content=sp.Poly(num.subs(s,0),*unknown).content()
        equations.append(sp.expand(num/content))
    dependency=(equations[4]-sp.Rational(20,3)*equations[0]+6825*equations[1]
                +sp.Rational(22,3)*equations[2])
    equations[4]=sp.Poly(dependency,s).exquo(sp.Poly(s,s)).as_expr()
    return equations


def evaluate_fraction(expr):
    num,den=sp.fraction(sp.cancel(expr))
    pn,pd=[sp.Poly(e,*coordinates,domain=sp.QQ) for e in (num,den)]
    cn,pn=pn.clear_denoms(convert=True)
    cd,pd=pd.clear_denoms(convert=True)
    evaluate=sp.lambdify(coordinates,(cd*pn.as_expr(),cn*pd.as_expr()),cse=True,modules='math')

    def at(physical):
        a,b=[series_scalar(q) for q in evaluate(*physical)]
        k=b.valuation()
        assert k>=0
        l=a.valuation()
        return (-k,a/shift(b,-k)) if l<0 else (l-k,shift(a,-l)/shift(b,-k))
    return at


def check():
    model=five(1,d,e,j,second,(1-h-second*speed)/j,speed,f,x,g,t)
    pols=polynomials(model)
    piv=[evaluate_fraction((-C@model.adapted(0,model.z[i],i).T@C)[k,k])
         for i,k in enumerate((2,0,2,2))]
    endpoints=[evaluate_fraction(a) for a in model.endpoint_residues()]
    rods=[[evaluate_fraction(a) for a in row] for row in model.diagonal_spectral_residues()]
    gaps=[evaluate_fraction(a) for a in model.balance()]
    ctx.cap=80
    for which,name in enumerate(('inner balance','outer balance','equal raw gaps')):
        selected=pols[:6]+[pols[6+which]]
        at_zero=sp.Matrix(selected).subs(s,0)
        at_center=dict(zip(unknown,center))
        assert at_zero.subs(at_center)==sp.zeros(7,1)
        det=at_zero.jacobian(unknown).subs(at_center).det()
        assert det==(1,-1,2)[which]*14538428146468933616428646400000000000
        ints=[sp.Poly(a,s,*unknown).clear_denoms(convert=True)[1].as_expr() for a in selected]
        jac=sp.Matrix(ints).subs(s,0).jacobian(unknown).subs(at_center)
        jets=implicit_jets(ints,jac,26,center)
        position=chart(fmpq_series([0,1]),jets,as_flint)
        pole=[leading(a(position)) for a in piv]
        rr=[leading(a(position)) for a in endpoints]
        bern=determinant_bernstein(rods,position)
        raw=[leading(a(position)) for i,a in enumerate(gaps) if i!=which]
        assert pole==[(0,sp.Rational(25,16)),(0,-sp.Rational(25,16)),
                      (1,sp.Rational(16,91)),(1,sp.Rational(64,91))]
        assert rr==list(zip((0,2,0,-2,-1,-1,-1,-1),map(sp.Rational,
                         ('-25/32','-96/91','8/25','91/384','-91/128','91/128','-91/128','91/128'))))
        assert len(bern)==20 and all(c>0 for _,c in bern)
        assert raw==([(0,sp.Rational(2595,512))] if which<2 else [(0,sp.Rational(2595,1024))]*2)
        print(name, 'Jacobian',det,'residues',rr,'open Bernstein leading terms',bern,'raw',raw,flush=True)


if __name__=='__main__':
    check()
