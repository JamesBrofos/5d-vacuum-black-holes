"""Exact Taylor data for both n=1, j2=0 corner surfaces at h=d -> 0.

The ordinary analytic implicit function theorem supplies the nearby branches.
This script checks the two regular Jacobians, the first nonzero endpoint and
open-rod coefficients, and the finite nonzero gap left over on each branch.
"""

from math import comb

import sympy as sp
from flint import ctx, fmpq, fmpq_series

from five_rod_system import C, five

h,d,e,j,w,f,x,g,t = physical = sp.symbols("h d e j w f x g t")
s = sp.symbols("s")
v,c,U,V,F,G,b = unknown = sp.symbols("v c U V F G b")
R = sp.Rational
centre = (1,R(1,2),-R(3,2),0,1,R(3,4),R(3,2))
changes = {h:s**2,d:s**2,e:b*s**3,j:1-c*s**2,w:v*s**2,
           x:-s**2+F*s**3,f:s**2-F*s**3+U*s**4,t:G*s**3,g:-G*s**3+V*s**4}


def normalized(expr,substitution=changes):
    """Return two polynomials with a separately tracked power of s."""
    out = []
    order = []
    for part in sp.fraction(sp.cancel(expr)):
        poly = sp.Poly(part.subs(substitution).expand(),s)
        low = poly.terms()[-1][0][0]
        clean = sum(value*s**(degree[0]-low) for degree,value in poly.terms())
        out.append(clean)
        order.append(low)
    return order[0]-order[1], *out


def as_flint(q):
    q = sp.Rational(q)
    return fmpq(int(q.p),int(q.q))


def as_sympy(q):
    return R(int(q.numerator),int(q.denominator))


def series_scalar(x):
    return x if isinstance(x,fmpq_series) else fmpq_series([x])


def physical_jets(jets):
    z = fmpq_series([0,1])
    vv,cc,uu,VV,ff,gg,bb = jets
    return (z**2,z**2,bb*z**3,1-cc*z**2,vv*z**2,z**2-ff*z**3+uu*z**4,
            -z**2+ff*z**3,-gg*z**3+VV*z**4,gg*z**3)


def shift(series,k):
    values = series.coeffs()
    if k >= 0:
        return fmpq_series([0]*k+values,prec=series.prec+k)
    assert all(q == 0 for q in values[:-k])
    return fmpq_series(values[-k:],prec=series.prec+k)


def make_fraction(expr):
    num,den = sp.fraction(sp.cancel(expr))
    evaluate = sp.lambdify(physical,[num,den],cse=True,modules="math")
    def fraction(jets):
        num,den = [series_scalar(q) for q in evaluate(*jets)]
        b = den.valuation()
        if b < 0:
            raise ValueError("No denominator coefficient in the available Taylor expansion.")
        a = num.valuation()
        if a < 0:
            return -b,num/shift(den,-b)
        return int(a-b),shift(num,-a)/shift(den,-b)
    return fraction


def leading(term):
    order,val = term
    k = val.valuation()
    if k < 0:
        raise ValueError(f"No nonzero coefficient in Laurent order {order} plus series {val}.")
    return int(order+k),as_sympy(val[k])


def determinant_bernstein(spectral,phys):
    poles = [fmpq_series([0]),phys[0],phys[0]+phys[1],phys[0]+phys[1]+phys[2]]
    coeffs = []
    for k,row in enumerate(spectral):
        left = [(poles[k-1] if k else poles[0])-v for v in poles]
        right = ([fmpq_series([-1 if k==0 else 1])]*4 if k in (0,4)
                 else [poles[k]-v for v in poles])
        values = [fun(phys) for fun in row]
        base = min(order for order,_ in values)
        coeff = [fmpq_series([0])]*4
        for i,(order,coefficients) in enumerate(values):
            terms = [shift(coefficients,order-base)]
            for z in range(4):
                if z!=i:
                    terms = [a+b for a,b in zip([q*left[z] for q in terms]+[0],
                                                [0]+[q*right[z] for q in terms])]
            coeff = [a+b for a,b in zip(coeff,terms)]
        sign = (-1)**(4-k)*(-1 if k==1 else 1)
        for i,value in enumerate(coeff):
            try:
                coeffs.append(leading((base,value*fmpq(sign,comb(3,i)))))
            except ValueError as exc:
                raise ValueError(f"rod {k}, coefficient {i}, row valuations "
                                 f"{[(u,v.valuation(),v.prec) for u,v in values]}") from exc
    return coeffs


def build():
    system = five(1,d,e,j,sp.S.Zero,(1-h)/j,w,f,x,g,t)
    rows = system.symmetry()
    assert sp.cancel(sum(rows[1::3])) == sp.cancel(sum(rows[2::3])) == 0
    selected = [rows[1],rows[3],rows[4],rows[7],rows[1]-rows[2],rows[7]-rows[8]]
    return system, [normalized(a) for a in [*selected,*system.balance()]]


def branch_polynomials(fractions,k):
    selected = fractions[:6]+[fractions[6+k]]
    order,nums,dens = zip(*selected)
    assert order == (2,2,2,2,4,4,-1)
    base = {s:0,**dict(zip(unknown,centre))}
    assert all(den.subs(base)!=0 for den in dens)
    P = sp.Matrix(nums)
    assert P.subs(base) == sp.zeros(7,1)
    jac = P.subs(s,0).jacobian(unknown).subs(base)
    assert jac.det()!=0
    return nums,jac


def implicit_jets(polynomials,jac,degree,initial=centre):
    ev = sp.lambdify((s,*unknown),polynomials,cse=True,modules="math")
    z = fmpq_series([0,1])
    coeff = [[as_flint(q)] for q in initial]
    inverse = jac.inv()
    for k in range(1,degree+1):
        values = ev(z,*[fmpq_series(q) for q in coeff])
        rhs = sp.Matrix([-as_sympy(series_scalar(a)[k]) for a in values])
        correction = inverse*rhs
        for row,entry in zip(coeff,correction):
            row.append(as_flint(entry))
    return [fmpq_series(row,prec=degree+1) for row in coeff]


def check():
    ctx.cap = 64
    sys, eq = build()
    # A nonzero CQ pivot at each finite pole recovers full symmetry using the
    # rank-one pole residues and the two sum identities checked by build().
    pivots=[]
    for idx,k in enumerate((2,0,2,2)):
        mat = -C @ sys.adapted(0,sys.z[idx],idx).T @ C
        pivots.append(make_fraction(mat[k,k]))
    residues=[make_fraction(q) for q in sys.endpoint_residues()]
    gaps=[make_fraction(q) for q in sys.balance()]
    spectral=[[make_fraction(q) for q in row] for row in sys.diagonal_spectral_residues()]
    zero_control=five(0,d,e,j,sp.S.Zero,(1-h)/j,w,f,x,g,t)
    zero_skew=make_fraction(zero_control.symmetry()[3])
    for k,surface in enumerate(("DE","ER")):
        pp,J=branch_polynomials(eq,k)
        jets=implicit_jets(pp,J,24)
        phys=physical_jets(jets)
        piv=[leading(p(phys)) for p in pivots]
        rr=[leading(p(phys)) for p in residues]
        bern=determinant_bernstein(spectral,phys)
        other=leading(gaps[1-k](phys))
        mismatch=leading(zero_skew(phys))
        assert mismatch==(2,-1)
        assert J.det() == (-864,864)[k]
        assert piv == [(0,1),(0,-1),(1,R(1,4)),(1,1)]
        assert rr == [(0,-R(1,2)),(2,-R(1,2)),(0,R(1,2)),(-2,R(1,2)),
                      (-1,-R(1,2)),(-1,R(1,2)),(-1,-R(1,2)),(-1,R(1,2))]
        assert other == (0,R(5,2))
        assert all(sign*c>0 for sign,(_,c) in zip((-1,-1,1,1,-1,1,-1,1),rr))
        assert all(c>0 for _,c in bern)
        print(surface,"cleared Jacobian",J.det(),"pivots",piv,"residues",rr,flush=True)
        print(surface,"surviving gap",other,"Bernstein",bern,flush=True)
        print(surface,"winding-zero skew control",mismatch,"first derivatives",[as_sympy(q[1]) for q in jets],flush=True)


if __name__ == "__main__":
    check()
