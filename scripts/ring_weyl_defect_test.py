"""Local maximum-principle test on the regular five-dimensional static sphere."""
import sympy as sp


def main():
    rho,z=sp.symbols('rho z', real=True, positive=True)
    mu=lambda a: sp.sqrt(rho**2+(z-a)**2)-(z-a)
    W=sp.Matrix([sp.log(mu(-1)/mu(1))/2,-sp.log(mu(-1))/2,sp.log(mu(1))/2])
    point={rho:sp.sqrt(3),z:0}
    v,u=(W.diff(x).subs(point).applyfunc(sp.simplify) for x in (rho,z))
    assert (v.dot(v),u.dot(u),v.dot(u))==(sp.Rational(7,24),sp.Rational(1,8),-sp.sqrt(3)/12)
    det=v.dot(v)*u.dot(u)-v.dot(u)**2
    assert det==sp.Rational(1,64)
    Delta=-(v.dot(v)+u.dot(u))/2
    drift=sp.sqrt((v.dot(v)-u.dot(u))**2+4*v.dot(u)**2)/2
    assert Delta+drift==-sp.Rational(1,24)
    print('Tangherlini at rho=sqrt(3), z=0: gradient Gram determinant 1/64, drift inequality value -1/24.')


if __name__=='__main__':
    main()
