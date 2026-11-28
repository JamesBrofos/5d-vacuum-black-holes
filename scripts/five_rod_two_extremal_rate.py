"""Exact matrix rows and limit coefficients for the first lens winding."""
import sympy as sp


def check():
    d,e,h,p,r,q,u,z,b,c,f,x,w,v,j,k=sp.symbols('d e h p r q u z b c f x w v j k')
    Y,Z,S=h+d,h+d+e,d+e
    gamma=k*b
    X=d+2*x
    xi=sp.symbols('xi')
    L=sp.Matrix([[-1,0,b/Y],[0,-1,c/Y],[0,0,1/Y]])
    horizon=sp.eye(3)+sp.Matrix([1,-j,-k])*sp.Matrix([[1,w,v]])/d
    pre=L*horizon
    axis=sp.Matrix([-f,-x,X])
    assert all(sp.cancel(a)==0 for a in pre[2,:]-k*pre[0,:]/(Y+gamma)-sp.Matrix([[k,0,1]])/(Y+gamma))
    assert sp.cancel((pre*axis)[0]*Y*d-((Y+gamma+d*Y)*f
                    -(Y+gamma)*(-w*x+v*X)+b*d*X))==0

    square=lambda *entries:sp.Matrix(entries)*sp.Matrix([entries])
    N=(square(2,1,1)-square(1,1,0)+p*square(1,0,0)-r*square(0,1,-z)
       +q*square(1-z,1,0)-u*square(0,0,1))
    a=p-r*(1-z)**2
    B=u-q*z*z
    t=e*z
    vh=sp.Matrix([-d,d+t,S])
    v0=sp.Matrix([-Y,Y+t,Z])
    assert sp.expand((v0.T*N*vh)[0]-(d*Y*a+e*e*(1+2*z)-S*Z*B))==0
    assert sp.expand((vh.T*N*vh)[0]-(d*d*a+e*e*(1+2*z)-S*S*B))==0
    D2=N[1:,1:].det()
    assert sp.expand(D2-r*(B-2*z-1)-q*(1-u)+1)==0
    nu2=(e*z+(1-z)*x)/S
    assert sp.cancel(1-z+2*nu2-(e*(1+z)+(1-z)*X)/S)==0
    M,T,eta=sp.symbols('M T eta',positive=True)
    eta2=(1+M+T)/(M*(1+M))
    assert sp.cancel(eta2/(1+T)-1/(M*(1+M))-1/((1+M)*(1+T)))==0
    speed=(1+M)*eta
    xratio=sp.cancel((1+M+T)/(2*M*eta))
    assert sp.cancel((xratio-speed/2)*eta).subs(eta**2,eta2).simplify()==0
    sigma1=speed/2+3*speed/8
    assert sp.expand(2*M*sigma1-M*speed/4-3*M*speed/2)==0
    print('Left transfer, three-row contractions, determinant and limiting signs passed.')


if __name__=='__main__':
    check()
