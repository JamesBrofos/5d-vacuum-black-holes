"""Exact identities for the two terminal raw gaps; numerical-free symbolic checks."""
from sympy import cancel, symbols


def symbolic():
    h,s,S,g=symbols('h s S gamma',positive=True)
    P=lambda t:1+1/t+g/(t*(h+t))
    W2=lambda t:(h+t)**2*P(t)
    assert cancel((W2(S)-W2(s))/(S-s) - (2*h+s+S+1-h*(h+g)/(s*S)))==0
    p,q,r,u,X,Y,mu=symbols('p q r u X Y mu',positive=True)
    p,u=X**2/r,Y**2/q
    b,c=(p-r)/2,(q-u)/2
    assert cancel(q-Y-2*q*c/(q+Y))==0
    assert cancel(X-r-2*r*b/(r+X))==0
    assert cancel(p*q/(r*u)-(q*X/(r*Y))**2)==0
    assert cancel(2*q*c/(q+Y)+2*mu*r*b/(r+X)-(1+mu*X-Y)-(q-1-mu*r))==0


def evaluate(k,data):
    assert not k.diagram.left and k.m>=2 and k.diagram.right[-1]==(0,1)
    ell=data['lengths'][0]
    h=ell[0]
    s=sum(ell[1:-1])
    S=s+ell[-1]
    gamma=data['up'][0,k.horizon,1]*data['up'][0,0,0]
    mu=(h+s)/(h+S)
    def root(v):
        return (1+1/v+gamma/(v*(h+v))).sqrt()
    X,Y=root(s),root(S)
    rr=data['residues'][0]
    a,b=k.corners[-2:]
    p,r,q,u=-2*rr[2*a],2*rr[2*a+1],-2*rr[2*b],2*rr[2*b+1]
    b,c=(p-r)/2,(q-u)/2
    assert (p*r-X**2).contains(0) and (q*u-Y**2).contains(0)
    assert q>1+mu*r and s*S*(1+2*h+s+S)<h*(h+gamma) and mu*X>Y
    delta=1+mu*X-Y
    bound=delta/(2*(1+mu))
    assert max(b,c)>bound and bound>1/4 and p*q>r*u
    print('terminal raw b,c',b.str(15),c.str(15),'proved lower bound',bound.str(15),
          'terminal product ratio',(p*q/(r*u)).str(15))


if __name__=='__main__':
    symbolic()
    print('All four symbolic terminal-gap identities hold.')
