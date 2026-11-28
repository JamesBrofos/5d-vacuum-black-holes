"""Exact scalar arithmetic for the returning-prefix bound and terminal pressure cutoff."""
import sympy as sp


def verify():
    v, y, K = sp.symbols("v y K",positive=True)
    denominator = (1-y**2)*K**2-(1-v**2*y**2)
    derivative_numerator = denominator-(K-v)*sp.diff(denominator,K)
    assert sp.expand(derivative_numerator+(1-y**2)*(K-v)**2+1-v**2)==0
    endpoint = 1/(1-y)
    expected = (1-v+v*y)/(2+v**2*y*(1-y))
    assert sp.cancel((y*(K-v)/denominator).subs(K,endpoint)-expected)==0
    q = sp.Rational
    assert q(6,5)-q(1,4)-(sp.sqrt(2)+q(1,2))**2/4>q(1,32)
    assert 1-q(1,4)-(sp.sqrt(q(7,5))+q(1,2))**2/4>q(1,32)
    assert q(4,3)-q(1,4)-q(1,2)>q(1,2)
    assert q(6,5)-q(9,64)-q(1,2)>q(1,2)
    assert 1-q(25,324)-q(7,20)>q(1,2)
    assert q(15,32)<q(7,10)**2
    k,c,C=sp.symbols("k c C",positive=True)
    time=(1-y)*C*(1-(C-c*k/(1-y))*(1-y*y))
    maximum=time.subs(C,sp.solve(sp.diff(time,C),C)[0])
    assert sp.cancel(maximum-(1+c*k*(1+y))**2/(4*(1+y)))==0
    assert 1/(q(3,2)*(1+sp.sqrt(3)/2)**2)<q(1,5)
    assert q(17,16)*q(29,25)/5<q(1,4)


if __name__=='__main__':
    verify()
    print("Exact pressure-difference, time maxima and three strict 1/2 margins pass.")
