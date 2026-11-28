"""Pressure differences and the scalar comparison in the middle jump obstruction."""
import sympy as sp


def check():
    h,s,S,g,t,z,b,e=sp.symbols('h s S g t z b e',positive=True)
    Y,Z=h+s,h+S
    pressure=lambda l:1+1/l+g/(l*(h+l))
    Wsq=lambda l:(h+l)**2*pressure(l)
    assert sp.cancel((Wsq(S)-Wsq(s))/(S-s)-(1+Z+Y-h*(h+g)/(s*S)))==0
    assert sp.cancel((pressure(s)-pressure(S))*s*S/(S-s)-(1+g*(Y+S)/(Y*Z)))==0
    assert sp.cancel(s*Y*pressure(s)-(s*Y+Y+g))==0
    m=(e-b*(1-z)*t)/(b+e)
    assert sp.cancel((1-m)*(b+e)-b*(1+(1-z)*t))==0
    assert 1+sp.Rational(17,16)+sp.Rational(5,16)<4


if __name__=='__main__':
    check()
    print('Both pressure differences and the strict threshold arithmetic passed.')
