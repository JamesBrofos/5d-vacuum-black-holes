"""Certify the terminal weighted-moment comparison on a closed rectangle."""
from fractions import Fraction
from math import comb
import sympy as sp


def bernstein(poly):
    x,y=poly.gens
    d,n=poly.degree(x),poly.degree(y)
    powers=[[Fraction(poly.nth(i,j)) for j in range(n+1)] for i in range(d+1)]
    bx=[[sum(powers[k][j]*Fraction(comb(i,k),comb(d,k)) for k in range(i+1))
         for j in range(n+1)] for i in range(d+1)]
    return [[sum(bx[i][k]*Fraction(comb(j,k),comb(n,k)) for k in range(j+1))
             for j in range(n+1)] for i in range(d+1)]


def halve(values):
    left,right=[values[0]],[values[-1]]
    while len(values)>1:
        values=[(a+b)/2 for a,b in zip(values,values[1:])]
        left.append(values[0])
        right.append(values[-1])
    return left,right[::-1]


def quarter(table):
    columns=[halve(row) for row in zip(*table)]
    for column_half in (0,1):
        rows=zip(*(column[column_half] for column in columns))
        halves=[halve(row) for row in rows]
        for row_half in (0,1):
            yield [row[row_half] for row in halves]


def lower_on_grid(poly,depth):
    boxes=[bernstein(poly)]
    for _ in range(depth):
        boxes=[child for box in boxes for child in quarter(box)]
    return min(min(map(min,box)) for box in boxes)


def main():
    t,u=sp.symbols("t u")
    L=(1+t)/2
    N=1-u
    A=1+L-(1-L)*u
    E=1+L*u
    J=L+(1-L)*u
    # Common denominator is 2*A*E, positive on the closed rectangle.
    B=2*L**2*J*N*(E-A)+L*J*u*(1+N*N)*A*E
    H=2*E*(A+N)-B
    K=H*H-16*N*A*E*E
    for name,P in (("H",H),("K",K)):
        poly=sp.Poly(P,t,u,domain=sp.QQ)
        for depth in range(5):
            low=lower_on_grid(poly,depth)
            if low>0:
                print(name,'degrees',poly.degree_list(),'boxes',4**depth,'minimum coefficient',low)
                break
        else:
            raise AssertionError('The prescribed rational grid failed to certify positivity.')


if __name__=='__main__':
    main()
