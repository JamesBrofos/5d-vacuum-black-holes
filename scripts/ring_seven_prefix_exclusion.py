"""Read the affine finite-axis kernel in both primitive seven-rod returning windings."""
import numpy as np
import sympy as sp

from general_index_form import mixed
from general_rod_system import Axis, GeneralRodSystem
from ring_exterior_duality import check_arb
from ring_one_sided_reconstruction import angular_readings, spatial_jump
from ring_terminal_cross_kernel import seven_controls


R, L = (1, 0), (0, 1)


def canonical(model):
    c = -1 if model.right_axes[1].direction == R else 1
    axes = []
    for original, direction, comp in zip(model.right_axes, (L, (c, 1+c), (1, 1), L), (R, L, L, R)):
        orientation = 1 if original.direction == direction else -1
        assert tuple(orientation*i for i in original.direction) == direction
        column = orientation*spatial_jump(original)
        axes.append(Axis(direction, comp, original.length, orientation*original.f0, -(comp@column)))
    return c, GeneralRodSystem([], axes, model.spins, model.velocities)


def symbolic(c):
    a, b, d, e = sp.symbols('a b d e', positive=True)
    t, u, z = sp.symbols('t u z', real=True)
    axes = [Axis(L,R,d), Axis((c,1+c),L,a,0,a*u), Axis((1,1),L,b,0,b*t), Axis(L,R,e,0,e*z)]
    g, n = angular_readings(axes)
    x, s, S = d+a, d+a+b, d+a+b+e
    te = (b*t+a*u*(c-t))/(a+b)
    a0 = (e-b*(1-z)*t)/(b+e)
    m = ((b+e-a*u)*a0-a*c*u*(1-z))/(a+b+e)
    M = S*m+s*(1-z)*te-e
    for value in (n[1]+u, n[2]+te, n[3]-m, g[1]-(b*(1+t)+e*t*z)/(b+e),
                  M-e*(d*(1+(1-z)*te)-S*a*u*(1+(1-z)*t)/(b+e))/(a+b+e),
                  sum(spatial_jump(A)[0]*A.direction[0] for A in axes[1:-1])-
                  a*(1+(1+c)*u)-b*(1+t)):
        assert sp.factor(value) == 0


def verify(original):
    c, model = canonical(original)
    for i in range(len(model.transfers)):
        for value in (model.transfers[i]-original.transfers[i]).flat:
            check_arb(value)
    A, C, D, E = model.right_axes
    d, a, b, e = [axis.length for axis in model.right_axes]
    t, u, z = D.f1/b, C.f1/a, E.f1/e
    h, X, Y, Z = model.h, *model.z[-3:]
    x, s, S = X-h, Y-h, Z-h
    pivot = model.endpoint_residues()
    upper, lower = -2*pivot[6], 2*pivot[7]
    q = -2*pivot[-2]
    te = (b*t+a*u*(c-t))/(a+b)
    a0 = (e-b*(1-z)*t)/(b+e)
    m = ((b+e-a*u)*a0-a*c*u*(1-z))/(a+b+e)
    check_arb(m+mixed(model,0,2,Z,5))
    check_arb(z*te-mixed(model,0,2,Y,4))
    e1 = mixed(model,5,5,model.z[2],2)
    check_arb(e1-2*pivot[5]*((a*u+b*t*c*(1+u))/(a+b))**2)
    e2 = mixed(model,5,5,X,3)
    check_arb(e2-lower*t*t)
    triple = [3,4,5]
    def vector(y):
        return np.array((y-X,b*t-c*(y-X),Y-y),dtype=object)
    phi = 0
    for n,y in enumerate(model.z[:3]):
        block = np.array([[mixed(model,i,j,y,n) for j in triple] for i in triple],dtype=object)
        for value in block@vector(y):
            check_arb(value)
        phi += vector(h)@block@vector(Y)
    check_arb(phi-(-b*b*(1+2*t)-x*b*(upper-lower*(t-c)**2)+q*S*e*(1-a0)**2))
    assert phi <= 0
    G = a*(1+(1+c)*u)+b*(1+t)+x*e2+d*e1
    M = S*m+s*(1-z)*te-e
    return c, u, G, G+q*M


if __name__ == '__main__':
    for sign in (-1, 1):
        symbolic(sign)
    for label, model in seven_controls():
        sign, u, G, compensated = verify(model)
        print(label, sign, 'u, G, G+qM', [i.str(10) for i in (u,G,compensated)])
    print('Both angular identities, all four pole projections and the local contraction passed.')
