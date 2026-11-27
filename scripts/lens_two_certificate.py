"""Check the L(2,1) certificate, its uniform extension and the balanced-ring control."""
import sympy as sp

import lens_system as lens


def zero(expression):
    numerator = sp.together(expression).as_numer_denom()[0]
    assert sp.expand(numerator) == 0, sp.factor(numerator)


def check_chart(s):
    w, a, r, x, q, b = sp.symbols("w a r x q b")
    p, f, L = 1-w**2, w-a, 1-w*a
    U = r*L
    I, W, K, H = 1-U, w-U*a, r*(f-q*a), p-r*L**2
    A, F = W-K, 1+r*(a**2-1)
    T, Y = F+s*r, x-w*W+a*K
    left = H*(x-w*A)+x*K*f+q*I*(x-w*W)
    c = U**2+H+x-w*A+q*(1+I)+(s-1)*r*(p+q)
    X = F*x-w**2*F**2+s*r**2*f**2+q*(F-r-(s-1)*r*(1-F))
    J = I-x-K*(a-b)
    E = (x-w*W)*b-W+q*a+a*x-(s-1)*K
    N = (x-w*A)*(x-A*(a-b))-x*W*f+(2*s*q-s*w*K-(s-1)*q*I)*I-s*q
    zero(L*X-N+W*E-(x-2*w*W+w*K)*J)
    zero(r*(E+a*J)-r*b*Y+T*K)
    zero(r*Y*(Y-H)-T*K**2-r*K*E-r*(a*K-Y)*J)
    zero(F*c-(H+q)*(F+r*(s-F))-X)
    zero(F*Y-s*r*q+T*(F*q+r*f**2)-X)
    zero(r*left-F*(r*(p+q)*Y+K**2))
    zero(F*(T*(p+q)+Y-H)-s*r*(H+q)-X)
    quadratic = r*Y*(Y-H)-T*K**2
    positive = (s**2*q*r*(H+q)*(F+(s-1)*r)+s*q*r*(H+q)*F**2
                +F*T*left+s*r**2*(H+q)*T*f**2)
    remainder = s**2*q*F*r*c-positive
    zero(r*remainder-r*(s**2*q*r-s*r*(H+q)-F*Y)*X-F**2*quadratic)
    zero(left-F*((p+q)*x-w**2*(H+q)))
    zero((c-p-(x-w**2)-2*q-(s-2)*r*(p+q)).subs(a,1/w))
    zero(p*F-H-r*f**2)
    return (w,a,r,x,q,b), (A,K,H,I,W,c,left,J,E,N)


def physical_check(rod):
    s = rod**2
    (w,a,r,x,q,b), (A,K,H,I,W,c,left,J,E,N) = check_chart(s)
    physical = {lens.n:rod,lens.lam_d:q/x,lens.f0:(w-a)/rod,
                lens.f1:-q*I/(rod*x),lens.j1:A/x,lens.j2:rod*K/x,
                lens.w1:w,lens.w2:(b+w-a)/rod}
    # Check substitutions without expanding high powers in the old coordinates.
    def raw(fn, scale):
        return x**scale*fn.subs(physical, simultaneous=True)
    zero(raw(lens.horizon_rod_length(),1)-H+J)
    zero(raw(lens.angular_momentum_equations()[0],1)-w*J)
    g1, g2 = lens.angular_momentum_equations()
    zero(raw(g1+rod*g2,1)+E)
    den = raw(lens.denominator(),2)-s*q
    coeff = 2*s*q-s*w*K-(s-1)*q*I
    zero(den-N+coeff*J)
    e0,e1 = lens.ernst_potential_equations()
    zero(rod*raw(e0,2)-(w-a)*den+s*q*a*J)
    zero(rod*raw(e1,3)+q*I*den+s*q**2*J)
    # Subtracting D eliminates the quadratic spin product in (37).
    diff=raw(lens.balance()-lens.denominator(),2)
    # Physical R/n has normalized value I-J.
    zero(diff+s*q-q*c-q*(s-I)*J)
    L = 1-w*a
    PL = (lens.horizon_rod_length()*(1-lens.w1*lens.j1)+lens.j2*lens.f0
          +lens.f1*(lens.w1*(lens.j2+rod*lens.j1)-rod))
    zero(raw(PL,2)-left+J*(x-w*A))
    RR=(lens.lam_d+rod*lens.f1)*(1-lens.w2*lens.j2+lens.lam_d)+lens.f1*lens.w1*lens.j2
    zero(raw(RR,2)-q*r*(H+q)+q*r*L*J)


if __name__ == "__main__":
    physical_check(sp.Integer(2))
    print("L(2,1) chart identities, residue identities, and balance checked exactly.")
    physical_check(sp.Symbol("n", nonzero=True))
    print("Physical and normalized identities also pass with symbolic nonzero n.")
    t, m = sp.symbols("t m", positive=True)
    d = (t+m**2)/(t**2-m**2)
    static_c = t*(1+t)*(t**2+m**2*(1+t))/(t**2-m**2)**2
    rho = t+1-t/(t+m**2)
    zero(static_c - d*(1+d)*rho)
    zero(rho.subs(t,m)-m*(m+2)/(m+1))
    ring = {lens.n:0, lens.j1:sp.Rational(8,7), lens.w1:sp.Rational(1,2),
            lens.lam_d:sp.Rational(9,7), lens.f0:0, lens.f1:0, lens.j2:0, lens.w2:0}
    assert all(expr.subs(ring)==0 for expr in [*lens.moduli_equations(),lens.balance()])
    assert lens.denominator().subs(ring)==sp.Rational(9,49)
    assert lens.horizon_rod_length().subs(ring)==sp.Rational(3,7)
    print("Static limiting ratio and n=0 obstruction confirmed.")
