"""Check the length restrictions derived from the split two-spin energy and pressure identities."""
import sympy as sp


def main():
    h, d, e = sp.symbols("h d e", positive=True)
    x = sp.symbols("x", positive=True)
    root = sp.sqrt(5) - 2
    assert sp.expand(1 - 4*root - root**2) == 0
    assert sp.expand(root**2) == 9 - 4*sp.sqrt(5)
    # AM–GM step after substituting h=x² and d=y².
    y = sp.symbols("y", positive=True)
    assert sp.expand(x**2 + y**2 - 2*x*y - (x-y)**2) == 0
    assert sp.expand(2*(h+d)**2 - d*(h+2*d) - h*(2*h+3*d)) == 0

    def allowed(h, d, e):
        # Both sides of the second inequality are positive when 0 < h < 1.
        return (0 < h < 1 and 0 < d and 0 < e and
                (1-h)**2 > 16*h and
                4*(h+d)**2*(h+e)**2 < (1-h)**2*(h+d+e)**2*d*e)

    f = sp.Rational
    assert allowed(f(1,100), f(1,100), f(1,5))
    assert not allowed(f(1,100), f(1,10), f(1,10))
    assert not allowed(f(3,7), f(1,100), f(1,5))
    print("Exact split length tests passed; equal finite lengths are excluded.")


if __name__ == "__main__":
    main()
