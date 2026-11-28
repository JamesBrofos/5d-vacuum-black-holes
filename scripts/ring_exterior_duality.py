"""Pointwise cofactor duality of the two exteriors and every ordinary residue."""
import sympy as sp
from flint import arb
from general_index_form import mixed, mixed_rows
from general_rod_system import verify_signed
from ring_family import balanced_ring, two_spin_control
from ring_one_spin_terminal_jump import generated_time_data, Axis, R, L


def duality(model, y, check, pole=None):
    w1, _ = model.velocities
    iR = len(model.rods)-1
    V = (iR, model.rods[iR].inverse[2]+w1*model.rods[iR].inverse[0])
    Rrow = (iR, model.rods[iR].inverse[2])
    Lrow = (0, model.rods[0].inverse[2])
    Trow = (0, model.rods[0].inverse[0])
    P = model.pressure(y, "right")
    ll = mixed(model, 0, 0, y, pole)
    la = mixed(model, 0, 2, y, pole)
    aa = mixed(model, 2, 2, y, pole)
    rr = mixed(model, iR, iR, y, pole)
    rv = mixed_rows(model, Rrow, V, y, pole)
    vv = mixed_rows(model, V, V, y, pole)
    check(P*ll+rr-(mixed_rows(model,Trow,Lrow,y)**2 if pole is None else 0))
    check(la+rv)
    check(aa+P*vv-(w1**2 if pole is None else 0))


def check_sympy(value):
    assert not sp.sympify(value).has(sp.Float) and sp.cancel(value) == 0


def check_arb(value):
    assert value.contains(0) and abs(value) < arb('1e-45'), value


def native_checks():
    q = sp.Rational
    for ring in (balanced_ring(q(1,2), q(3,4)+q(4,3)),
                 *(two_spin_control(i,j) for i in (-1,1) for j in (-1,1)),
                 generated_time_data([Axis(L,R,q(1)),Axis(R,L,q(2)),Axis(L,R,q(3))],q(1))):
        verify_signed(ring)
        duality(ring, sp.Symbol('y'), check_sympy)
        for i in ring.axis_corners():
            duality(ring, ring.z[i], check_sympy, i)
    from ring_partial_interval import certified_returning_controls
    for ring in certified_returning_controls():
        for y in (arb(-1), arb(3)/11, arb(2)):
            duality(ring, y, check_arb)
        for i in ring.axis_corners():
            duality(ring, ring.z[i], check_arb, i)
        d, D, E = ring.right_axes
        residues = ring.endpoint_residues()
        r,u = 2*residues[-3], 2*residues[-1]
        f,z,alpha = E.f0,E.f1/E.length,-ring.rods[-1].lower[0]
        delta=1-ring.velocities[0]*alpha
        check_arb(z*(D.f1/D.length+r*(delta*z+ring.velocities[0]*f)))
        check_arb(u*delta-(E.length-(D.direction[1]-z)*D.f1)/(D.length+E.length))
    print("All three duality identities passed for the full spectral parameter and the native ordinary poles.")


if __name__=='__main__':
    native_checks()
