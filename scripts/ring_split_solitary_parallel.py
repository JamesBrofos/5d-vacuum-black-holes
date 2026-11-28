"""Exact native pole and scalar checks for a split ring with a solitary finite axis."""
import sympy as sp

from general_balanced_corner_controls import alternating
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control
from ring_split_collapse import check_projection

def check_solitary_pressure(model):
    """Retain both right time nodes in the exterior left pressure."""
    assert model.left_axes and len(model.right_axes) == 1
    residues = verify_signed(model)
    H, Z = model.horizon, model.z[-1]
    d, Y = model.z[H-1:H+1]
    h, W = Y-d, Z-d
    x_right = h*model.adapted(len(model.rods)-1, Y, H)[0, 0]
    terminal = model.adapted(len(model.rods)-1, Z, len(model.z)-1)[0, 0]
    product = -4*residues[0]*residues[1]
    assert x_right >= 0 and terminal >= 0
    assert d*(product-1) == 1+x_right/Y+W*terminal/Z
    assert x_right <= d*Y*product <= Y**2*product
    ell, q = -2*residues[0], -2*residues[-2]
    beta = model.rods[0].upper[0]
    shifted = sp.Matrix([1, 0, -beta])
    early = sp.S.Zero
    for i in range(1,H):
        x = model.z[i]
        weight = -(shifted.T*sp.Matrix(model.adapted(0,x,i))*shifted)[0]
        assert weight >= 0
        early += (Y/x-1)*weight
    assert -model.adapted(0,Z,len(model.z)-1)[2,2] == 1/q
    right = 1-beta**2*(1-(Z-Y)/(Z*q))
    assert Y*(1-1/product)+early == right
    assert beta**2 >= 1-1/ell




    interior = sp.S.Zero
    signed_spin = sp.S.Zero
    axis_mass = sp.S.Zero
    for i in range(H):
        x = model.z[i]
        block = -sp.Matrix(model.adapted(0, x, i))
        axis_mass += (Y-x)*block[0,0]
        signed_spin += (Y-x)*block[0,2]
        if i:
            interior += (Y-x)*block[0,0]
    assert abs(signed_spin) == abs(model.spins[1])
    assert interior == axis_mass-Y*ell*beta**2
    assert (axis_mass-beta*signed_spin)**2 <= d*interior*early
    drow = model.rods[H-1].inverse[2]
    if tuple(drow) == tuple(model.rods[H+1].inverse[2]):
        J = drow[1]*model.spins[0]+drow[2]*model.spins[1]
        T_native = -4*residues[2*H-2]*residues[2*H]
        assert J**2/T_native <= (interior+h*(1+ell*beta**2)/2)**2


def scalar_check():
    d, U, C, K = sp.symbols("d U C K", nonnegative=True)
    square = (d*K+(1-C)*U)**2-4*d*K*(1-C)*U
    assert sp.expand(square-(d*K-(1-C)*U)**2) == 0
    assert sp.expand(4*K*(1-C)-(1-C**2)-(1-C)*(4*K-1-C)) == 0
    assert sp.expand(2*K-C*(1+K)-((K-1)+(1-C)*(1+K))) == 0


if __name__ == "__main__":
    q = sp.Rational
    scalar_check()
    rotating = GeneralRodSystem([Axis((1,0),(0,1),q(9,25),q(1,5),0)],
                                [Axis((0,1),(1,0),q(1),0,0)],
                                (q(1),q(0)), (q(4,5),q(0)))
    for model in (rotating, alternating((q(2,5),q(5,7)),(q(1,8),)),
                  balanced_ring(q(1,2), q(3,4)+q(4,3)), two_spin_control()):
        left = check_projection(model, False)
        right = check_projection(model, True)
        assert left+right == 1-model.h
        if model.left_axes:
            check_solitary_pressure(model)
        else:
            assert not any(model.balance())
        print("exact signed spectrum:", len(model.rods), "rods; two exterior masses", left, right)
