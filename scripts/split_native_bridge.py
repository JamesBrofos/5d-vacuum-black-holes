"""Check changes of orientation and complementary generator in the split native matrices."""

from itertools import product as choices

import sympy as sp

from general_rod_system import Axis, GeneralRodSystem, verify_signed
from five_rod_system import product
from ring_family import balanced_ring, two_spin_control


Q = sp.Rational


def reframed(axis, orient, transverse, shear):
    """Transform the two generator rows and the native upper potential together."""
    v, u = axis.direction, axis.complement
    return Axis(tuple(orient*k for k in v),
                tuple(transverse*k+shear*j for k,j in zip(u,v)),
                axis.length, orient*axis.f0, orient*(transverse*axis.f1-shear*axis.length))


def same_physical_data(before, after):
    assert tuple(before.z) == tuple(after.z)
    assert all((a == b).all() for a,b in zip(before.transfers, after.transfers))
    assert before.rods[0].upper == after.rods[0].upper
    assert before.rods[-1].lower == after.rods[-1].lower
    assert (before.diagonal_spectral_residues() == after.diagonal_spectral_residues()).all()
    # The two exterior factors and three collected rods give degree at most five.
    for y in map(Q, range(-10, -4)):
        assert (product([before.transition(i,y) for i in range(4)]) ==
                product([after.transition(i,y) for i in range(4)])).all()


def main():
    zero = (Q(0),Q(0))
    D = Axis((1,1),(0,1),Q(1),Q(0),Q(-1,5))
    E = Axis((1,1),(1,0),Q(1),Q(0),Q(-1,5))
    ring = GeneralRodSystem([D],[E],zero,zero)
    assert verify_signed(ring) == tuple(map(Q, ('-3/10','5/3','-5/4','-1/2',
                                                '1/2','5/4','-5/3','3/10')))
    assert tuple(ring.balance()) == (Q(-41,30),Q(41,30))
    angular = GeneralRodSystem(
        [Axis((1,2),(0,1),Q(2,7),Q(3,9),Q(-1,11))],
        [Axis((-3,1),(1,0),Q(3,8),Q(-3,10),Q(2,9))],
        (Q(2,3),Q(7,8)),(Q(1,8),Q(-4,9)))
    for source in (ring,angular):
        for a,b,c,d in choices((-1,1),repeat=4):
            changed = GeneralRodSystem(
                [reframed(source.left_axes[0],a,b,3)],
                [reframed(source.right_axes[0],c,d,-2)],source.spins,source.velocities)
            same_physical_data(source,changed)
    for model in (balanced_ring(Q(1,2),Q(25,12)),two_spin_control()):
        verify_signed(model)
        assert not model.left_axes and len(model.right_axes) == 1
        assert not any(model.balance())
    print("Singly and doubly spinning four-rod balance controls passed.")
    print("Signed split ring control with balance sums 41/30 and -41/30.")
    print("All 32 choices on signed and off-shell data preserved the cleared spectral product and native diagonals.")


if __name__ == "__main__":
    main()
