"""Controls for the interior shifted time row and its balance hypothesis."""

import sympy as sp
from flint import arb

from general_index_form import mixed_rows
from general_rod_system import verify_signed
from ring_exterior_duality import check_arb
from ring_family import balanced_ring, two_spin_control
from ring_split_horizon_time_projection import control
from ring_target_lattice import rational_frame_witness


def residue(model, first, second, node, index):
    value = mixed_rows(model, first, second, node, index)
    if isinstance(value, sp.Rational):
        return arb(int(value.p))/int(value.q)
    return value


def unbalanced_control(key, lower, upper):
    m = control("three", key)
    N = m.horizon
    d, Y = m.z[N-1:N+1]
    s = m.z[1]
    A = m.left_axes[0]
    assert A.direction == (1, 0) and A.complement == (0, 1)
    assert m.left_axes[1].direction[1] == 1
    v = m.left_axes[-1].direction
    projection = v[0]*m.spins[0]+v[1]*m.spins[1]
    if key.endswith(",0"):
        check_arb(projection)
    else:
        assert 0 < projection
    beta = m.rods[0].upper[0]
    tau = A.f0-beta*A.f1/s
    assert arb(lower)/100 < abs(tau) < arb(upper)/100
    time = (0, m.rods[0].inverse[0])
    axis = (1, m.rods[1].inverse[2])
    residues = m.endpoint_residues()
    p, q = -2*residues[0], 2*residues[-1]
    r_out, r_in = -2*residues[2], 2*residues[3]
    assert 0 < p < q
    assert abs(m.balance()[0]) > arb(1)/100

    regular = arb(1)
    cost = arb(0)
    tail = arb(0)
    for i, node in enumerate(m.z):
        tt = residue(m, time, time, node, i)
        ta = residue(m, time, axis, node, i)
        aa = residue(m, axis, axis, node, i)
        shifted = tt-2*tau*ta+tau*tau*aa
        if i == 1:
            check_arb(shifted)
            continue
        regular += shifted/(s-node)
        if 1 < i < N:
            cost -= (Y-node)/(node-s)*shifted
            tail -= (Y-node)*tt
    check_arb(regular*r_out*r_in-1)
    assert abs(regular*r_out*r_out-1) > arb(1)/100
    measured = (Y-s)*r_out*tau
    signed = tail-tau*(m.spins[0]-measured)
    assert (d-s)*tail*cost > signed*signed
    print(f"winding and spin sector {key}, |τ| in ({lower}/100,{upper}/100), "
          "strict smaller left pivot, nonzero first gap and strict local Cauchy")


if __name__ == "__main__":
    unbalanced_control("16,1,1", 121, 122)
    unbalanced_control("8,-1,0", 105, 106)
    Q = sp.Rational
    for ring in (balanced_ring(Q(1, 2), Q(25, 12)), two_spin_control()):
        verify_signed(ring)
        assert not any(ring.balance()) and len(ring.axis_corners()) == 1
    witness = rational_frame_witness()
    verify_signed(witness)
    assert not any(witness.balance()) and witness.rods[2].inverse[2, 2] == Q(22, 91)
    print("Both balanced four-rod controls and the nonprimitive 22/91 control passed.")
