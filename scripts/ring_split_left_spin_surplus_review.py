"""Independent semialgebraic and LT residue checks for the small-pressure spin bound."""

import subprocess

import sympy as sp

from general_rod_system import verify_signed
from ring_exterior_duality import check_arb, check_sympy
from ring_family import balanced_ring, two_spin_control
from ring_seven_projection_gap import positive_control
from ring_split_all_pressure import signed_eight
from ring_split_horizon_time_projection import control
from ring_target_lattice import rational_frame_witness


def infeasible(variables, conditions):
    commands = ["(set-logic QF_NRA)"]
    commands.extend(f"(declare-const {v} Real)" for v in variables.split())
    commands.extend(f"(assert {v})" for v in conditions.splitlines() if v.strip())
    commands.append("(check-sat)")
    output = subprocess.run(["z3", "-in"], input="\n".join(commands), text=True,
                            capture_output=True, check=True)
    assert output.stdout.strip() == "unsat", output


def scalar():
    # Use B(1-x) = g((1+x)g-x), without any replacement of the first factor.
    infeasible("g x B", """
(< 0 x)
(< (* 2 x) 1)
(<= (* 5 g) 2)
(> g 0)
(> B 0)
(= (* B (- 1 x)) (* g (- (* (+ 1 x) g) x)))
(< (* 8 (- g (* x x))) (* 15 B))
""")
    # Bound M+h+u/p by the rational function of g and B using the inherited
    # estimates. Prove its rational cap independently at all allowed values.
    infeasible("g B", """
(> g 0)
(<= (* 5 g) 2)
(> B 0)
(< B (* g g))
(>= (+ (* (/ 20 19) B) (* (/ 10000 6859) B B (+ g (/ 1 g)))) (* (/ 7 4) B))
""")
    # Test the end of the proof directly with the unsquared mass budget.
    infeasible("E E0 d K n", """
(< 0 E)
(< E 1)
(> d 0)
(< 0 K)
(< K 1)
(> (- 1 (* d K)) 0)
(> E0 (+ (- 1 E) (- 1 K)))
(<= (* E E) (* (- 1 (* d K)) (+ (* n n) (* d (- E E0)))))
(<= (* n n) (* E E))
""")
    assert sp.Rational(65, 48)-sp.Rational(15, 14)*sp.Rational(20, 19) == sp.Rational(1445, 6384)


def native(model):
    # The upper horizon residue is the exceptional positive residue of the
    # left exterior. Evaluate its contribution separately in the finite part.
    H = model.horizon
    d, Y = model.z[H-1:H+1]
    Z = model.z[-1]
    beta = model.rods[0].upper[0]
    left = [model.adapted(0, z, k) for k, z in enumerate(model.z)]
    p = -left[0][2, 2]
    pin = model.adapted(1, model.z[0], 0)[2, 2]

    E = 0
    spin = 0
    weighted_time = 0
    norm = 0
    mixed = 0
    far = 0
    weighted_far = 0
    finite_value = 1
    for i, (node, matrix) in enumerate(zip(model.z, left)):
        a, ab, b = -matrix[0, 0], -matrix[0, 2], -matrix[2, 2]
        c = a-2*beta*ab+beta**2*b
        if i < H:
            E += (Y-node)*a
            spin += (Y-node)*ab
        if i == 0:
            check_arb(c)
            continue
        finite_value += c/node
        if i < H:
            square = a-beta*ab
            check_arb(square*square-a*c)
            weighted_time += node*(Y-node)*a
            norm += (Y/node-1)*c
            mixed += (Y-node)*square
        if i > H:
            check_arb(a)
            check_arb(ab)
            far += b
            weighted_far += (1-Y/node)*b

    check_arb(finite_value-1/(p*pin))
    check_arb(spin-model.spins[1])
    check_arb(mixed-(E-beta*spin))
    check_arb(norm+Y*(1-finite_value)-(1-beta**2+beta**2*weighted_far))
    for residual in (weighted_time*norm-mixed**2,
                     d*(E-Y*p*beta**2)-weighted_time,
                     1-p/(1+p*beta**2)-far,
                     (Z-Y)/Z*far-weighted_far,
                     (beta**2+norm)*(spin**2+d*(E-Y*p*beta**2))-E**2):
        if residual.contains(0):
            check_arb(residual)
        else:
            assert residual > 0, residual
    # Dropping the sign of the exterior mixed product would generally fail.
    assert d*(E-Y*p*beta**2)*norm < (E+beta*spin)**2


def controls():
    Q = sp.Rational
    for model in (balanced_ring(Q(1, 2), Q(25, 12)), two_spin_control()):
        verify_signed(model)
        assert not any(model.balance()) and len(model.axis_corners()) == 1
    nonprimitive = rational_frame_witness()
    verify_signed(nonprimitive)
    assert not any(nonprimitive.balance())
    assert nonprimitive.rods[2].inverse[2, 2] == Q(22, 91)
    E = sum((nonprimitive.z[nonprimitive.horizon]-node)*weight
            for node, weight in nonprimitive.time_measure("right"))
    check_sympy(E)
    check_sympy(nonprimitive.spins[1])


if __name__ == "__main__":
    scalar()
    controls()
    for model in (control("three", "2,-1,-1"), control("three", "2,-1,0"), positive_control(),
                  signed_eight("eight-32-minus", "0"), signed_eight("eight-41-forward", "4")):
        native(model)
    print("Three exact semialgebraic exclusions and five native interval controls passed.")
