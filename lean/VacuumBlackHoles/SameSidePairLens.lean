import VacuumBlackHoles.SameSidePairTerminalTime
import VacuumBlackHoles.SameSideLattice

/-! The terminal obstruction and the horizon-index conclusion for the two
same-side five-rod orders, from the original normalized matrices. -/
namespace VacuumBlackHoles.SameSide.Pair
noncomputable section
open Matrix
open scoped Matrix

private theorem normalize_square (w : ℝ) (v : Fin 3 → ℝ) (hw : 0≤w) :
    w • poleSquare v = poleSquare (fun i => Real.sqrt w*v i) := by
  ext i j
  simp only [poleSquare,Matrix.smul_apply,smul_eq_mul]
  linear_combination -(v i*v j)*Real.sq_sqrt hw

theorem signed_moment (p : Data) (h : Signed p) :
    ∃ H : Fin 3 → ℝ, ∃ vs : List (Fin 3 → ℝ),
      outerMoment p.alpha p.m 1 (2*p.r .R .ER) (-2*p.r .E .ER) =
        -poleSquare H+(vs.map poleSquare).sum := by
  obtain ⟨H,hh⟩ := gram_lower_square p h .H
  obtain ⟨D,hd⟩ := gram_lower_square p h .D
  obtain ⟨E,he⟩ := gram_lower_square p h .E
  let w := -(2*p.r .H .LH)
  have h0 : 0≤w := by dsimp [w];linarith [h.hm]
  refine ⟨fun i => Real.sqrt w*H i,
    [fun i => Real.sqrt (2*p.r .D .HD)*D i,fun i => Real.sqrt (2*p.r .E .DE)*E i],?_⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    ←normalize_square w H h0,
    ←normalize_square (2*p.r .D .HD) D (by linarith [h.dm]),
    ←normalize_square (2*p.r .E .DE) E (by linarith [h.em])]
  have eq := (finite_moment p h).symm
  change p.gramPole .LH=(2*p.r .H .LH) • poleSquare H at hh
  change p.gramPole .HD=(2*p.r .D .HD) • poleSquare D at hd
  change p.gramPole .DE=(2*p.r .E .DE) • poleSquare E at he
  rw [hh,hd,he] at eq
  simpa only [w,neg_smul,neg_neg,add_assoc] using eq

theorem time_length_bound (p : Data) (h : Signed p) :
    (p.h+(p.lamD+p.e))/(1+(p.lamD+p.e)) ≤ 1-p.alpha^2 := by
  let s := p.lamD+p.e
  let P := pressure p.charges p.Beta s
  have hs : 0<s := add_pos h.d h.e
  have hz : 0<p.Z := add_pos (add_pos h.horizon h.d) h.e
  have hy : 0<p.charges.h+s := add_pos h.horizon hs
  have base : 1+1/s≤P := by
    apply le_add_of_nonneg_right
    exact div_nonneg (time_correction p h) (mul_pos hs hy).le
  have den : 0<1+s := by linarith
  have inv : 1/P≤s/(1+s) := by
    calc
      1/P ≤ 1/(1+1/s) := one_div_le_one_div_of_le (by positivity) base
      _ = _ := by field_simp [hs.ne',den.ne'];ring
  have ratio : 1-s/(1+s)=1/(1+s) := by field_simp [den.ne'];ring
  have lt := time_lower p h
  change p.Z*(1-1/P)≤1-p.alpha^2 at lt
  have eqZ : p.h+s=p.Z := by dsimp [s,Data.Z,FiveRod.CornerSpatial.Z,FiveRod.CornerSpatial.Y];ring
  change (p.h+s)/(1+s)≤1-p.alpha^2
  rw [eqZ,div_eq_mul_one_div,←ratio]
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left inv 1) hz.le) lt

theorem terminal_ratio (p : Data) (h : Signed p) (hm : p.m≠0) :
    (|p.m| + Real.sqrt ((p.h+(p.lamD+p.e))/(1+(p.lamD+p.e))))^2 ≤
      (-2*p.r .E .ER)/(2*p.r .R .ER) := by
  have v := time_length_bound p h
  have hs := add_pos h.d h.e
  have frac : 0<(p.h+(p.lamD+p.e))/(1+(p.lamD+p.e)) := div_pos (add_pos h.horizon hs) (by linarith)
  have hv := lt_of_lt_of_le frac v
  obtain ⟨H,vs,moment⟩ := signed_moment p h
  have b := arbitrary_outer_ratio p.alpha p.m 1 (2*p.r .R .ER) (-2*p.r .E .ER) H vs hv
    (by linarith [h.r]) hm moment
  simp only [abs_one,one_mul] at b
  exact le_trans (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (add_le_add_right (Real.sqrt_le_sqrt v) _) 2) b

/-- The two sign-normalized axial vectors (v,(m,1)) are read in the exterior
(R,L) coordinates. The finite inner complement may be any unimodular choice. -/
structure Lattice (p : Data) where
  inner : Direction
  finalX : ℤ
  innerX : (inner.x:ℝ)=p.innerFrame.inv 2 1
  innerY : (inner.y:ℝ)=p.innerFrame.inv 2 2
  terminal : (finalX:ℝ)=p.m
  smooth : |inner.det ⟨finalX,1⟩|=1

theorem raw_balanced_terminal_zero (p : Data) (h : Signed p) (rod : Lattice p)
    (balance : p.r .E .ER+p.r .R .ER=0) : rod.finalX=0 := by
  have v := time_length_bound p h
  have hs := add_pos h.d h.e
  have hv := lt_of_lt_of_le (div_pos (add_pos h.horizon hs) (show 0<1+(p.lamD+p.e) by linarith)) v
  obtain ⟨H,vs,moment⟩ := signed_moment p h
  apply balanced_terminal_zero ⟨rod.finalX,1⟩ p.alpha (2*p.r .R .ER) (-2*p.r .E .ER) H vs
    (by norm_num [Direction.det,exteriorR]) hv (by linarith [h.r]) (by linarith [balance])
  simpa only [Int.cast_one,rod.terminal] using moment

/-- In L,H,D,E,R, balance at just the outer corner forces the horizon to
have index one. This includes all signed original data with integral smooth
axial vectors, and both angular momenta are unrestricted. -/
theorem horizon_first_index_one (p : Data) (h : Signed p) (rod : Lattice p)
    (balance : p.r .E .ER+p.r .R .ER=0) : |exteriorL.det rod.inner|=1 :=
  last_zero_horizon_index rod.inner ⟨rod.finalX,1⟩ rod.smooth
    (by norm_num [Direction.det,exteriorR]) (raw_balanced_terminal_zero p h rod balance)

/-- In L,D,E,H,R the reflected chart has E as its first finite axis. Its
horizon index equals the old determinant of (E,R), with absolute orientation. -/
theorem horizon_last_index_one (p : Data) (h : Signed p) (rod : Lattice p)
    (E : Direction) (reflectedAxis : E.swap=rod.inner)
    (balance : p.r .E .ER+p.r .R .ER=0) : |E.det exteriorR|=1 := by
  rw [←reverse_index E exteriorR]
  change |exteriorL.det E.swap|=1
  rw [reflectedAxis]
  exact horizon_first_index_one p h rod balance

#print axioms signed_moment
#print axioms terminal_ratio
#print axioms horizon_first_index_one
#print axioms horizon_last_index_one
end
end VacuumBlackHoles.SameSide.Pair
