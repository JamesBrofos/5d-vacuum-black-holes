import BlackLens.Statement
import Mathlib.Tactic.LinearCombination

/-! The reduced four-rod cofactor at winding zero in a five-rod D-collapse. -/

namespace BlackLens.FiveRod
noncomputable section

/-- At the reduced ring, the numerator K of the limiting coefficient
κ = 1 + j₂ f₀ᴸ / λ_H, with f₀ᴸ given by (25). -/
def ringCollapseK (v : Params) : ℝ := lamH v + v.j2*(v.w2-v.f0)

private theorem cofactors (w k s x B q D : ℝ)
    (a₁ : 1-q-w^2*(1+s-k*B) = 0)
    (a₂ : k+x*k*(1-w^2)-q*B-s*x*k*w^2 = 0)
    (d : D-(q^2-x*k^2*(1-w^2)-(k*w-s*x*k*w)*k*w) = 0) :
    let p := q+x*k^2*w^2
    let K := q-x*k^2*(1-w^2)
    D*p = (q^2-k^2*w^2)*K ∧ p-K = x*k^2 := by
  dsimp only
  have hB : (q+x*k^2*w^2)*B-k*(1+x*q) = 0 := by
    linear_combination x*k*a₁ - a₂
  have hD : D-q^2+x*q*k^2+k^2*w^2-x*k^3*w^2*B = 0 := by
    linear_combination d-x*k^2*a₁
  constructor
  · linear_combination (q+x*k^2*w^2)*hD+x*k^3*w^2*hB
  · ring

/-- The two cofactor identities use the original two charges and both
finite gauge equations. The reduced variables are q=1−ω₁j₁ and x=λ_D/D. -/
theorem ring_collapse_cofactor (v : Params) (h : ModuliEquations 0 v)
    (hD : denominator 0 v ≠ 0) :
    let q := 1-v.w1*v.j1
    let x := v.lamD/denominator 0 v
    let p := q+x*v.j2^2*v.w1^2
    denominator 0 v*p = (q^2-v.j2^2*v.w1^2)*ringCollapseK v ∧
      p-ringCollapseK v = x*v.j2^2 := by
  obtain ⟨⟨A₁,A₂⟩,⟨I₀,I₁⟩⟩ := h
  let w := v.w1
  let k := v.j2
  let s := v.lamD
  let D := denominator 0 v
  let q := 1-w*v.j1
  let B := v.w2-v.f0
  let x := s/D
  have hg' : v.f0*D = s*(k-k*w*w) := by simpa [D,s,k,w,rodFactor] using I₀
  have ht' : v.f1*D = -s^2*(k*w) := by simpa [D,s,k,w,rodFactor] using I₁
  have hD' : D ≠ 0 := hD
  have hg : v.f0 = x*k*(1-w^2) := by
    dsimp only [x]; field_simp [hD']; linear_combination hg'
  have ht : v.f1 = -s*x*k*w := by
    dsimp only [x]; field_simp [hD']; linear_combination ht'
  have a₁ : v.j1 = w-w*k*B+s*w := by simpa [w,k,B,s] using A₁
  have a₂ : k = -v.f0+q*B-v.f1*w := by simpa [w,k,B,q] using A₂
  have d : D = q^2-k*v.f0-(k*w+v.f1)*k*w := by
    dsimp [D,q,k,w,denominator,rodFactor]
    ring
  have c₁ : 1-q-w^2*(1+s-k*B) = 0 := by
    dsimp only [q]
    linear_combination w*a₁
  rw [hg, ht] at a₂ d
  have c₂ : k+x*k*(1-w^2)-q*B-s*x*k*w^2 = 0 := by linear_combination a₂
  have d' : D-(q^2-x*k^2*(1-w^2)-(k*w-s*x*k*w)*k*w) = 0 := by linear_combination d
  have hK : ringCollapseK v = q-x*k^2*(1-w^2) := by
    change 1-w*v.j1-v.w2*k+k*(v.w2-v.f0) = q-x*k^2*(1-w^2)
    rw [hg]
    dsimp only [q]
    ring
  rw [hK]
  exact cofactors w k s x B q D c₁ c₂ d'

/-- At reduced winding zero, positive rod lengths and the lower finite
residue sign exclude K=0 even for two independent angular momenta. -/
theorem ring_collapse_nonzero (v : Params) (h : ModuliEquations 0 v) (hh : 0 < lamH v)
    (hs : 0 < v.lamD) (hr : 0 < rDMinus 0 v) : ringCollapseK v ≠ 0 := by
  have hd : 0 < denominator 0 v := by
    rw [denominator_eq_residue 0 v hh hs]
    positivity
  have hx : 0 < v.lamD/denominator 0 v := div_pos hs hd
  obtain ⟨hc, hk⟩ := ring_collapse_cofactor v h hd.ne'
  intro hK
  rw [hK, mul_zero] at hc
  have hp := (mul_eq_zero.mp hc).resolve_left hd.ne'
  rw [hK, sub_zero, hp] at hk
  have hsq := (mul_eq_zero.mp hk.symm).resolve_left hx.ne'
  have hk0 : v.j2 = 0 := by simpa using hsq
  have hKh : ringCollapseK v = lamH v := by simp [ringCollapseK, hk0]
  exact hh.ne' (hKh.symm.trans hK)

/-- A signed D-collapse supplies κ ≥ 0. The algebra of the reduced ring
upgrades this limiting inequality to the strict one. -/
theorem ring_collapse_positive_of_nonneg (v : Params) (h : ModuliEquations 0 v)
    (hh : 0 < lamH v) (hs : 0 < v.lamD) (hr : 0 < rDMinus 0 v)
    (hk : 0 ≤ 1+v.j2*(v.w2-v.f0)/lamH v) : 0 < 1+v.j2*(v.w2-v.f0)/lamH v := by
  have hid : 1+v.j2*(v.w2-v.f0)/lamH v = ringCollapseK v/lamH v := by
    unfold ringCollapseK
    rw [add_div, div_self hh.ne']
  exact lt_of_le_of_ne hk (hid ▸ (div_ne_zero (ring_collapse_nonzero v h hh hs hr) hh.ne').symm)

theorem balanced_ring_collapse_witness :
    Admissible 0 balancedRing ∧ balance 0 balancedRing = 0 ∧
      ringCollapseK balancedRing = 3/7 ∧ ringCollapseK balancedRing / lamH balancedRing = 1 := by
  refine ⟨balancedRing_spec.1, balancedRing_spec.2, ?_, ?_⟩ <;>
    norm_num [ringCollapseK, balancedRing, lamH]

#print axioms ring_collapse_cofactor
#print axioms ring_collapse_nonzero
#print axioms ring_collapse_positive_of_nonneg
#print axioms balanced_ring_collapse_witness
end
end BlackLens.FiveRod
