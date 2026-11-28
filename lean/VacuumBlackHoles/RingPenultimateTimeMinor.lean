import VacuumBlackHoles.RingPenultimateSource

/-! The lower bound on the last time jump from the principal minor
after the penultimate pole has been removed. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix Finset
open scoped Matrix

theorem penultimate_time_minor (p : Data) (h : Signed p) (zero : p.m=0) (unit : p.t^2=1) :
    (1-p.alpha^2)*(1/(p.q-1)-1/p.penultimateLower)≤p.last.upper.1^2 := by
  let r := p.penultimateLower
  let f := p.last.upper.1
  let V := 1-p.alpha^2
  have mem : p.Y ∈ p.earlier := by simp [Data.earlier,before_penultimate,Data.penultimate]
  have pos := canonical_positive p h
  have pp : 0<r := by
    have loc : p.penultimate.atY ≠ 0 := pos.2.2.ne'
    exact mul_pos (by norm_num : (0:ℝ)<2)
      (h.axialLower p.beforePenultimate p.penultimate [] (before_penultimate p) loc)
  have vpos : 0<V := lt_of_lt_of_le (div_pos (add_pos h.horizon pos.1) (by linarith only [pos.1]))
    (time_length_bound p h)
  have qq := penultimate_comparison p h zero unit
  have qpos : 0<p.q-1 := by
    have gain := mul_pos (div_pos pos.2.2 pos.2.1) pp
    change 1+p.Y/p.Z*r<p.q at qq
    linarith only [gain,qq]
  let G := outerMoment p.alpha p.m p.t p.u p.q-p.gramPole p.Y
  have g0 : G 0 0= -V-r*f^2 := by
    simp [G,outerMoment,penultimate_gram_pole p h,Data.penultimateColumn,poleSquare,V,r,f];ring_nf;simp
  have g2 : G 2 2=p.q-1-r := by
    simp [G,outerMoment,penultimate_gram_pole p h,Data.penultimateColumn,poleSquare,zero,unit,r];ring
  have g02 : G 0 2=r*f := by
    simp [G,outerMoment,penultimate_gram_pole p h,Data.penultimateColumn,poleSquare,zero,r,f]
  have minor := retained_minor p h mem G rfl
    (by rw [g0];linarith only [vpos,mul_nonneg pp.le (sq_nonneg f)])
  rw [g0,g2,g02] at minor
  change V*(1/(p.q-1)-1/r)≤f^2
  apply (mul_le_mul_iff_left₀ (show 0<r*(p.q-1) from mul_pos pp qpos)).mp
  rw [show V*(1/(p.q-1)-1/r)*(r*(p.q-1))=V*(r-(p.q-1)) by field_simp [pp.ne',qpos.ne']]
  nlinarith only [minor]

#print axioms penultimate_time_minor
end
end VacuumBlackHoles.SameSide.Chain
