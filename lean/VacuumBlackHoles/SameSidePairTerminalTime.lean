import VacuumBlackHoles.SameSidePairMoments
import VacuumBlackHoles.SameSideDeterminants

/-! The finite terminal time value and its signed partial fraction. The
right spatial time bound follows from normalized original matrices. -/
namespace VacuumBlackHoles.SameSide.Pair
noncomputable section
open Matrix Filter
open scoped Matrix Topology

def Data.cubicDen (p : Data) (y : ℝ) := y*(y-p.h)*(y-p.Y)
def Data.timeNum (p : Data) (y : ℝ) := p.full y 0 0-p.alpha*p.full y 0 1

private theorem det_right (p : Data) (h : Signed p) (y : ℝ) :
    (p.num .R y).det= -(p.cubicDen y*p.delta y)^3 := by
  have ok : ∀ c∈p.prefix .R, validCorner c := by
    intro c hc
    simp only [Data.prefix,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> exact valid_corner _ h _
  have du : (p.rod .R).inv.det^2=1 := by norm_num [Data.rod,swapFrame,Matrix.det_fin_three]
  have raw := whole_right_det (p.prefix .R) (p.rod .R) y ok du
  change (p.num .R y).det=_ at raw
  rw [raw]
  simp [Data.prefix,poleFactors,Data.cubicDen,Data.delta,Data.corner,FiveRod.endpoint,
    Data.Y,Data.Z,FiveRod.CornerSpatial.Y,FiveRod.CornerSpatial.Z]
  ring

private theorem regular_det_away (p : Data) (h : Signed p) (y : ℝ) (hy : p.delta y≠0) :
    (p.regularGram y).det= -(p.cubicDen y)^3 := by
  have wd : (p.rows y).det=1/p.delta y := by simp [Data.rows,Matrix.det_fin_three,div_eq_mul_inv]
  have diag : (diagonal ![p.delta y,(1:ℝ),1]).det=p.delta y := by simp [Matrix.det_diagonal,Fin.prod_univ_three]
  have e := congrArg Matrix.det (gram_congruence p h y hy)
  simp only [Data.gram,Matrix.det_mul,diag,Matrix.det_transpose,wd,det_right p h] at e
  field_simp [hy] at e
  exact e

private theorem regular_continuous (p : Data) : Continuous (fun y => (p.regularGram y).det) := by
  have hc : Continuous (horizonCollected p.charges) := by
    apply continuous_matrix;intro i j;fin_cases i <;> fin_cases j <;> simp [horizonCollected] <;>fun_prop
  have di : Continuous p.innerFactor := by unfold Data.innerFactor;fun_prop
  have de : Continuous p.outerFactor := by unfold Data.outerFactor;fun_prop
  have short : Continuous p.short := di.mul hc
  have full : Continuous p.full := de.mul short
  have ct (i j : Fin 3) := short.matrix_elem i j
  have cv (i j : Fin 3) := full.matrix_elem i j
  simp [Matrix.det_fin_three,Data.regularGram,Data.outerDiagonal,Data.project,Data.delta]
  fun_prop

theorem time_value (p : Data) (h : Signed p) :
    p.timeNum p.Z/p.cubicDen p.Z=1/pressure p.charges p.Beta (p.lamD+p.e) := by
  have near : ∀ᶠ y in 𝓝[≠] p.Z, (p.regularGram y).det= -(p.cubicDen y)^3 := by
    filter_upwards [self_mem_nhdsWithin (s:={p.Z}ᶜ)] with y hy
    exact regular_det_away p h y (sub_ne_zero.mpr hy)
  have dc : Continuous (fun y => -(p.cubicDen y)^3) := by unfold Data.cubicDen;fun_prop
  have det : (p.regularGram p.Z).det= -(p.cubicDen p.Z)^3 :=
    tendsto_nhds_unique ((regular_continuous p).continuousAt.continuousWithinAt.tendsto)
      (dc.continuousAt.continuousWithinAt.tendsto.congr' (near.mono fun _ h => h.symm))
  have eval : (p.regularGram p.Z).det=p.timeNum p.Z*p.num .R p.Z 2 2*p.num .E p.Z 2 2 := by
    obtain ⟨r,e⟩ := diagonals p h p.Z
    simp [Data.regularGram,Data.delta,Matrix.det_fin_three,Data.timeNum,r,e]
  have od : p.other .ER=p.cubicDen p.Z := by simp [Data.other,Data.cubicDen,FiveRod.other,FiveRod.endpoint,
    Data.Y,Data.Z,FiveRod.CornerSpatial.Y,FiveRod.CornerSpatial.Z]
  have dn : p.cubicDen p.Z≠0 := od.symm ▸ other_ne p h .ER
  have pr := outer_product p h
  change (-2*(p.num .E p.Z 2 2/(2*p.other .ER)))*(2*(p.num .R p.Z 2 2/(2*p.other .ER)))=_ at pr
  rw [od] at pr
  have pp := (lt_trans zero_lt_one (pressure_gt_one p h)).ne'
  rw [eval] at det
  field_simp [dn] at pr
  field_simp [dn,pp]
  apply (mul_left_inj' (pow_ne_zero 2 dn)).mp
  linear_combination -det - p.timeNum p.Z*pr

private theorem partial_scalar (H d e A B C : ℝ) (hh : 0<H) (hd : 0<d) (he : 0<e) :
    let Y := H+d
    let S := d+e
    let Z := H+d+e
    let T := fun y : ℝ => y^3+A*y^2+B*y+C
    Z*(T Z/(Z*S*e)-1)=T 0/(H*Y)+Z/S*(-T H/(H*d))+Z/e*(T Y/(Y*d)) := by
  dsimp only
  field_simp [hh.ne',hd.ne',he.ne',(add_pos hh hd).ne',(add_pos hd he).ne',
    (add_pos (add_pos hh hd) he).ne']
  ring

private theorem time_poles (p : Data) (h : Signed p) :
    p.gramPole .LH 0 0=p.timeNum 0/(p.h*p.Y) ∧
    p.gramPole .HD 0 0= -p.timeNum p.h/(p.h*p.lamD) ∧
    p.gramPole .DE 0 0=p.timeNum p.Y/(p.Y*p.lamD) := by
  have raw (i : Junction) : p.gramPole i 0 0=p.delta (p.atY i)*p.timeNum (p.atY i)/p.other i := by
    simp [Data.gramPole,Data.gram,Data.regularGram,Data.timeNum,Matrix.diagonal_mul,div_eq_mul_inv];ring
  have yp : 0<p.Y := add_pos h.horizon h.d
  refine ⟨?_,?_,?_⟩ <;> rw [raw] <;>
    field_simp [other_ne p h,h.horizon.ne',h.d.ne',yp.ne'] <;>
    simp only [Data.delta,Data.other,Data.atY,FiveRod.other,FiveRod.endpoint,Data.Y,Data.Z,
      FiveRod.CornerSpatial.Y,FiveRod.CornerSpatial.Z] <;>ring

theorem time_partial (p : Data) (h : Signed p) :
    p.Z*(p.timeNum p.Z/p.cubicDen p.Z-1)=
      p.gramPole .LH 0 0 + p.Z/(p.lamD+p.e)*p.gramPole .HD 0 0+p.Z/p.e*p.gramPole .DE 0 0 := by
  obtain ⟨A,B,C,_,_,full,_,_,_⟩ := full_expansions p h
  have t (y : ℝ) : p.timeNum y=y^3+(A 0 0-p.alpha*A 0 1)*y^2+
      (B 0 0-p.alpha*B 0 1)*y+(C 0 0-p.alpha*C 0 1) := by simp [Data.timeNum,full];ring
  have den : p.cubicDen p.Z=p.Z*(p.lamD+p.e)*p.e := by
    unfold Data.cubicDen Data.Z Data.Y FiveRod.CornerSpatial.Z FiveRod.CornerSpatial.Y;ring
  obtain ⟨o,k,z⟩ := time_poles p h
  rw [o,k,z,den,t,t,t,t]
  exact partial_scalar p.h p.lamD p.e _ _ _ h.horizon h.d h.e

/-- The normalized time row is positive by the actual two positive interior
poles, with an explicit lower bound from its terminal pressure. -/
theorem time_lower (p : Data) (h : Signed p) :
    p.Z*(1-1/pressure p.charges p.Beta (p.lamD+p.e)) ≤ 1-p.alpha^2 := by
  have e := time_partial p h
  rw [time_value p h] at e
  have infinity := congrArg (fun A : Mat => A 0 0) (total_gram p h)
  simp only [Data.total,Matrix.add_apply,terminal_gram_pole p h] at infinity
  change _+_+_+0=p.alpha^2-1 at infinity
  have nneg (a : FiveRod.FiniteRod) (sg : 0<p.r a.rod a.lo) : 0≤p.gramPole a.lo 0 0 := by
    obtain ⟨v,eq⟩ := gram_lower_square p h a
    rw [eq]
    change 0≤(2*p.r a.rod a.lo)*(v 0*v 0)
    exact mul_nonneg (by linarith [sg]) (mul_self_nonneg _)
  have dpos := nneg .D h.dm
  have epos := nneg .E h.em
  have s : 0<p.lamD+p.e := add_pos h.d h.e
  have r₁ : 0≤p.Z/(p.lamD+p.e)-1 := sub_nonneg.mpr ((le_div_iff₀ s).2 (by
    change 1*(p.lamD+p.e)≤p.h+p.lamD+p.e;linarith [h.horizon]))
  have r₂ : 0≤p.Z/p.e-1 := sub_nonneg.mpr ((le_div_iff₀ h.e).2 (by
    change 1*p.e≤p.h+p.lamD+p.e;linarith [h.horizon,h.d]))
  change 0≤p.gramPole .HD 0 0 at dpos
  change 0≤p.gramPole .DE 0 0 at epos
  nlinarith only [e,infinity,mul_nonneg r₁ dpos,mul_nonneg r₂ epos]

#print axioms time_value
#print axioms time_lower
end
end VacuumBlackHoles.SameSide.Pair
