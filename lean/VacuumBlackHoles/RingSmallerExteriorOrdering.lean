import VacuumBlackHoles.RingExteriorShiftedBounds
import VacuumBlackHoles.RingTwoCornerBounds
import VacuumBlackHoles.RingSplitWindingSign

/-! The side with smaller outer doubled residue has short exterior time,
zero transverse winding, and a gap greater than one to the other pivot. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Spin ProjectedSpin Finset

private theorem short_scale {s Y P t ρ G : ℝ} (sp : 0 < s) (sy : s < Y) (pg : 1 < P)
    (large : 1≤t) (rn : 0≤ρ) (rh : ρ≤1) (gn : 0≤G) (bare : 1≤s*(P^2-1))
    (sharp : G+Y*(1-1/P^2)≤(1-ρ)*(1-t)+ρ/(1+P*t)) : Y*P < ρ := by
  have pp := zero_lt_one.trans pg
  have yp := sp.trans sy
  have ps := sq_pos_of_pos pp
  have ds : 0 < P^2-1 := by nlinarith only [pg,mul_pos pp (sub_pos.mpr pg)]
  have one : 1 < Y*(P^2-1) := bare.trans_lt (mul_lt_mul_of_pos_right sy ds)
  have dt : 1+P≤1+P*t := by linarith only [mul_le_mul_of_nonneg_left large pp.le]
  have pos : 0 < 1+P := add_pos zero_lt_one pp
  have frac := div_le_div_of_nonneg_left rn pos dt
  have cap : Y*(1-1/P^2)≤ρ/(1+P) := by
    linarith only [sharp,gn,frac,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr rh) (sub_nonpos.mpr large)]
  have gain := mul_le_mul_of_nonneg_right ((le_div_iff₀ pos).mp cap) ps.le
  have eq : Y*(1-1/P^2)*(1+P)*P^2=Y*(P^2-1)*(1+P) := by field_simp
  rw [eq] at gain
  have strict := mul_lt_mul_of_pos_right one pos
  have upper := mul_le_mul_of_nonneg_right rh ps.le
  have improve : 0 < P^2-P-1 := by linarith only [strict,gain,upper]
  apply (mul_lt_mul_iff_left₀ ps).mp
  linarith only [gain,mul_pos yp improve]

private theorem pressure_cross {s W P Q Z t : ℝ} (sp : 0 < s) (wp : 0 < W) (qp : 0 < Q)
    (zp : 0 < Z) (large : 1≤t) (pressure : 1+Q*t*W/Z≤s*(P^2-1)) : W*Q < Z*s*P^2 := by
  have up : W*Q/Z≤Q*t*W/Z := div_le_div_of_nonneg_right (by
    have use := mul_le_mul_of_nonneg_left large (mul_pos wp qp).le
    linarith only [use]) zp.le
  have bound : W*Q/Z < s*P^2 := by linarith only [pressure,up,sp]
  linarith only [(div_lt_iff₀ zp).mp bound]

private theorem incompatible_scales {D e Y W P Q Z : ℝ} (dp : 0 < D) (ep : 0 < e)
    (yp : 0 < Y) (wp : 0 < W) (pp : 0 < P) (qp : 0 < Q) (zp : 0 < Z)
    (extra : D*e < Y*W) (left : Y*P < e/Z) (right : W*Q < D/Z)
    (lp : W*Q < Z*D*P^2) (rp : Y*P < Z*e*Q^2) : False := by
  let K := Z^2*P*Q
  have m₁ := mul_lt_mul_of_pos_right lp (mul_pos yp pp)
  have m₂ := mul_lt_mul_of_pos_left rp (mul_pos (mul_pos zp dp) (sq_pos_of_pos pp))
  have price : Y*W < D*e*K := by
    apply (mul_lt_mul_iff_left₀ (mul_pos pp qp)).mp
    dsimp only [K]; linarith only [m₁.trans m₂]
  have l := (lt_div_iff₀ zp).mp left
  have r := (lt_div_iff₀ zp).mp right
  have n₁ := mul_lt_mul_of_pos_right l (mul_pos (mul_pos wp qp) zp)
  have n₂ := mul_lt_mul_of_pos_left r ep
  have scale : Y*W*K < D*e := by dsimp only [K];linarith only [n₁.trans n₂]
  by_cases low : K≤1
  · have x := mul_le_mul_of_nonneg_left low (mul_pos dp ep).le;linarith only [price,extra,x]
  · have x := mul_le_mul_of_nonneg_left (le_of_not_ge low) (mul_pos yp wp).le;linarith only [scale,extra,x]

/-- Both time squares cannot reach one on a smoothly balanced split
with arbitrary positive finite lists. No horizon-index condition enters. -/
theorem outer_time_alternative (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length) :
    d.L.upper.1^2 < 1 ∨ d.right.lower.1^2 < 1 := by
  by_contra! both
  let D := d.A
  let e := d.Z-d.B
  let Y := d.B
  let W := d.Z-d.A
  let Z := d.Z
  let P := upperWeight d 0
  let Q := lowerWeight d (lastRightSite d)
  let t := d.L.upper.1^2
  let t' := d.right.lower.1^2
  obtain ⟨_,_,early,late⟩ := split_locations d h left right
  rw [(outer_positions d).1] at early
  rw [(outer_positions d).2] at late
  have dp : 0 < D := early
  have ep : 0 < e := sub_pos.mpr late
  have dy : D < Y := lt_add_of_pos_right _ h.horizon
  have yp : 0 < Y := dp.trans dy
  have ew : e < W := by dsimp only [e,W,GeneralTransfer.Data.B];linarith only [h.horizon]
  have wp := ep.trans ew
  have zp : 0 < Z := yp.trans late
  have dz : D < Z := dy.trans late
  have ez : e < Z := sub_lt_self _ yp
  have extra : D*e < Y*W := (mul_lt_mul_of_pos_right dy ep).trans (mul_lt_mul_of_pos_left ew yp)
  obtain ⟨lu,ru⟩ := split_lattice_units d lat left right
  obtain ⟨lb,rb⟩ := extreme_balances d h bal left right
  obtain ⟨ps,qs,pg,qg⟩ := split_pressure_squares d h left right lu ru lb rb
  have dl : firstDistance d=D := by simp [D,firstDistance,(outer_positions d).1]
  have dr : lastDistance d=e := by simp [e,lastDistance,(outer_positions d).2]
  rw [dl] at ps
  rw [dr] at qs
  have bareD := (pressures_lower d h D dp).2
  have bareE := (pressures_lower d h e ep).1
  rw [←ps] at bareD
  rw [←qs] at bareE
  have bare {v p : ℝ} (vpos : 0 < v) (bounds : 1+1/v≤p^2) : 1≤v*(p^2-1) := by
    have b : 1/v≤p^2-1 := by linarith only [bounds]
    simpa only [mul_comm] using (div_le_iff₀ vpos).mp b
  have scL := sharp_left_shifted_cost d h lat bal left right
  have scR := sharp_right_shifted_cost d h lat bal left right
  have ml := (inner_cauchy d h).2.1
  have mr := (inner_cauchy (Reversal.mirror d) (Reversal.signed d h)).2.1
  have leftCap : Y*P < e/Z := short_scale dp dy pg both.1 (div_nonneg ep.le zp.le)
    ((div_le_one zp).mpr ez.le) ml (bare dp bareD) scL
  have rightCap : W*Q < D/Z := short_scale ep ew qg both.2 (div_nonneg dp.le zp.le)
    ((div_le_one zp).mpr dz.le) mr (bare ep bareE) scR
  obtain ⟨priceL,priceR⟩ := retained_endpoint_pressures d h left right
  have zi := (exceptional_lt End.right d).2.1
  have pt := (indexed_time_poles d h (lastRightSite d) zi).2
  have ot := (indexed_time_poles d h 0 (by rw [corner_count];omega)).1
  rw [terminal_time_column d h] at pt
  rw [(initial_shift d h).1] at ot
  rw [pt,dl,dr,←ps] at priceL
  rw [ot,dl,dr,←qs] at priceR
  have denominator : D+d.h+e=Z := by dsimp only [D,e,Z,GeneralTransfer.Data.B];ring
  have tail : d.h+e=W := by dsimp only [e,W,GeneralTransfer.Data.B];ring
  have head : d.h+D=Y := by dsimp only [D,Y,GeneralTransfer.Data.B];ring
  rw [denominator,tail] at priceL
  rw [denominator,head] at priceR
  have pp : 0 < P := zero_lt_one.trans pg
  have qp : 0 < Q := zero_lt_one.trans qg
  have first := pressure_cross dp wp qp zp both.2 priceL
  have last := pressure_cross ep yp pp zp both.1 priceR
  exact incompatible_scales dp ep yp wp pp qp zp extra leftCap rightCap first last

/-- In the smaller-left orientation the left time square is strictly below
one, the opposite pivot exceeds the first by more than one and exceeds seven,
and the terminal time magnitude is greater than one. -/
theorem smaller_exterior_bounds (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) :
    d.L.upper.1^2 < 1 ∧ upperWeight d 0+1 < lowerWeight d (lastRightSite d) ∧
    7 < lowerWeight d (lastRightSite d) ∧ 1 < |d.right.lower.1| := by
  let P := upperWeight d 0
  let Q := lowerWeight d (lastRightSite d)
  have alpha := larger_terminal_time d h lat bal left right order
  have large : 1 < d.right.lower.1^2 := by
    simpa only [one_pow,sq_abs] using (sq_lt_sq₀ zero_le_one (abs_nonneg _)).mpr alpha
  have small := (outer_time_alternative d h lat bal left right).resolve_right (not_lt_of_ge large.le)
  obtain ⟨lu,ru⟩ := split_lattice_units d lat left right
  obtain ⟨lb,rb⟩ := extreme_balances d h bal left right
  obtain ⟨_,_,pg,qg⟩ := split_pressure_squares d h left right lu ru lb rb
  have lbnd := (boundary_time_weights d h left right lu ru lb rb pg qg).1
  rw [(initial_shift d h).1] at lbnd
  change P-1+P/(Q-1)≤P*d.L.upper.1^2 at lbnd
  have short := mul_lt_mul_of_pos_left small (zero_lt_one.trans pg)
  have frac : P/(Q-1)<1 := by linarith only [lbnd,short]
  have sep := (div_lt_one (sub_pos.mpr qg)).mp frac
  have q7 := (split_outer_horizon_bound d h left right lu ru lb rb).2
  rw [max_eq_right order] at q7
  exact ⟨small,by change P+1 < Q;linarith only [sep],q7,alpha⟩

/-- The finite-axis length on the smaller-pivot side exceeds the
entire length from the first horizon end to the opposite outer corner. -/
theorem smaller_side_longer (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) : d.Z-d.A < d.A := by
  let D := d.A
  let W := d.Z-d.A
  let e := d.Z-d.B
  let P := upperWeight d 0
  let Q := lowerWeight d (lastRightSite d)
  obtain ⟨_,_,early,late⟩ := split_locations d h left right
  rw [(outer_positions d).1] at early
  rw [(outer_positions d).2] at late
  have dp : 0 < D := early
  have ep : 0 < e := sub_pos.mpr late
  have ab : d.A < d.B := lt_add_of_pos_right _ h.horizon
  have dz := ab.trans late
  have zp := early.trans dz
  have wp : 0 < W := sub_pos.mpr dz
  have ew : e < W := by dsimp only [e,W];linarith only [ab]
  obtain ⟨lu,ru⟩ := split_lattice_units d lat left right
  obtain ⟨lb,rb⟩ := extreme_balances d h bal left right
  obtain ⟨ps,qs,pg,qg⟩ := split_pressure_squares d h left right lu ru lb rb
  have pp : 0 < P := zero_lt_one.trans pg
  have qp : 0 < Q := zero_lt_one.trans qg
  have dl : firstDistance d=D := by simp [D,firstDistance,(outer_positions d).1]
  have dr : lastDistance d=e := by simp [e,lastDistance,(outer_positions d).2]
  rw [dl] at ps
  rw [dr] at qs
  have bare := (pressures_lower d h e ep).1
  rw [←qs] at bare
  have b : 1/e≤Q^2-1 := by linarith only [bare]
  have one : 1≤e*(Q^2-1) := by simpa only [mul_comm] using (div_le_iff₀ ep).mp b
  have alpha := larger_terminal_time d h lat bal left right order
  have large : 1≤d.right.lower.1^2 := by
    simpa only [one_pow,sq_abs] using (sq_le_sq₀ zero_le_one (abs_nonneg _)).mpr alpha.le
  have norm := (inner_cauchy (Reversal.mirror d) (Reversal.signed d h)).2.1
  have upper := short_scale ep ew qg large (div_nonneg dp.le zp.le) ((div_le_one zp).mpr dz.le)
    norm one (sharp_right_shifted_cost d h lat bal left right)
  have pressure := (retained_endpoint_pressures d h left right).1
  have tw := (indexed_time_poles d h (lastRightSite d) (exceptional_lt End.right d).2.1).2
  rw [terminal_time_column d h] at tw
  rw [tw,dl,dr,←ps,show D+d.h+e=d.Z by dsimp only [D,e,GeneralTransfer.Data.B];ring,
    show d.h+e=W by dsimp only [e,W,GeneralTransfer.Data.B];ring] at pressure
  have lower := pressure_cross dp wp qp zp large pressure
  have upper' := (lt_div_iff₀ zp).mp upper
  have n := mul_lt_mul_of_pos_right lower (mul_pos wp qp)
  have m := mul_lt_mul_of_pos_left upper' (mul_pos dp (sq_pos_of_pos pp))
  have squares : (W*Q)^2 < (D*P)^2 := by linarith only [n,m]
  have op := (sq_lt_sq₀ (mul_pos wp qp).le (mul_pos dp pp).le).mp squares
  have compare := mul_le_mul_of_nonneg_left order wp.le
  exact (mul_lt_mul_iff_left₀ pp).mp (compare.trans_lt op)

theorem smaller_first_generator (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) :
    (rodAt d 1).inv 2 2=0 :=
  first_alignment_of_short_time_nonempty d h lat bal left right (smaller_exterior_bounds d h lat bal left right order).1

/-- A singleton cannot be the smaller-pivot side of a balanced split ring. -/
theorem smaller_side_has_two_axes (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (ring : d.index=0) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (order : upperWeight d 0 ≤ lowerWeight d (lastRightSite d)) : 2≤d.leftAxes.length := by
  by_contra! small
  obtain ⟨a,tail,eq⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp left)
  rw [eq,List.length_cons] at small
  have empty : tail=[] := List.length_eq_zero_iff.mp (by omega)
  rw [empty] at eq
  have ident : rodAt d 1=d.leftNeighbor := by
    simp [rodAt,rods,GeneralTransfer.Data.finite,GeneralTransfer.Data.leftNeighbor,eq,Chain.lastRod]
  have aligned := smaller_first_generator d h lat bal left right order
  have twist := (split_opposite_winding_spins d h lat bal ring left right).1
  rw [ident] at aligned
  simp [aligned] at twist

#print axioms smaller_side_longer
#print axioms smaller_side_has_two_axes
#print axioms outer_time_alternative
#print axioms smaller_exterior_bounds
#print axioms smaller_first_generator
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
