import VacuumBlackHoles.RingFirstTurnPressure
import VacuumBlackHoles.RingMeasuredCornerPressures

/-! Simultaneous sharp comparisons of the two early Stieltjes pressures
and the final pressure against the full opposite time measures. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
noncomputable section
open SameSide GeneralTransfer ProjectedSpin SpatialPeriod Spin Finset

private theorem coordinates (d : GeneralTransfer.Data) {y : ℝ} (hy : y ∈ d.nodes) :
    ∃ i < d.corners.length, (nodeAt d i).atY=y := by
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  obtain ⟨i,it,atI⟩ := List.getElem_of_mem hc
  exact ⟨i,it,by rw [nodeAt,List.getD_eq_getElem _ _ it,atI,eq]⟩

theorem left_pressure_masses (d : GeneralTransfer.Data) (h : Signed d) {s P r : ℝ}
    (pos : 0 < s) (sd : s < d.A) (right : d.A < d.Z)
    (p0 : P^2=leftPressure d d.A) (p1 : r^2=leftPressure d (d.A-s)) :
    let l := d.A-s
    let W := d.Z-d.A
    let g := d.A*(P-1)
    let G := l*(r-1)
    let B := g^2+d.A*(2*g-1)
    rightBudget d ≤ (1+W/d.A)*B ∧
    (1-(s/d.A)*(W/(l+W)))*B ≤ G^2+l*(2*G-1) := by
  let A := d.A
  let Z := d.Z
  let l := A-s
  let W := Z-A
  let g := A*(P-1)
  let G := l*(r-1)
  let B := g^2+A*(2*g-1)
  let Bs := G^2+l*(2*G-1)
  let S := rightTimeNodes d
  let m := oppositeMass d
  have ap : 0 < A := pos.trans sd
  have lp : 0 < l := sub_pos.mpr sd
  have wp : 0 < W := sub_pos.mpr right
  have zp : 0 < Z := ap.trans right
  have denom : 0 < l+W := add_pos lp wp
  have Bsum : B=∑ y ∈ S,A*(m y/y) := by
    rw [←mul_sum]
    have eq := pressure_read d ap
    simp only [sub_zero,←p0] at eq
    dsimp only [B,g,m,S,A]
    linear_combination d.A*eq
  have Bssum : Bs=∑ y ∈ S,l*(m y/(y-s)) := by
    rw [←mul_sum]
    have eq := pressure_read d sd
    rw [←p1] at eq
    dsimp only [Bs,G,l,m,S,A]
    linear_combination (d.A-s)*eq
  have yp (y : ℝ) (hy : y∈S) : A < y ∧ y ≤ Z := by
    obtain ⟨i,hi,atI⟩ := coordinates d (mem_filter.mp hy).1
    exact ⟨(mem_filter.mp hy).2,atI ▸ sub_nonneg.mp ((node_distances End.right d h).1 i hi)⟩
  change (∑ y∈S,m y) ≤ (1+W/A)*B ∧ (1-(s/A)*(W/(l+W)))*B ≤ Bs
  rw [Bsum,Bssum,mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro y hy
    obtain ⟨ay,yz⟩ := yp y hy
    have mh : 0≤m y := opposite_mass_nonneg d h hy
    have top := mul_nonneg mh (sub_nonneg.mpr yz)
    have e : (1+W/A)*(A*(m y/y))=m y*Z/y := by
      dsimp only [W];field_simp [ap.ne',(ap.trans ay).ne'];ring
    rw [e,le_div_iff₀ (ap.trans ay)]
    linarith only [top]
  · apply sum_le_sum
    intro y hy
    obtain ⟨ay,yz⟩ := yp y hy
    have mh : 0≤m y := opposite_mass_nonneg d h hy
    have sy := sd.trans ay
    have den : l+W=Z-s := by dsimp only [l,W];ring
    have factor : (1-(s/A)*(W/(l+W)))*A=l*Z/(Z-s) := by
      have zpos : 0 < Z-s := sub_pos.mpr (sd.trans right)
      rw [den];dsimp only [l,W];field_simp [ap.ne',zpos.ne'];ring
    rw [←mul_assoc,factor]
    have bare : Z/(Z-s)/y ≤ 1/(y-s) := by
      rw [div_div,div_le_div_iff₀ (mul_pos (sub_pos.mpr (sd.trans right)) (ap.trans ay)) (sub_pos.mpr sy)]
      linarith only [mul_nonneg pos.le (sub_nonneg.mpr yz)]
    have cost := mul_le_mul_of_nonneg_left bare (mul_nonneg lp.le mh)
    convert cost using 1 <;> ring

theorem terminal_pressure_masses (d : GeneralTransfer.Data) (h : Signed d) {s q : ℝ}
    (atS : (nodeAt d 1).atY=s) (s0 : 0 < s) (sd : s < d.A) (late : d.B < d.Z)
    (pressure : q^2=rightPressure d (d.Z-d.B)) :
    let W := d.Z-d.A
    let l := d.A-s
    let E₀ := d.B*initialMass d
    W+W/(l+W)*(leftBudget d-E₀)+W/d.Z*E₀ < (d.Z-d.B)/W*(W*q)^2 := by
  let S := leftTimeNodes d
  let W := d.Z-d.A
  let l := d.A-s
  let e := d.Z-d.B
  let m := fun y => (d.B-y)*rightPressureWeight d y
  let E₀ := d.B*initialMass d
  have gap : d.A < d.B := lt_add_of_pos_right _ h.horizon
  have wp : 0 < W := sub_pos.mpr (gap.trans late)
  have ep : 0 < e := sub_pos.mpr late
  have zs : 0 < d.Z-s := sub_pos.mpr ((sd.trans gap).trans late)
  have zit : 0 < d.corners.length := by rw [corner_count];omega
  have origin := (node_parts d h _ _ _ (cutAt d 0 zit)).1
  rw [(outer_positions d).1] at origin
  have mem : (0:ℝ)∈S := mem_filter.mpr ⟨origin,(s0.trans sd).trans gap⟩
  have initial := (indexed_time_poles d h 0 zit).1
  rw [(outer_positions d).1,(initial_shift d h).1] at initial
  have m0 : m 0=E₀ := by simp only [m,E₀,initialMass,initial,sub_zero]
  have eq : e*q^2=e+1+∑ y∈S,m y/(d.Z-y) := by
    rw [pressure,rightPressure,pressureSum,mul_add,mul_add,mul_sum]
    have each (y : ℝ) (hy : y∈S) : e*(rightPressureWeight d y*(d.B-y)/(e*(e+(d.B-y))))=m y/(d.Z-y) := by
      have diff := lt_trans (mem_filter.mp hy).2 late
      rw [show e+(d.B-y)=d.Z-y by dsimp only [e];ring]
      dsimp only [m];field_simp [ep.ne',(sub_pos.mpr diff).ne']
    rw [sum_congr rfl each]
    change e*1+e*(1/e)+_=e+1+_
    field_simp [ep.ne']
  have em : leftBudget d=E₀+∑ y∈S.erase 0,m y := by
    change (∑ y∈S,m y)=_
    rw [←add_sum_erase _ _ mem,m0]
  have yge (y : ℝ) (hy : y∈S.erase 0) : s≤y := by
    obtain ⟨i,hi,val⟩ := coordinates d (mem_filter.mp (mem_of_mem_erase hy)).1
    rcases Nat.eq_zero_or_pos i with rfl|ip
    · rw [(outer_positions d).1] at val; exact (ne_of_mem_erase hy val.symm).elim
    rcases eq_or_lt_of_le (show 1 ≤ i from ip) with one|more
    · rw [←val,←one,atS]
    · exact atS ▸ val ▸ (ordered d h 1 i hi more).le
  have bound : W/(l+W)*(∑ y∈S.erase 0,m y) ≤ W*(∑ y∈S.erase 0,m y/(d.Z-y)) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro y hy
    have yn := mem_of_mem_erase hy
    have sy := yge _ hy
    have zy := lt_trans (mem_filter.mp yn).2 late
    have mm : 0≤m y := mul_nonneg ((weight_distances d).1 y yn) ((pressure_weights_nonneg d h).1 y yn)
    have comp := div_le_div_of_nonneg_left wp.le (sub_pos.mpr zy) (sub_le_sub_left sy d.Z)
    have weight := mul_le_mul_of_nonneg_right comp mm
    rw [show l+W=d.Z-s by dsimp only [l,W];ring]
    convert weight using 1; ring
  rw [←add_sum_erase _ _ mem,m0,sub_zero] at eq
  have high : W+W/(l+W)*(leftBudget d-E₀)+W/d.Z*E₀ < W*(e*q^2) := by
    rw [eq,em]
    nlinarith only [bound,mul_pos wp ep,show W/d.Z*E₀=W*(E₀/d.Z) by ring]
  change _ < e/W*(W*q)^2
  convert high using 1
  field_simp [wp.ne']

#print axioms left_pressure_masses
#print axioms terminal_pressure_masses
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
