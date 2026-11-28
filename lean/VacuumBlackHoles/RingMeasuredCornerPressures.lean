import VacuumBlackHoles.RingNativeTimePartitions

/-! Both measured pressures retain all nonterminal atoms of the opposite
time measure. At a doubleton the remaining first-axis time mass is exactly
the lower horizon atom, with its stronger coefficient. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Spin ProjectedSpin Finset

def pressureFraction (d : GeneralTransfer.Data) :=
  (d.A-(nodeAt d 1).atY)/((d.A-(nodeAt d 1).atY)+(d.Z-d.A))
def firstPressureScale (d : GeneralTransfer.Data) := (d.B-(nodeAt d 1).atY)*upperWeight d 1
def terminalPressureScale (d : GeneralTransfer.Data) := (d.Z-d.A)*lowerWeight d (lastRightSite d)
def lowerTimeMass (d : GeneralTransfer.Data) := d.h*rightPressureWeight d d.A
def upperTimeMass (d : GeneralTransfer.Data) := d.h*leftPressureWeight d d.B

private theorem time_node_index (d : GeneralTransfer.Data) {y : ℝ} (hy : y∈d.nodes) :
    ∃ i < d.corners.length,(nodeAt d i).atY=y := by
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  obtain ⟨i,hi,atI⟩ := List.getElem_of_mem hc
  exact ⟨i,hi,by rw [nodeAt,List.getD_eq_getElem _ _ hi,atI,eq]⟩

private theorem retained_measures (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (left : 2≤d.leftAxes.length) :
    let x := (nodeAt d 1).atY
    upperTimeMass d+(∑ y∈(rightTimeNodes d).erase d.B, (y-d.A)*leftPressureWeight d y)=rightBudget d ∧
    d.B*initialMass d+lowerTimeMass d+
        (∑ y∈((leftTimeNodes d).filter (x≤·)).erase d.A, (d.B-y)*rightPressureWeight d y)=leftBudget d := by
  let x := (nodeAt d 1).atY
  have early := first_interior_pressure d h lat left
  have gap : d.A < d.B := lt_add_of_pos_right _ h.horizon
  have pos : 0 < x := early.1
  have small : x < d.A := early.2.1
  have sel : (leftTimeNodes d).filter (x≤·)=(leftTimeNodes d).erase 0 := by
    ext y
    simp only [mem_filter,mem_erase]
    constructor
    · rintro ⟨mem,ge⟩;exact ⟨(pos.trans_le ge).ne',mem⟩
    · rintro ⟨neq,mem⟩
      obtain ⟨i,hi,val⟩ := time_node_index d (mem_filter.mp mem).1
      have ii : 0 < i := by
        rcases Nat.eq_zero_or_pos i with rfl|ip
        · rw [(outer_positions d).1] at val;exact (neq val.symm).elim
        · exact ip
      refine ⟨mem,?_⟩
      rcases (show 1≤ i by omega).lt_or_eq with lt|eq
      · exact val ▸ (ordered d h 1 i hi lt).le
      · rw [←val,←eq]
  have H := horizon_index_lt d
  have a := (node_parts d h _ _ _ (cutAt d d.firstPart.length (by omega))).1
  have b := (node_parts d h _ _ _ (cutAt d (d.firstPart.length+1) H)).1
  rw [node_horizon_lower] at a;rw [node_horizon_upper] at b
  have ap : d.A∈(leftTimeNodes d).erase 0 := mem_erase.mpr ⟨(pos.trans small).ne',mem_filter.mpr ⟨a,gap⟩⟩
  have bp : d.B∈rightTimeNodes d := mem_filter.mpr ⟨b,gap⟩
  have zit : 0 < d.corners.length := by omega
  have z := (node_parts d h _ _ _ (cutAt d 0 zit)).1
  rw [(outer_positions d).1] at z
  have zz : 0∈leftTimeNodes d := mem_filter.mpr ⟨z,((pos.trans small).trans gap)⟩
  have init := (indexed_time_poles d h 0 zit).1
  rw [(outer_positions d).1,(initial_shift d h).1] at init
  have av : d.B-d.A=d.h := by simp [GeneralTransfer.Data.B]
  constructor
  · rw [rightBudget,←add_sum_erase _ _ bp,av,upperTimeMass]
  · change _+_+(∑ y∈((leftTimeNodes d).filter (x≤·)).erase d.A, _)=_
    rw [sel,leftBudget,←add_sum_erase _ _ zz,←add_sum_erase _ _ ap,av,sub_zero,init,lowerTimeMass]
    dsimp only [initialMass];ring

/-- Native squared pressure scales. The stronger coefficient one is
kept on each horizon atom even when it vanishes. -/
theorem measured_corner_pressures (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0 < d.rightAxes.length) :
    let lam := pressureFraction d
    let X := firstTailMass d
    let B := upperTimeMass d
    let R := terminalTailMass d-B
    0 < lam ∧ lam < 1 ∧ 0 < firstPressureScale d ∧ 0 < terminalPressureScale d ∧
    0≤lowerTimeMass d ∧ 0≤B ∧ 0≤R ∧
    B+lam*(rightTimeMassAt d (lastRightSite d)+R) < (firstPressureScale d)^2 ∧
    lowerTimeMass d+(1-lam)*(leftTimeMassAt d 1+X-lowerTimeMass d) < (terminalPressureScale d)^2 := by
  let x := (nodeAt d 1).atY
  let l := d.A-x
  let e := d.Z-d.B
  let W := d.Z-d.A
  let q := lowerWeight d (lastRightSite d)
  let r := upperWeight d 1
  let B := upperTimeMass d
  let X := lowerTimeMass d
  let lam := pressureFraction d
  have early := first_interior_pressure d h lat left
  have xp : 0 < x := early.1
  have xa : x < d.A := early.2.1
  have lp : 0 < l := sub_pos.mpr xa
  have ab : d.A < d.B := lt_add_of_pos_right _ h.horizon
  have endZ := (split_locations d h (by omega) right).2.2.2
  rw [(outer_positions d).2] at endZ
  have wp : 0 < W := sub_pos.mpr (ab.trans endZ)
  have den : 0 < l+W := add_pos lp wp
  have dist : l+d.h=d.B-x := by dsimp only [l,GeneralTransfer.Data.B];ring
  have reach : 0 < d.B-x := sub_pos.mpr (xa.trans ab)
  have fe : lam=l/(l+W) := rfl
  have lampos : 0 < lam := div_pos lp den
  have lamlt : lam < 1 := (div_lt_one den).mpr (lt_add_of_pos_right _ wp)
  have comp : 1-lam = W/(l+W) := by rw [fe];field_simp;ring
  obtain ⟨lu,ru⟩ := split_lattice_units d lat (by omega) right
  obtain ⟨lb,rb⟩ := extreme_balances d h bal (by omega) right
  obtain ⟨_,qs,_,qg⟩ := split_pressure_squares d h (by omega) right lu ru lb rb
  have endEq : lastDistance d=e := by simp [lastDistance,e,(outer_positions d).2]
  rw [endEq] at qs
  obtain ⟨same,rg⟩ := early.2.2.2 bal
  have rs := early.2.2.1
  rw [←same,←sq] at rs
  have qpos : 0 < q := zero_lt_one.trans qg
  have rpos : 0 < r := zero_lt_one.trans rg
  have sr : firstPressureScale d=(d.B-x)*r := rfl
  have sq : terminalPressureScale d=W*q := rfl
  obtain ⟨rp,lp'⟩ := retained_measures d h lat left
  obtain ⟨ml,mr,budget⟩ := split_time_partitions d h left right
  have H := horizon_index_lt d
  have an := (node_parts d h _ _ _ (cutAt d d.firstPart.length (by omega))).1
  have bn := (node_parts d h _ _ _ (cutAt d (d.firstPart.length+1) H)).1
  rw [node_horizon_lower] at an;rw [node_horizon_upper] at bn
  have Xn : 0≤X := mul_nonneg h.horizon.le ((pressure_weights_nonneg d h).1 _ (mem_filter.mpr ⟨an,ab⟩))
  have Bn : 0≤B := mul_nonneg h.horizon.le ((pressure_weights_nonneg d h).2 _ (mem_filter.mpr ⟨bn,ab⟩))
  have press := opposite_list_pressures d h xa endZ
  change B+(l+d.h)/(l+W)*_ < (l+d.h)^2*leftPressure d l ∧
    X+W/(l+W)*_ < W^2*rightPressure d e at press
  have readR : (∑ y∈(rightTimeNodes d).erase d.B,(y-d.A)*leftPressureWeight d y)=
      rightTimeMassAt d (lastRightSite d)+(terminalTailMass d-B) := by
    change B+_=_ at rp;linarith only [rp,mr]
  have readL : (∑ y∈((leftTimeNodes d).filter (x≤·)).erase d.A,(d.B-y)*rightPressureWeight d y)=
      leftTimeMassAt d 1+firstTailMass d-X := by
    change d.B*initialMass d+X+_=_ at lp';linarith only [lp',ml]
  have non := sum_nonneg (s:=(rightTimeNodes d).erase d.B) (fun y hy =>
    mul_nonneg ((weight_distances d).2 y (mem_of_mem_erase hy)) ((pressure_weights_nonneg d h).2 y (mem_of_mem_erase hy)))
  rw [readR] at non
  have coeff : lam≤(l+d.h)/(l+W) := div_le_div_of_nonneg_right (le_add_of_nonneg_right h.horizon.le) den.le
  rw [readL,readR,←rs,←qs] at press
  refine ⟨lampos,lamlt,mul_pos reach rpos,mul_pos wp qpos,Xn,Bn,sub_nonneg.mpr budget,?_,?_⟩
  · rw [sr,mul_pow,←dist]
    exact (add_le_add (le_rfl (a:=B)) (mul_le_mul_of_nonneg_right coeff non)).trans_lt press.1
  · rw [sq,mul_pow,comp]
    exact press.2

#print axioms measured_corner_pressures
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
