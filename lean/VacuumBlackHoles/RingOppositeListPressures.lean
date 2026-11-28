import VacuumBlackHoles.RingSplitTwoPressures
import VacuumBlackHoles.RingExteriorSpinNodes
import VacuumBlackHoles.SplitRingNativeWitness

/-! Pressure bounds retaining every intervening opposite ordinary time atom.
These are the two pressure estimates in `https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-smaller-doubleton-classification.md`.
The argument also applies if several left poles remain between the two chosen corners. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Finset GeneralGram.Indexed

private theorem retain_list (S U : Finset ℝ) (w δ : ℝ → ℝ) {s h t o : ℝ}
    (sp : 0 < s) (hp : 0 < h) (tp : 0 < t) (keep : U ⊆ S) (oh : o ∈ U)
    (wa : ∀ x ∈ S, 0 ≤ w x) (da : ∀ x ∈ S, 0 ≤ δ x)
    (reach : ∀ x ∈ U, δ x ≤ t) (origin : δ o = h) :
    h * w o + (s+h)/(s+t) * (∑ x ∈ U.erase o, δ x * w x) <
      (s+h)^2 * pressureSum S w δ s := by
  let p := s+h
  let f := fun x => w x * δ x / (s*(s+δ x))
  have pp : 0 < p := add_pos sp hp
  have st : 0 < s+t := add_pos sp tp
  have nonneg (x : ℝ) (hx : x ∈ S) : 0 ≤ f x :=
    div_nonneg (mul_nonneg (wa x hx) (da x hx)) (mul_nonneg sp.le (add_nonneg sp.le (da x hx)))
  have horizon : h*w o ≤ p^2 * f o := by
    dsimp only [p,f]
    rw [origin]
    field_simp
    linarith only [mul_nonneg (wa o (keep oh)) hp.le]
  have ordinary (x : ℝ) (xu : x ∈ U.erase o) : p/(s+t)*(δ x*w x) ≤ p^2*f x := by
    have member := mem_of_mem_erase xu
    have xn := da x (keep member)
    have wn := wa x (keep member)
    have pos := add_pos_of_pos_of_nonneg sp xn
    have ds : s*(s+δ x) ≤ p*(s+t) :=
      mul_le_mul (show s≤p by dsimp [p];linarith) (add_le_add_right (reach x member) s) pos.le pp.le
    have weight := mul_le_mul_of_nonneg_left ds (mul_nonneg xn wn)
    dsimp only [f]
    field_simp
    linarith only [weight]
  have list := sum_le_sum ordinary
  rw [←mul_sum,←mul_sum] at list
  have cover := sum_le_sum_of_subset_of_nonneg (f:=f) keep (fun x hx _ => nonneg x hx)
  rw [←add_sum_erase _ _ oh] at cover
  have scale := mul_le_mul_of_nonneg_left cover (sq_nonneg p)
  have strict : 0 < p^2*(1+1/s) := by positivity
  change _ < p^2*((1+1/s)+∑ x ∈ S, f x)
  change h*w o + p/(s+t)*_ < _
  linarith only [horizon,list,scale,strict]

/-- At a left ordinary node `x` and the terminal right node `Z`, the
pressures simultaneously retain all right ordinary masses, and every left
ordinary mass from `x` through the lower horizon endpoint. -/
theorem opposite_list_pressures (d : Data) (h : Signed d) {x : ℝ}
    (early : x < d.A) (late : d.B < d.Z) :
    let l := d.A-x
    let e := d.Z-d.B
    let W := d.Z-d.A
    d.h*leftPressureWeight d d.B + (l+d.h)/(l+W) *
        (∑ y ∈ (rightTimeNodes d).erase d.B, (y-d.A)*leftPressureWeight d y) <
        (l+d.h)^2*leftPressure d l ∧
    d.h*rightPressureWeight d d.A + W/(l+W) *
        (∑ y ∈ ((leftTimeNodes d).filter (x≤·)).erase d.A, (d.B-y)*rightPressureWeight d y) <
        W^2*rightPressure d e := by
  let l := d.A-x
  let e := d.Z-d.B
  let W := d.Z-d.A
  have gap : d.A < d.B := lt_add_of_pos_right _ h.horizon
  have lp : 0 < l := sub_pos.mpr early
  have ep : 0 < e := sub_pos.mpr late
  have wp : 0 < W := sub_pos.mpr (gap.trans late)
  have an := (node_parts d h _ _ _ (corners_horizon d)).1
  have cut : d.corners=(d.firstPart++[d.horizonLower])++d.horizonUpper::d.lastPart := by
    simp [corners_horizon d,afterH_start d]
  have bn := (node_parts d h _ _ _ cut).1
  have ah : d.A ∈ (leftTimeNodes d).filter (x≤·) := mem_filter.mpr ⟨mem_filter.mpr ⟨an,gap⟩,early.le⟩
  have bh : d.B ∈ rightTimeNodes d := mem_filter.mpr ⟨bn,gap⟩
  have horizon : d.B-d.A=d.h := by simp [Data.B]
  have terminal (y : ℝ) (yx : y ∈ rightTimeNodes d) : y-d.A ≤ W := by
    obtain ⟨c,hc,ys⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp yx).1)
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hc
    have node : nodeAt d i=c := by rw [nodeAt,List.getD_eq_getElem _ _ hi,eq]
    have bound := (Spin.node_distances Spin.End.right d h).1 i hi
    change 0 ≤ d.Z-(nodeAt d i).atY at bound
    rw [node,ys] at bound
    exact sub_le_sub_right (sub_nonneg.mp bound) _
  have left := retain_list (rightTimeNodes d) (rightTimeNodes d) (leftPressureWeight d) (·-d.A)
    lp h.horizon wp (Subset.rfl) bh (pressure_weights_nonneg d h).2 (weight_distances d).2 terminal horizon
  have right := retain_list (leftTimeNodes d) ((leftTimeNodes d).filter (x≤·)) (rightPressureWeight d) (d.B-·)
    ep h.horizon (sub_pos.mpr (early.trans gap)) (filter_subset _ _) ah
    (pressure_weights_nonneg d h).1 (weight_distances d).1
    (fun y hy => sub_le_sub_left (mem_filter.mp hy).2 _) horizon
  have extent : e+d.h=W := by dsimp [e,W,Data.B]; ring
  have denom : e+(d.B-x)=l+W := by dsimp [e,l,W,Data.B]; ring
  rw [extent,denom] at right
  simpa only [leftPressure,rightPressure,l,e,W] using And.intro left right

/-- The signed primitive five-rod split has both exterior distances and an
ordinary left sampling node as required by the simultaneous estimate. -/
theorem split_pressure_witness : ∃ (d : Data) (x : ℝ), Signed d ∧ AdmissibleLattice d ∧
    d.index=0 ∧ x ∈ d.nodes ∧ x < d.A ∧ d.B < d.Z := by
  obtain ⟨h,lat,l,r,idx,_⟩ := Split.NativeRingWitness.control
  obtain ⟨xn,_,early,late⟩ := split_locations _ h (by omega) (by omega)
  rw [(Spin.outer_positions _).2] at late
  exact ⟨_,_,h,lat,idx,xn,early,late⟩

#print axioms opposite_list_pressures
#print axioms split_pressure_witness
end
end VacuumBlackHoles.GeneralTransfer
