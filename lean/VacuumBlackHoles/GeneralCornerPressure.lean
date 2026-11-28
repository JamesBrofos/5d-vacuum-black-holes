import VacuumBlackHoles.GeneralCornerPressureMeasure

/-! The pressure in the physical product of the upper and lower axis
residues at each ordinary corner, for both sides and any number of axes. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Finset Filter
open scoped Matrix Topology

def pressureSum (S : Finset ℝ) (w δ : ℝ→ℝ) (s : ℝ) :=
  1+1/s+∑x∈S,w x*δ x/(s*(s+δ x))
def rightPressure (d : Data) := pressureSum (leftTimeNodes d) (rightPressureWeight d) (d.B-·)
def leftPressure (d : Data) := pressureSum (rightTimeNodes d) (leftPressureWeight d) (·-d.A)

private theorem pressure_split (S : Finset ℝ) (w δ : ℝ→ℝ) {s : ℝ} (hs : 0<s)
    (hd : ∀x∈S,0≤δ x) :
    pressureSum S w δ s=1+(1+∑x∈S,w x)/s-∑x∈S,w x/(s+δ x) := by
  have e : (∑x∈S,w x*δ x/(s*(s+δ x)))=∑x∈S,(w x/s-w x/(s+δ x)) := by
    apply sum_congr rfl
    intro x hx
    field_simp [hs.ne',(add_pos_of_pos_of_nonneg hs (hd x hx)).ne']
    ring
  rw [pressureSum,e,sum_sub_distrib,←sum_div,add_div];ring

private theorem pressure_continuous (S : Finset ℝ) (w δ : ℝ→ℝ) {s : ℝ} (hs : 0<s)
    (hd : ∀x∈S,0≤δ x) : ContinuousAt (pressureSum S w δ) s := by
  apply (continuousAt_const.add (continuousAt_const.div continuousAt_id hs.ne')).add
  apply tendsto_finsetSum
  intro x hx
  exact continuousAt_const.div (continuousAt_id.mul (continuousAt_id.add continuousAt_const))
    (mul_pos hs (add_pos_of_pos_of_nonneg hs (hd x hx))).ne'

private theorem pressure_shape (S : Finset ℝ) (w δ : ℝ→ℝ)
    (hw : ∀x∈S,0≤w x) (hd : ∀x∈S,0≤δ x) :
    (∀s,0<s→1+1/s≤pressureSum S w δ s) ∧ StrictAntiOn (pressureSum S w δ) (Set.Ioi 0) := by
  constructor
  · intro s hs
    exact le_add_of_nonneg_right (sum_nonneg (fun x hx => div_nonneg (mul_nonneg (hw x hx) (hd x hx))
      (mul_nonneg hs.le (add_nonneg hs.le (hd x hx)))))
  · intro s hs t ht st
    have term (x : ℝ) (hx : x∈S) : w x*δ x/(t*(t+δ x))≤w x*δ x/(s*(s+δ x)) := by
      have hs' : 0<s := hs
      exact div_le_div_of_nonneg_left (mul_nonneg (hw x hx) (hd x hx))
        (mul_pos hs' (add_pos_of_pos_of_nonneg hs' (hd x hx)))
        (mul_le_mul st.le (add_le_add_left st.le _) (add_nonneg hs'.le (hd x hx)) (le_of_lt ht))
    exact add_lt_add_of_lt_of_le (add_lt_add_right (one_div_lt_one_div_of_lt hs st) 1) (sum_le_sum term)

theorem weight_distances (d : Data) :
    (∀x∈leftTimeNodes d,0≤d.B-x) ∧ (∀x∈rightTimeNodes d,0≤x-d.A) :=
  ⟨fun _ hx => sub_nonneg.mpr (mem_filter.mp hx).2.le,fun _ hx => sub_nonneg.mpr (mem_filter.mp hx).2.le⟩

theorem pressures_lower (d : Data) (h : Signed d) (s : ℝ) (hs : 0<s) :
    1+1/s≤rightPressure d s ∧ 1+1/s≤leftPressure d s :=
  ⟨(pressure_shape _ _ _ (pressure_weights_nonneg d h).1 (weight_distances d).1).1 s hs,
   (pressure_shape _ _ _ (pressure_weights_nonneg d h).2 (weight_distances d).2).1 s hs⟩

theorem pressures_decreasing (d : Data) (h : Signed d) :
    StrictAntiOn (rightPressure d) (Set.Ioi 0) ∧ StrictAntiOn (leftPressure d) (Set.Ioi 0) :=
  ⟨(pressure_shape _ _ _ (pressure_weights_nonneg d h).1 (weight_distances d).1).2,
   (pressure_shape _ _ _ (pressure_weights_nonneg d h).2 (weight_distances d).2).2⟩

theorem right_pressure_off_nodes (d : Data) (h : Signed d) {y : ℝ} (hy : y∉d.nodes) (gt : d.B<y) :
    fraction d.nodes (leftTimePoly d) y=rightPressure d (y-d.B) := by
  rw [(time_series d h hy).1,rightPressure,pressure_split _ _ _ (sub_pos.mpr gt) (weight_distances d).1,
    (normalized_time_measures d h).1]
  have eq : (∑x∈leftTimeNodes d,leftTimePole d x/(y-x))=
      -(∑x∈leftTimeNodes d,rightPressureWeight d x/(y-d.B+(d.B-x))) := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    simp only [rightPressureWeight,show y-d.B+(d.B-x)=y-x by ring,neg_div,neg_neg]
  rw [eq];ring

theorem left_pressure_off_nodes (d : Data) (h : Signed d) {y : ℝ} (hy : y∉d.nodes) (lt : y<d.A) :
    fraction d.nodes (rightTimePoly d) y=leftPressure d (d.A-y) := by
  rw [(time_series d h hy).2,leftPressure,pressure_split _ _ _ (sub_pos.mpr lt) (weight_distances d).2,
    (normalized_time_measures d h).2]
  have eq : (∑x∈rightTimeNodes d,rightTimePole d x/(y-x))=
      -(∑x∈rightTimeNodes d,leftPressureWeight d x/(d.A-y+(x-d.A))) := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    change rightTimePole d x/(y-x)= -(rightTimePole d x/(d.A-y+(x-d.A)))
    rw [show d.A-y+(x-d.A)= -(y-x) by ring,div_neg,neg_neg]
  rw [eq,show d.A-y= -(y-d.A) by ring,div_neg]
  ring

theorem prefix_pressure (d : Data) (h : Signed d) (l : List K) (c : K) (r : List K)
    (cut : d.corners=l++c::r) (ax : ∀ k∈c::r,axialCorner k) (gt : d.B<c.atY) :
    forward l c.atY 0 0=rightPressure d (c.atY-d.B) := by
  have pcont : ContinuousAt (rightPressure d) (c.atY-d.B) := pressure_continuous _ _ _ (sub_pos.mpr gt) (weight_distances d).1
  have ccont : ContinuousAt (fun y : ℝ => y-d.B) c.atY := continuousAt_id.sub continuousAt_const
  have cont := ContinuousAt.comp (f:=fun y : ℝ => y-d.B) (x:=c.atY) pcont ccont
  apply tendsto_nhds_unique (prefix_time_limit d h l c r cut ax)
  apply cont.continuousWithinAt.tendsto.congr'
  filter_upwards [eventually_away_poles d.nodes c.atY,(eventually_gt_nhds gt).filter_mono nhdsWithin_le_nhds]
    with y absent later
  exact (right_pressure_off_nodes d h absent later).symm

theorem suffix_pressure (d : Data) (h : Signed d) (l : List K) (c : K) (r : List K)
    (cut : d.corners=l++c::r) (ax : ∀ k∈l++[c],axialCorner k) (lt : c.atY<d.A) :
    backward r c.atY 0 0=leftPressure d (d.A-c.atY) := by
  have pcont : ContinuousAt (leftPressure d) (d.A-c.atY) := pressure_continuous _ _ _ (sub_pos.mpr lt) (weight_distances d).2
  have ccont : ContinuousAt (fun y : ℝ => d.A-y) c.atY := continuousAt_const.sub continuousAt_id
  have cont := ContinuousAt.comp (f:=fun y : ℝ => d.A-y) (x:=c.atY) pcont ccont
  apply tendsto_nhds_unique (suffix_time_limit d h l c r cut ax)
  apply cont.continuousWithinAt.tendsto.congr'
  filter_upwards [eventually_away_poles d.nodes c.atY,(eventually_lt_nhds lt).filter_mono nhdsWithin_le_nhds]
    with y absent earlier
  exact (left_pressure_off_nodes d h absent earlier).symm

#print axioms pressures_lower
#print axioms pressures_decreasing
#print axioms prefix_pressure
#print axioms suffix_pressure
end
end VacuumBlackHoles.GeneralTransfer
