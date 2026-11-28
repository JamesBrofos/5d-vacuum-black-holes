import VacuumBlackHoles.GeneralCornerPressureSource

/-! The two finite positive measures on the time poles across the horizon.
Their mass normalizations include the unit mass coefficient from infinity. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Finset Filter Polynomial
open scoped Matrix Topology

def leftTimeNodes (d : Data) := d.nodes.filter (·<d.B)
def rightTimeNodes (d : Data) := d.nodes.filter (d.A<·)
def rightPressureWeight (d : Data) (z : ℝ) := -leftTimePole d z
def leftPressureWeight (d : Data) (z : ℝ) := rightTimePole d z

private theorem side_cases (d : Data) {x : ℝ} (hx : x∈d.nodes) :
    x∈d.firstPart.map Corner.atY ∨ x=d.A ∨ x=d.B ∨ x∈d.lastPart.map Corner.atY := by
  simpa only [Data.nodes,List.mem_toFinset,corners_horizon d,afterH_start d,
    List.map_append,List.map_cons,List.mem_append,List.mem_cons,Data.horizonLower,
    Data.horizonUpper] using hx

theorem pressure_weights_nonneg (d : Data) (h : Signed d) :
    (∀x∈leftTimeNodes d,0≤rightPressureWeight d x) ∧
    (∀x∈rightTimeNodes d,0≤leftPressureWeight d x) := by
  constructor <;> intro x hx
  · obtain ⟨mem,lt⟩ := mem_filter.mp hx
    exact neg_nonneg.mpr ((time_pole_signs d h mem).1 lt.ne)
  · obtain ⟨mem,lt⟩ := mem_filter.mp hx
    exact (time_pole_signs d h mem).2 lt.ne'

theorem time_poles_outside (d : Data) (h : Signed d) {x : ℝ} (hx : x∈d.nodes) :
    (d.B<x → leftTimePole d x=0) ∧ (x<d.A → rightTimePole d x=0) := by
  have ab : d.A<d.B := lt_add_of_pos_right _ h.horizon
  rcases side_cases d hx with early|rfl|rfl|late
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp early
    exact ⟨fun gt => (((before_horizon d h hc).trans ab).not_gt gt).elim,
      fun _ => (time_poles_far_zero d h).2 c hc⟩
  · exact ⟨fun gt => (ab.not_gt gt).elim,fun lt => (lt_irrefl _ lt).elim⟩
  · exact ⟨fun gt => (lt_irrefl _ gt).elim,fun lt => (ab.not_gt lt).elim⟩
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp late
    exact ⟨fun _ => (time_poles_far_zero d h).1 c hc,
      fun lt => ((ab.trans (after_horizon d h hc)).not_gt lt).elim⟩

private theorem sum_selected (s : Finset ℝ) (u : ℝ) (hu : u∈s) (P : ℝ→Prop) [DecidablePred P]
    (excluded : ¬P u) (f : ℝ→ℝ) (zero : ∀x∈s,x≠u→¬P x→f x=0) :
    (∑x∈s,f x)=f u+∑x∈s.filter P,f x := by
  have sub : insert u (s.filter P)⊆s := insert_subset hu (filter_subset _ _)
  have eq := Finset.sum_subset sub (fun x hx hn => zero x hx
    (fun e => hn (e ▸ mem_insert_self _ _)) (fun v => hn (mem_insert_of_mem (mem_filter.mpr ⟨hx,v⟩))))
  simpa [sum_insert (show u∉s.filter P by simp [excluded])] using eq.symm

theorem sum_right_time_support (d : Data) (h : Signed d) (f : ℝ→ℝ)
    (far : ∀x∈d.nodes,d.B<x→f x=0) :
    (∑x∈d.nodes,f x)=f d.B+∑x∈leftTimeNodes d,f x := by
  have cut : d.corners=(d.firstPart++[d.horizonLower])++d.horizonUpper::d.lastPart := by
    simp [corners_horizon d,afterH_start d]
  have hb : d.B∈d.nodes := (node_parts d h _ _ _ cut).1
  exact sum_selected d.nodes d.B hb (·<d.B) (lt_irrefl _) f
    fun x hx ne nlt => far x hx (lt_of_le_of_ne (le_of_not_gt nlt) ne.symm)

theorem sum_left_time_support (d : Data) (h : Signed d) (f : ℝ→ℝ)
    (far : ∀x∈d.nodes,x<d.A→f x=0) :
    (∑x∈d.nodes,f x)=f d.A+∑x∈rightTimeNodes d,f x := by
  have ha : d.A∈d.nodes := (node_parts d h _ _ _ (corners_horizon d)).1
  exact sum_selected d.nodes d.A ha (d.A<·) (lt_irrefl _) f
    fun x hx ne nlt => far x hx (lt_of_le_of_ne (le_of_not_gt nlt) ne)

theorem normalized_time_measures (d : Data) (h : Signed d) :
    1+∑x∈leftTimeNodes d,rightPressureWeight d x=(d.Hplus)⁻¹ ∧
    1+∑x∈rightTimeNodes d,leftPressureWeight d x=(d.Hminus)⁻¹ := by
  have l := sum_right_time_support d h (leftTimePole d) fun _ hx => (time_poles_outside d h hx).1
  have r := sum_left_time_support d h (rightTimePole d) fun _ hx => (time_poles_outside d h hx).2
  rw [show (∑x∈d.nodes,leftTimePole d x)=1 from left_time_sum d h] at l
  rw [show (∑x∈d.nodes,rightTimePole d x)= -1 from right_time_sum d h] at r
  obtain ⟨ab,ba⟩ := horizon_time_masses d h
  constructor
  · simp only [rightPressureWeight,sum_neg_distrib,←ab]
    linarith only [l]
  · change 1+∑x∈rightTimeNodes d,rightTimePole d x=(d.Hminus)⁻¹
    linarith only [r,ba]

theorem horizon_magnitudes_le_one (d : Data) (h : Signed d) : d.Hplus≤1 ∧ d.Hminus≤1 := by
  have masses := normalized_time_measures d h
  have pos := pressure_weights_nonneg d h
  have leH {v : ℝ} (hv : 0<v) (l : 1≤v⁻¹) : v≤1 := by
    rw [←one_div,le_div_iff₀ hv] at l;simpa using l
  exact ⟨leH h.upperH (by linarith only [masses.1,sum_nonneg (pos.1)]),
    leH h.lowerH (by linarith only [masses.2,sum_nonneg (pos.2)])⟩

theorem time_series (d : Data) (h : Signed d) {y : ℝ} (hy : y∉d.nodes) :
    fraction d.nodes (leftTimePoly d) y=1+(d.Hplus)⁻¹/(y-d.B)+
      ∑x∈leftTimeNodes d,leftTimePole d x/(y-x) ∧
    fraction d.nodes (rightTimePoly d) y=1-(d.Hminus)⁻¹/(y-d.A)+
      ∑x∈rightTimeNodes d,rightTimePole d x/(y-x) := by
  obtain ⟨l,r⟩ := time_constants d h
  have first := partial_of_constant d.nodes (leftTimePoly d) 1 l hy
  have second := partial_of_constant d.nodes (rightTimePoly d) 1 r hy
  change _=1+∑x∈d.nodes,leftTimePole d x/(y-x) at first
  change _=1+∑x∈d.nodes,rightTimePole d x/(y-x) at second
  have upper := sum_right_time_support d h (fun x => leftTimePole d x/(y-x))
    fun x hx lt => by simp [(time_poles_outside d h hx).1 lt]
  have lower := sum_left_time_support d h (fun x => rightTimePole d x/(y-x))
    fun x hx lt => by simp [(time_poles_outside d h hx).2 lt]
  have masses := horizon_time_masses d h
  rw [first,second,upper,lower,masses.1,show rightTimePole d d.A= -(d.Hminus)⁻¹ from neg_eq_iff_eq_neg.mp masses.2]
  exact ⟨by ring,by ring⟩

#print axioms normalized_time_measures
#print axioms horizon_magnitudes_le_one
#print axioms time_series
end
end VacuumBlackHoles.GeneralTransfer
