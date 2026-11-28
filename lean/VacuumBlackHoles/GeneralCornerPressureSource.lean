import VacuumBlackHoles.GeneralCornerProduct
import VacuumBlackHoles.GeneralTransferMass
import VacuumBlackHoles.GeneralTransferHorizonPoles

/-! Laurent coefficients and removable nodes of the two exterior time
entries of the original arbitrary single-horizon transfer. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Finset Filter Polynomial
open scoped Matrix Topology

def leftTimePoly (d : Data) := padded [] [] d.corners d.L d.L 0 0
def rightTimePoly (d : Data) := padded d.corners [] [] d.right d.right 0 0
def leftTimePole (d : Data) := nodeResidue d.nodes (fun y => (leftTimePoly d).eval y)
def rightTimePole (d : Data) := nodeResidue d.nodes (fun y => (rightTimePoly d).eval y)

theorem time_native (d : Data) (y : ℝ) :
    mixed [] d.corners d.L d.L y 0 0=forward d.corners y 0 0 ∧
    mixed d.corners [] d.right d.right y 0 0=backward d.corners y 0 0 := by
  have eb : backward [] y=1 := by simp [backward]
  have ef : forward [] y=1 := by simp [forward]
  simp only [mixed,eb,ef,Matrix.mul_one]
  generalize forward d.corners y=P
  generalize backward d.corners y=Q
  constructor
  · simp [paired,Data.L,leftRod,central,infinityForm,Matrix.mul_apply,Fin.sum_univ_three]
  · simp [paired,Data.right,central,infinityForm,Matrix.mul_apply,Fin.sum_univ_three]
    simp [Matrix.vecMul_apply_eq_sum,Matrix.mul_apply,Fin.sum_univ_three]

theorem time_fractions (d : Data) (h : Signed d) {y : ℝ} (hy : y∉d.nodes) :
    fraction d.nodes (leftTimePoly d) y=forward d.corners y 0 0 ∧
    fraction d.nodes (rightTimePoly d) y=backward d.corners y 0 0 := by
  exact ⟨(outside_mixed d h [] [] d.corners d.L d.L 0 0 rfl hy).trans (time_native d y).1,
    (outside_mixed d h d.corners [] [] d.right d.right 0 0 (by simp) hy).trans (time_native d y).2⟩

theorem time_constants (d : Data) (h : Signed d) :
    Tendsto (fraction d.nodes (leftTimePoly d)) atTop (𝓝 1) ∧
    Tendsto (fraction d.nodes (rightTimePoly d)) atTop (𝓝 1) := by
  have ti := exterior_time_scaled d h
  have l := (unscale _ _ ti.1).add (tendsto_const_nhds (x:=(1:ℝ)))
  have r := (unscale _ _ ti.2).add (tendsto_const_nhds (x:=(1:ℝ)))
  simp only [zero_add] at l r
  constructor
  · apply l.congr'
    filter_upwards [eventually_outside d.nodes] with y hy
    simp [← (outside_mixed d h [] [] d.corners d.L d.L 0 0 rfl hy),leftTimePoly]
  · apply r.congr'
    filter_upwards [eventually_outside d.nodes] with y hy
    simp [← (outside_mixed d h d.corners [] [] d.right d.right 0 0 (by simp) hy),rightTimePoly]

theorem time_poles_at_cut (d : Data) (h : Signed d) (l : List K) (c : K) (r : List K)
    (cut : d.corners=l++c::r) :
    leftTimePole d c.atY=2*leftResidue l c r*((toEarlier d.L c.left l c.atY *ᵥ nativeColumn c.left.upper) 0)^2 ∧
    rightTimePole d c.atY=2*rightResidue l c r*((toLater d.right c.right r c.atY *ᵥ nativeColumn c.right.lower) 0)^2 := by
  have up := upper_source d h [] [] l c r d.L d.L 0 0 (by simpa using cut)
  have low := lower_source d h l c r [] [] d.right d.right 0 0 (by simpa using cut)
  simpa only [List.nil_append,List.append_nil,←cut,leftTimePole,rightTimePole,leftTimePoly,
    rightTimePoly,pow_two] using And.intro up low

theorem time_pole_signs (d : Data) (h : Signed d) {x : ℝ} (hx : x∈d.nodes) :
    (x≠d.B → leftTimePole d x≤0) ∧ (x≠d.A → 0≤rightTimePole d x) := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨l,r,cut⟩ := List.append_of_mem hc
  have s := time_poles_at_cut d h l c r cut
  exact ⟨fun hn => s.1 ▸ mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (h.upperAxis _ _ _ cut hn).le) (sq_nonneg _),
    fun hn => s.2 ▸ mul_nonneg (mul_nonneg (by norm_num) (h.lowerAxis _ _ _ cut hn).le) (sq_nonneg _)⟩

theorem distinguished_time_poles (d : Data) (h : Signed d) :
    leftTimePole d d.B=d.Hplus*d.leftPivot^2 ∧ rightTimePole d d.A= -d.Hminus*d.rightPivot^2 := by
  have c : d.corners=(d.firstPart++[d.horizonLower])++d.horizonUpper::d.lastPart := by
    simp [corners_horizon d,afterH_start d]
  have u := (time_poles_at_cut d h _ _ _ c).1
  have v := (time_poles_at_cut d h _ _ _ (corners_horizon d)).2
  exact ⟨u,by simpa only [Data.Hminus,neg_mul,neg_neg,Data.horizonLower,Data.rightPivot] using v⟩

private theorem leading_one (s : Finset ℝ) (w : ℝ→ℝ) (z : ℝ) (hz : z∈s) (sum : (∑x∈s,w x)=1)
    (rest : ∀ x∈s,x≠z→w x≤0) : 1≤w z := by
  have e := sum_erase_add s w hz
  have q : ∑x∈s.erase z,w x≤0 := sum_nonpos fun x hx => rest x (mem_erase.mp hx).2 (mem_erase.mp hx).1
  linarith only [e,sum,q]

theorem horizon_time_masses (d : Data) (h : Signed d) :
    leftTimePole d d.B=(d.Hplus)⁻¹ ∧ -rightTimePole d d.A=(d.Hminus)⁻¹ := by
  have ab := distinguished_time_poles d h
  have cut : d.corners=(d.firstPart++[d.horizonLower])++d.horizonUpper::d.lastPart := by
    simp [corners_horizon d,afterH_start d]
  have a : d.A∈d.nodes := (node_parts d h _ _ _ (corners_horizon d)).1
  have b : d.B∈d.nodes := (node_parts d h _ _ _ cut).1
  have l := leading_one d.nodes (leftTimePole d) d.B b (left_time_sum d h) fun x hx => (time_pole_signs d h hx).1
  have r := leading_one d.nodes (fun x => -rightTimePole d x) d.A a
    (by rw [sum_neg_distrib];change - ∑z∈d.nodes,rightTimePole d z=1;rw [show (∑z∈d.nodes,rightTimePole d z)= -1 from right_time_sum d h];ring)
    fun x hx hn => neg_nonpos.mpr ((time_pole_signs d h hx).2 hn)
  rw [ab.1] at l
  rw [ab.2,neg_mul,neg_neg] at r
  obtain ⟨u,v⟩ := horizon_time_pivots d h l r
  rw [ab.1,ab.2]
  constructor
  · field_simp [h.upperH.ne']
    nlinarith only [congrArg (fun x : ℝ => x^2) u]
  · field_simp [h.lowerH.ne']
    nlinarith only [congrArg (fun x : ℝ => x^2) v]

private theorem time_entry (P : M) : (P *ᵥ timeUnit) 0=P 0 0 := by
  simp [timeUnit,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem time_prefix (d : Data) (h : Signed d) (l r : List K) (cut : d.corners=l++r)
    (ax : ∀ k∈r,axialCorner k) {y : ℝ} (hy : y∉d.nodes) :
    fraction d.nodes (leftTimePoly d) y=forward l y 0 0 := by
  have nz : poleFactors r y≠0 := Chain.poleFactors_ne (fun e => hy (by
    simp only [Data.nodes,cut,List.map_append,List.mem_toFinset,List.mem_append];exact Or.inr e))
  rw [(time_fractions d h hy).1,cut,forward_join,←time_entry (forward l y*forward r y),←Matrix.mulVec_mulVec,
    (axis_transfers_fix_time r y ax nz).1,time_entry]

theorem time_suffix (d : Data) (h : Signed d) (l r : List K) (cut : d.corners=l++r)
    (ax : ∀ k∈l,axialCorner k) {y : ℝ} (hy : y∉d.nodes) :
    fraction d.nodes (rightTimePoly d) y=backward r y 0 0 := by
  have nz : poleFactors l y≠0 := Chain.poleFactors_ne (fun e => hy (by
    simp only [Data.nodes,cut,List.map_append,List.mem_toFinset,List.mem_append];exact Or.inl e))
  rw [(time_fractions d h hy).2,cut,backward_join,←time_entry (backward r y*backward l y),←Matrix.mulVec_mulVec,
    (axis_transfers_fix_time l y ax nz).2,time_entry]

theorem prefix_time_limit (d : Data) (h : Signed d) (l : List K) (c : K) (r : List K)
    (cut : d.corners=l++c::r) (ax : ∀ k∈c::r,axialCorner k) :
    Tendsto (fraction d.nodes (leftTimePoly d)) (𝓝[≠] c.atY) (𝓝 (forward l c.atY 0 0)) := by
  have cont := (local_cont l c.atY (cut_denominators d h l c r cut).1).1
  have ev : Continuous (fun m : M => m 0 0) := (continuous_apply _).comp (continuous_apply _)
  apply (ev.continuousAt.comp cont).continuousWithinAt.tendsto.congr'
  filter_upwards [eventually_away_poles d.nodes c.atY] with y absent
  exact (time_prefix d h l (c::r) cut ax absent).symm

theorem suffix_time_limit (d : Data) (h : Signed d) (l : List K) (c : K) (r : List K)
    (cut : d.corners=l++c::r) (ax : ∀ k∈l++[c],axialCorner k) :
    Tendsto (fraction d.nodes (rightTimePoly d)) (𝓝[≠] c.atY) (𝓝 (backward r c.atY 0 0)) := by
  have c' : d.corners=(l++[c])++r := by simpa only [List.append_assoc,List.singleton_append] using cut
  have cont := (local_cont r c.atY (cut_denominators d h l c r cut).2).2
  have ev : Continuous (fun m : M => m 0 0) := (continuous_apply _).comp (continuous_apply _)
  apply (ev.continuousAt.comp cont).continuousWithinAt.tendsto.congr'
  filter_upwards [eventually_away_poles d.nodes c.atY] with y absent
  exact (time_suffix d h (l++[c]) r c' ax absent).symm

private theorem zero_from_limit (d : Data) (f : ℝ[X]) {z v : ℝ} (hz : z∈d.nodes)
    (lim : Tendsto (fraction d.nodes f) (𝓝[≠] z) (𝓝 v)) :
    nodeResidue d.nodes (fun y => f.eval y) z=0 := by
  have mul := ((continuousAt_id.sub (continuousAt_const (y:=z))).continuousWithinAt.tendsto (s:={z}ᶜ)).mul lim
  exact tendsto_nhds_unique (ordinary_residue d.nodes f hz) (by simpa using mul)

theorem time_poles_far_zero (d : Data) (h : Signed d) :
    (∀ c∈d.lastPart,leftTimePole d c.atY=0) ∧ (∀ c∈d.firstPart,rightTimePole d c.atY=0) := by
  constructor
  · intro c hc
    obtain ⟨p,r,eq⟩ := List.append_of_mem hc
    let l := d.toUpper++d.horizonUpper::p
    have cut : d.corners=l++c::r := by simp [l,Data.toUpper,corners_horizon d,afterH_start d,eq,List.append_assoc]
    apply zero_from_limit d (leftTimePoly d) (node_parts d h _ _ _ cut).1
    apply prefix_time_limit d h l c r cut
    exact fun k hk => (after_horizon_axial d h).2 _ (eq ▸ List.mem_append_right _ hk)
  · intro c hc
    obtain ⟨l,p,eq⟩ := List.append_of_mem hc
    let r := p++d.horizonLower::d.afterH
    have cut : d.corners=l++c::r := by simp [r,corners_horizon d,eq,List.append_assoc]
    apply zero_from_limit d (rightTimePoly d) (node_parts d h _ _ _ cut).1
    apply suffix_time_limit d h l c r cut
    exact fun k hk => (before_horizon_axial d h).2 _ (eq ▸
      (show k∈l++c::p from by simpa only [List.append_assoc,List.singleton_append] using List.mem_append_left p hk))

#print axioms horizon_time_masses
#print axioms time_poles_far_zero
end
end VacuumBlackHoles.GeneralTransfer
