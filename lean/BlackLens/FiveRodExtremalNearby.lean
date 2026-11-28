import BlackLens.FiveRodExtremalSecondSpin

/-! Selecting nonzero second spins on the two winding-one balance surfaces
while controlling the physical parameters and all scaled matrix readings. -/
namespace BlackLens.FiveRod.Extremal.Chart
noncomputable section
open Filter
open scoped Topology
set_option maxHeartbeats 0

inductive SpinSign | positive | negative

def SpinSign.holds : SpinSign→ℝ→Prop
  | .positive,q => 0<q
  | .negative,q => q<0

theorem SpinSign.ne_zero {t : SpinSign} {q : ℝ} (h : t.holds q) : q≠0 := by
  cases t
  · exact h.ne'
  · exact h.ne

private theorem exists_on_side (t : SpinSign) {A : ℝ→Prop} (h : ∀ᶠ q in 𝓝 0, A q) :
    ∃ q, t.holds q ∧ A q := by
  obtain ⟨ε,hε,hin⟩ := Metric.mem_nhds_iff.mp h
  cases t
  · refine ⟨ε/2,by change 0<ε/2; positivity,hin ?_⟩
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    linarith
  · refine ⟨-(ε/2),by change -(ε/2)<0; linarith,hin ?_⟩
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos (half_pos hε)]
    linarith

abbrev RecordSpace := (Fin 10→ℝ) × (Reading→ℝ)

def record (k : Surface) (s : ℝ) (p : Data) : RecordSpace :=
  (coordinates p,fun r => (Reading.observable k r).original p/s^r.exponent)

theorem SmoothData.record_continuous {P : Point ℝ→Data} {z : Point ℝ} (h : SmoothData P z)
    (k : Surface) (s : ℝ) (hh : 0<(P z).h) (hd : 0<(P z).lamD) (he : 0<(P z).e) :
    ContinuousAt (fun a => record k s (P a)) z := by
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.mpr
    intro j
    fin_cases j <;> first
      | exact h.d.continuousAt | exact h.e.continuousAt
      | exact h.j1.continuousAt | exact h.j2.continuousAt
      | exact h.w1.continuousAt | exact h.w2.continuousAt
      | exact h.f0.continuousAt | exact h.f1.continuousAt
      | exact h.g0.continuousAt | exact h.g1.continuousAt
  · apply continuousAt_pi.mpr
    intro r
    exact (h.original _ hh hd he).continuousAt.div_const _

theorem nearby (k : Surface) (t : SpinSign) {s : ℝ} {y : Vec ℝ} (hs : 0<s)
    (hb : 0<(input k (s,y)).2 6) (hj : 0<(physical k s y).j)
    (invertible : (partialJacobian k (s,y)).IsInvertible) (zero : vectorSystem k (s,y)=0)
    (signs : ∀ r : Reading, 0<(r.coefficient:ℝ)*(Reading.observable k r).original (data k (s,y)))
    (Q : Data→Prop) (keep : ∀ᶠ z : Point ℝ in 𝓝 (0,y), Q (spinAt k s z.2 z.1))
    {ε : ℝ} (hε : 0<ε) :
    ∃ p : Data, t.holds p.j2 ∧ 0<p.j1 ∧ p.h=3*s^2 ∧ p.lamD=s^2 ∧ SignedSurface k p ∧
      Q p ∧ dist (record k s (data k (s,y))) (record k s p)<ε := by
  let z₀ : Point ℝ := (0,y)
  let P := fun z : Point ℝ => spinAt k s z.2 z.1
  have base : P z₀=data k (s,y) := Physical.spinning_zero _
  have geomH : 0<(P z₀).h := by
    rw [base,phys_h _ hj.ne']
    change 0<3*s^2
    positivity
  have geomD : 0<(P z₀).lamD := by change 0<s^2; positivity
  have geomE : 0<(P z₀).e := by change 0<(input k (s,y)).2 6*s^3; positivity
  have sm := spin_smooth k s z₀ Prod.fst contDiffAt_fst hj.ne'
  have bb : ContinuousAt (fun z : Point ℝ => (input k (s,z.2)).2 6) z₀ := by
    dsimp [input,Taylor.shifted]
    fun_prop
  have bj : ∀ᶠ z in 𝓝 z₀, 0<(input k (s,z.2)).2 6 ∧ 0<(physical k s z.2).j :=
    (bb.eventually (eventually_gt_nhds hb)).and (sm.j1.continuousAt.eventually (eventually_gt_nhds hj))
  have good : ∀ᶠ z in 𝓝 z₀, ∀ r : Reading, 0<(r.coefficient:ℝ)*(Reading.observable k r).original (P z) := by
    apply eventually_all.mpr
    intro r
    have c := (continuousAt_const (y:=(r.coefficient:ℝ))).mul (sm.original
      (Reading.observable k r) geomH geomD geomE).continuousAt
    apply c.eventually
    apply eventually_gt_nhds
    change 0<(r.coefficient:ℝ)*(Reading.observable k r).original (P z₀)
    rw [base]
    exact signs r
  have distNear : ∀ᶠ z in 𝓝 z₀, dist (record k s (data k (s,y))) (record k s (P z))<ε := by
    have c := sm.record_continuous k s geomH geomD geomE
    have h := c.eventually (Metric.ball_mem_nhds (record k s (P z₀)) hε)
    filter_upwards [h] with z hz
    rw [← base,dist_comm]
    exact hz
  obtain ⟨g,hg,heq⟩ := second_ift k hs hb hj invertible zero
  have inChart : Tendsto (fun a => (a,g a)) (𝓝 0) (𝓝 z₀) := tendsto_id.prodMk_nhds hg
  obtain ⟨a,sg,⟨bounds,signs',rec',keep'⟩,eq⟩ := exists_on_side t
    ((inChart.eventually (bj.and (good.and (distNear.and keep)))).and heq)
  let p := spinAt k s (g a) a
  have ph : p.h=3*s^2 := Physical.spinning_h _ _ bounds.2.ne'
  have phpos : 0<p.h := by rw [ph]; positivity
  have pd : 0<p.lamD := by change 0<s^2; positivity
  have pe : 0<p.e := by change 0<(input k (s,g a)).2 6*s^3; exact mul_pos bounds.1 (pow_pos hs _)
  have signed := signed_surface_of_rows k p phpos pd pe (original_of_perturbed k hs bounds.1 bounds.2 eq) signs'
  exact ⟨p,sg,bounds.2,ph,rfl,signed,keep',rec'⟩

#print axioms nearby
end
end BlackLens.FiveRod.Extremal.Chart
