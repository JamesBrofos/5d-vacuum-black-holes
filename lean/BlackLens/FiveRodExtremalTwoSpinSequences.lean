import BlackLens.FiveRodExtremalNearby
import BlackLens.FiveRodExtremalRates

/-! Winding-one extremal sequences with either prescribed sign of the second
angular momentum. The first angular momentum is positive throughout. -/
namespace BlackLens.FiveRod.Extremal.Chart
noncomputable section
open Filter
open scoped Topology
set_option maxHeartbeats 0

/-- Coordinates along the positive-length part of the recentered zero branch. -/
structure RegularChart (k : Surface) (s : ℕ→ℝ) (y : ℕ→Vec ℝ) : Prop where
  positive : ∀ i, 0<s i
  vanishes : Tendsto s atTop (𝓝 0)
  centerLimit : Tendsto y atTop (𝓝 (fun j => (secondJet k j:ℝ)))
  outer : ∀ i, 0<(input k (s i,y i)).2 6
  momentum : ∀ i, 0<(physical k (s i) (y i)).j
  regular : ∀ i, (partialJacobian k (s i,y i)).IsInvertible
  equations : ∀ i, vectorSystem k (s i,y i)=0
  signs : ∀ i (r : Reading), 0<(r.coefficient:ℝ)*(Reading.observable k r).original (data k (s i,y i))

theorem regular_chart (k : Surface) : ∃ (s : ℕ→ℝ) (y : ℕ→Vec ℝ), RegularChart k s y := by
  obtain ⟨curve,hcurve,heq⟩ := implicit_curve (system k) (secondJet k) (jacobianInverse k)
    (system_zeros k) ((system_jacobian k) ▸ jacobian_right k) ((system_jacobian k) ▸ jacobian_left k)
  let t := fun i : ℕ => 1/((i:ℝ)+1)
  let y := fun i => curve (t i)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (i : ℕ) : 0<t i := by dsimp [t]; positivity
  have hy : Tendsto y atTop (𝓝 (fun j => (secondJet k j:ℝ))) := hcurve.comp ht
  have cu : Tendsto (fun i => (t i,y i)) atTop (𝓝 (Expr.realPoint ((0:ℚ),secondJet k))) := by
    simpa [Expr.realPoint] using ht.prodMk_nhds hy
  have b0 := ((continuous_apply 6).comp continuous_snd).continuousAt.tendsto.comp (shifted_tendsto k ht hy)
  have bpos : ∀ᶠ i in atTop, 0<(input k (t i,y i)).2 6 := by
    apply b0.eventually (eventually_gt_nhds ?_)
    norm_num [Expr.realPoint,center]
  have jpos : ∀ᶠ i in atTop, 0<(physical k (t i) (y i)).j := by
    apply (tendsto_pi_nhds.mp (coordinates_tendsto k ht hy) 2).eventually
    exact eventually_gt_nhds (by norm_num [coordinates,extremalExteriorData])
  have late : ∀ᶠ i in atTop, 0<(input k (t i,y i)).2 6 ∧ 0<(physical k (t i) (y i)).j ∧
      (partialJacobian k (t i,y i)).IsInvertible ∧ vectorSystem k (t i,y i)=0 ∧
      ∀ r : Reading, 0<(r.coefficient:ℝ)*(Reading.observable k r).original (data k (t i,y i)) := by
    filter_upwards [bpos,jpos,cu.eventually (eventually_invertible k),ht.eventually heq,
      eventually_units k ht hy] with i b j reg eq unit
    refine ⟨b,j,reg,funext eq,?_⟩
    intro r
    rw [Reading.original_formula k r (t i,y i) (hp i) b j,mul_left_comm]
    exact mul_pos (zpow_pos (hp i) _) (unit r)
  obtain ⟨N,hn⟩ := eventually_atTop.mp late
  have hn' (i : ℕ) := hn (i+N) (Nat.le_add_left N i)
  have inc := tendsto_add_atTop_nat N
  exact ⟨fun i => t (i+N),fun i => y (i+N),fun i => hp _,ht.comp inc,hy.comp inc,
    fun i => (hn' i).1,fun i => (hn' i).2.1,fun i => (hn' i).2.2.1,
    fun i => (hn' i).2.2.2.1,fun i => (hn' i).2.2.2.2⟩

def limitRecord : RecordSpace := (coordinates (extremalExteriorData 0),fun r => (r.coefficient:ℝ))

theorem RegularChart.record_limit {k : Surface} {s : ℕ→ℝ} {y : ℕ→Vec ℝ} (h : RegularChart k s y) :
    Tendsto (fun i => record k (s i) (data k (s i,y i))) atTop (𝓝 limitRecord) := by
  apply Tendsto.prodMk_nhds (coordinates_tendsto k h.vanishes h.centerLimit)
  apply tendsto_pi_nhds.mpr
  intro r
  apply (Reading.unit_tendsto k r h.vanishes h.centerLimit).congr'
  filter_upwards with i
  rw [Reading.original_formula k r (s i,y i) (h.positive i) (h.outer i) (h.momentum i)]
  exact (mul_div_cancel_left₀ _ (zpow_ne_zero _ (h.positive i).ne')).symm

/-- Any additional open condition along a tail of the singly spinning chart
is preserved when the second spin is opened at each point. -/
theorem RegularChart.perturb {k : Surface} {s : ℕ→ℝ} {y : ℕ→Vec ℝ} (h : RegularChart k s y)
    (t : SpinSign) (Q : Data→Prop)
    (hQ : ∀ᶠ i in atTop, ∀ᶠ z : Point ℝ in 𝓝 (0,y i), Q (spinAt k (s i) z.2 z.1)) :
    ∃ (scale : ℕ→ℝ) (p : ℕ→Data), ExtremalSequence k scale p ∧
      ∀ i, t.holds (p i).j2 ∧ Q (p i) := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp hQ
  let m := fun i : ℕ => i+N
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat N
  have step (i : ℕ) := nearby k t (h.positive (m i)) (h.outer _) (h.momentum _) (h.regular _)
    (h.equations _) (h.signs _) Q (hn _ (Nat.le_add_left N i)) (h.positive (m i))
  choose p hp using step
  have near : Tendsto (fun i => dist (record k (s (m i)) (data k (s (m i),y (m i))))
      (record k (s (m i)) (p i))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.vanishes.comp hm)
      (fun _ => dist_nonneg) (fun i => (hp i).2.2.2.2.2.2.le)
  have lim : Tendsto (fun i => record k (s (m i)) (p i)) atTop (𝓝 limitRecord) :=
    (h.record_limit.comp hm).congr_dist near
  have par := (continuous_fst.tendsto limitRecord).comp lim
  refine ⟨fun i => s (m i),p,?_,fun i => ⟨(hp i).1,(hp i).2.2.2.2.2.1⟩⟩
  refine ⟨fun i => h.positive _,h.vanishes.comp hm,finite_of_coordinates par,
    fun i => ⟨(hp i).2.2.1,(hp i).2.2.2.1⟩,fun i => (hp i).2.1,fun i => (hp i).2.2.2.2.1,
    ?_⟩
  intro r
  have read : Tendsto (fun i => (record k (s (m i)) (p i)).2) atTop (𝓝 limitRecord.2) := (continuous_snd.tendsto limitRecord).comp lim
  exact tendsto_pi_nhds.mp read r

/-- Both nonzero second-spin signs occur on each original balance surface,
with the same signed spectral residues and sharp complementary gap rate. -/
theorem two_spin_sequences (k : Surface) (t : SpinSign) :
    ∃ (s : ℕ→ℝ) (p : ℕ→Data), ExtremalSequence k s p ∧ ∀ i, t.holds (p i).j2 := by
  obtain ⟨s,y,h⟩ := regular_chart k
  obtain ⟨scale,p,h',more⟩ := h.perturb t (fun _ => True) (by simp)
  exact ⟨scale,p,h',fun i => (more i).1⟩

#print axioms two_spin_sequences
end
end BlackLens.FiveRod.Extremal.Chart
