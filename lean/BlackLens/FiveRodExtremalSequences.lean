import BlackLens.FiveRodExtremalSigned

/-! Positive-length winding-one sequences on the actual inner and outer balance
surfaces, converging to the same extremal exterior data. -/
namespace BlackLens.FiveRod.Extremal.Chart
noncomputable section
open Filter
open scoped Topology Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The ten finite parameters in the order of `FiniteParameterLimit`. -/
def coordinates (p : Data) : Fin 10→ℝ :=
  ![p.lamD,p.e,p.j1,p.j2,p.w1,p.w2,p.f0,p.f1,p.g0,p.g1]

theorem finite_of_coordinates {p : ℕ→Data} {z : Data}
    (h : Tendsto (fun i => coordinates (p i)) atTop (𝓝 (coordinates z))) :
    FiniteParameterLimit p z := by
  have row (j : Fin 10) := tendsto_pi_nhds.mp h j
  exact ⟨row 0,row 1,row 2,row 3,row 4,row 5,row 6,row 7,row 8,row 9⟩

theorem coordinates_tendsto {ι : Type*} {l : Filter ι} (k : Surface) {s : ι→ℝ} {y : ι→Vec ℝ}
    (hs : Tendsto s l (𝓝 0)) (hy : Tendsto y l (𝓝 (fun j => (secondJet k j:ℝ)))) :
    Tendsto (fun i => coordinates (data k (s i,y i))) l (𝓝 (coordinates (extremalExteriorData 0))) := by
  let z := Expr.realPoint ((0:ℚ),center)
  have cont : ContinuousAt (fun a : Point ℝ => coordinates (physicalInput a).data) z := by
    apply continuousAt_pi.mpr
    intro j
    fin_cases j <;> simp [coordinates,physicalInput,Physical.data] <;>
      fun_prop (disch := norm_num [z,Expr.realPoint])
  have eq : (physicalInput z).data=extremalExteriorData 0 := by
    simp [physicalInput,z,Expr.realPoint,Physical.data,extremalExteriorData]
  have hc := cont.tendsto.comp (shifted_tendsto k hs hy)
  change Tendsto _ l (𝓝 (coordinates (physicalInput z).data)) at hc
  rw [eq] at hc
  exact hc

structure ExtremalSequence (k : Surface) (s : ℕ→ℝ) (p : ℕ→Data) : Prop where
  positive : ∀ i, 0<s i
  zero : Tendsto s atTop (𝓝 0)
  parameters : FiniteParameterLimit p (extremalExteriorData 0)
  lengths : ∀ i, (p i).h=3*(s i)^2 ∧ (p i).lamD=(s i)^2
  firstSpin : ∀ i, 0<(p i).j1
  surface : ∀ i, SignedSurface k (p i)
  leading : ∀ r : Reading, Tendsto
    (fun i => (Reading.observable k r).original (p i)/(s i)^r.exponent) atTop (𝓝 (r.coefficient:ℝ))

/-- Both branches consist of positive-length rotating data. They satisfy the
full spectral equations, every endpoint sign, all finite lower gauges and
their respective original balance equations. -/
theorem singly_spinning_sequences (k : Surface) :
    ∃ (s : ℕ→ℝ) (p : ℕ→Data), ExtremalSequence k s p ∧ ∀ i, (p i).j2=0 := by
  obtain ⟨curve,hcurve,heq⟩ := zero_branch k
  let t := fun i : ℕ => 1/((i:ℝ)+1)
  let y := fun i => curve (t i)
  let a := fun i => (t i,y i)
  let p := fun i => data k (a i)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht_pos (i : ℕ) : 0<t i := by dsimp [t]; positivity
  have hy : Tendsto y atTop (𝓝 (fun j => (secondJet k j:ℝ))) := hcurve.comp ht
  have coord := coordinates_tendsto k ht hy
  have b_zero := ((continuous_apply 6).comp continuous_snd).continuousAt.tendsto.comp
    (shifted_tendsto k ht hy)
  have bpos : ∀ᶠ i in atTop, 0<(input k (a i)).2 6 := by
    apply b_zero.eventually
    apply eventually_gt_nhds
    norm_num [Expr.realPoint,center]
  have jpos : ∀ᶠ i in atTop, 0<(physicalInput (input k (a i))).j := by
    apply (tendsto_pi_nhds.mp coord 2).eventually
    exact eventually_gt_nhds (by norm_num [coordinates,extremalExteriorData])
  have late : ∀ᶠ i in atTop, 0<(input k (a i)).2 6 ∧ 0<(physicalInput (input k (a i))).j ∧
      SignedSurface k (p i) := by
    filter_upwards [bpos,jpos,ht.eventually heq,eventually_units k ht hy] with i b j eq unit
    exact ⟨b,j,signed_surface k (a i) (ht_pos i) b j eq unit⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp late
  have late' (i : ℕ) := hN (i+N) (Nat.le_add_left N i)
  have un := tendsto_add_atTop_nat N
  refine ⟨fun i => t (i+N),fun i => p (i+N),?_,fun _ => rfl⟩
  refine ⟨fun i => ht_pos _,ht.comp un,finite_of_coordinates (coord.comp un),?_,
    fun i => (late' i).2.1,fun i => (late' i).2.2,?_⟩
  · intro i
    exact ⟨phys_h _ (late' i).2.1.ne',rfl⟩
  · intro r
    apply ((Reading.unit_tendsto k r ht hy).comp un).congr'
    filter_upwards with i
    rw [show (Reading.observable k r).original (p (i+N)) =
          (t (i+N))^r.exponent*Reading.unit k r (a (i+N)) from
      Reading.original_formula k r (a (i+N)) (ht_pos _) (late' i).1 (late' i).2.1]
    exact (mul_div_cancel_left₀ _ (zpow_ne_zero _ (ht_pos (i+N)).ne')).symm

#print axioms singly_spinning_sequences
end
end BlackLens.FiveRod.Extremal.Chart
