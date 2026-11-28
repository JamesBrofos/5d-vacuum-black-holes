import BlackLens.FiveRodExtremalMiddle
import BlackLens.FiveRodOpenRodContinuity

/-! Fully signed rotating sequences, with the adapted diagonal sign required
by (17)–(18) throughout all five open rods. -/
namespace BlackLens.FiveRod.Extremal.Chart
noncomputable section
open OpenRods Filter
open scoped Topology
set_option maxHeartbeats 0

theorem SignedSurface.endpoints {k : Surface} {p : Data} (h : SignedSurface k p) :
    EndpointSigns 1 p :=
  ⟨h.leftPlus,h.horizonMinus,h.horizonPlus,h.innerMinus,h.dPlus,h.eMinus,h.ePlus,h.rMinus⟩

theorem SignedSurface.open_of_middle {k : Surface} {p : Data} (h : SignedSurface k p)
    (hc : middle 1 p) : OpenSignature 1 p :=
  (certificate_of_middle h.horizon h.inner h.outer h.endpoints hc).open_signature h.horizon h.inner h.outer

theorem RegularChart.middles {k : Surface} {s : ℕ→ℝ} {y : ℕ→Vec ℝ} (h : RegularChart k s y) :
    ∀ᶠ i in atTop, middle 1 (data k (s i,y i)) := by
  have rod (r : Rod) : ∀ᶠ i in atTop,
      0<weight 1 (data k (s i,y i)) r 1 ∧ 0<weight 1 (data k (s i,y i)) r 2 :=
    (h.eventually_middle r 0).and (h.eventually_middle r 1)
  filter_upwards [rod .L,rod .H,rod .D,rod .E,rod .R] with i hl hh hd he hr r
  cases r <;> assumption

theorem RegularChart.base_surface {k : Surface} {s : ℕ→ℝ} {y : ℕ→Vec ℝ}
    (h : RegularChart k s y) (i : ℕ) : SignedSurface k (data k (s i,y i)) := by
  let q := physical k (s i) (y i)
  have ph : q.data.h=3*(s i)^2 := phys_h _ (h.momentum i).ne'
  have hh : 0<q.data.h := by rw [ph]; exact mul_pos (by norm_num) (pow_pos (h.positive i) 2)
  have hd : 0<q.data.lamD := pow_pos (h.positive i) 2
  have he : 0<q.data.e := mul_pos (h.outer i) (pow_pos (h.positive i) 3)
  have eq : perturbedSystem k (s i) (0,y i)=0 := (perturbed_zero k _ _).trans (h.equations i)
  apply signed_surface_of_rows k _ hh hd he _ (h.signs i)
  intro j
  have e := original_of_perturbed k (h.positive i) (h.outer i) (h.momentum i) eq j
  simpa only [spinAt,Physical.spinning_zero] using e

theorem RegularChart.drop {k : Surface} {s : ℕ→ℝ} {y : ℕ→Vec ℝ} (h : RegularChart k s y) (N : ℕ) :
    RegularChart k (fun i => s (i+N)) (fun i => y (i+N)) :=
  ⟨fun i => h.positive (i+N),h.vanishes.comp (tendsto_add_atTop_nat N),h.centerLimit.comp (tendsto_add_atTop_nat N),
   fun i => h.outer (i+N),fun i => h.momentum (i+N),fun i => h.regular (i+N),fun i => h.equations (i+N),fun i => h.signs (i+N)⟩

theorem RegularChart.extremal_sequence {k : Surface} {s : ℕ→ℝ} {y : ℕ→Vec ℝ} (h : RegularChart k s y) :
    ExtremalSequence k s (fun i => data k (s i,y i)) := by
  have lim := h.record_limit
  have par := (continuous_fst.tendsto limitRecord).comp lim
  have read : Tendsto (fun i => (record k (s i) (data k (s i,y i))).2) atTop (𝓝 limitRecord.2) :=
    (continuous_snd.tendsto limitRecord).comp lim
  exact ⟨h.positive,h.vanishes,finite_of_coordinates par,
    fun i => ⟨phys_h _ (h.momentum i).ne',rfl⟩,h.momentum,h.base_surface,fun r => tendsto_pi_nhds.mp read r⟩

theorem single_spin_open_sequences (k : Surface) :
    ∃ (s : ℕ→ℝ) (p : ℕ→Data), ExtremalSequence k s p ∧ ∀ i, (p i).j2=0 ∧ OpenSignature 1 (p i) := by
  obtain ⟨s,y,h⟩ := regular_chart k
  obtain ⟨N,hN⟩ := eventually_atTop.mp h.middles
  have later := h.drop N
  refine ⟨_,_,later.extremal_sequence,?_⟩
  intro i
  exact ⟨rfl,(later.base_surface i).open_of_middle (hN (i+N) (Nat.le_add_left N i))⟩

/-- Both individual balance surfaces carry positive-length two-spin data with
the correct determinant signs on every open rod and the sharp complementary
gap asymptotic. Either sign of the second spin can be prescribed. -/
theorem two_spin_open_sequences (k : Surface) (t : SpinSign) :
    ∃ (s : ℕ→ℝ) (p : ℕ→Data), ExtremalSequence k s p ∧
      ∀ i, t.holds (p i).j2 ∧ OpenSignature 1 (p i) := by
  obtain ⟨s,y,h⟩ := regular_chart k
  have keep : ∀ᶠ i in atTop, ∀ᶠ z : Point ℝ in 𝓝 (0,y i), middle 1 (spinAt k (s i) z.2 z.1) := by
    filter_upwards [h.middles] with i mid
    have sm := spin_smooth k (s i) (0,y i) Prod.fst contDiffAt_fst (h.momentum i).ne'
    apply middle_open sm
    simpa only [spinAt,Physical.spinning_zero] using mid
  obtain ⟨scale,p,hs,hm⟩ := h.perturb t (middle 1) keep
  exact ⟨scale,p,hs,fun i => ⟨(hm i).1,(hs.surface i).open_of_middle (hm i).2⟩⟩

#print axioms single_spin_open_sequences
#print axioms two_spin_open_sequences
end
end BlackLens.FiveRod.Extremal.Chart
