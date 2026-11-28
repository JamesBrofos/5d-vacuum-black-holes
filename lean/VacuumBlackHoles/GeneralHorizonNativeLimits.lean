import VacuumBlackHoles.GeneralHorizonNativeInfinity
import VacuumBlackHoles.GeneralTransferRegular
import VacuumBlackHoles.GeneralTransferDet

/-! Native determinants and the simple-pole limits of the angular block and
its inverse cofactor. All formulas use the doubled endpoint coordinate. -/
namespace VacuumBlackHoles.GeneralHorizonNative
noncomputable section
open Matrix Polynomial Finset Filter General GeneralTransfer SameSide
open scoped Matrix Topology

theorem native_det (d : D) (h : Signed d) {y : ℝ} (hy : y∉d.nodes) : (native d y).det= -1 := by
  have nz : poleFactors d.corners y≠0 := (denominator_all d h y) ▸ nodal_nonzero _ hy
  rw [cut_horizon,poleFactors_append] at nz
  have vl (c : K) (hc : c∈beforeH d) := all_valid d h c (cut_horizon d ▸ List.mem_append_left _ hc)
  have vr (c : K) (hc : c∈d.afterH) := all_valid d h c (cut_horizon d ▸ List.mem_append_right _ hc)
  have unit : d.H.inv.det^2=1 := by norm_num [GeneralTransfer.Data.H,GeneralTransfer.Data.charges,
    SameSide.Data.horizon,Matrix.det_fin_three]
  exact same_rod_det _ _ _ _ unit vl vr (mul_ne_zero_iff.mp nz).1 (mul_ne_zero_iff.mp nz).2

theorem native_symmetric (d : D) (h : Signed d) (y : ℝ) : (native d y).IsSymm := by
  rw [source_normalized];exact (source_symmetric d h y).smul _

theorem angular_continuous (d : D) (h : Signed d) {x : ℝ} (hx : x∉exterior d) :
    ContinuousAt (angularValue d h) x := by
  have p : Continuous (fun y => evaluate y (reduced d h)) := continuous_matrix fun i j => (reduced d h i j).continuous
  exact ((nodeProduct (exterior d)).continuousAt.inv₀ (nodal_nonzero _ hx)).smul p.continuousAt

theorem angular_symmetric (d : D) (h : Signed d) {x : ℝ} (hx : x∉exterior d) :
    (angularValue d h x).IsSymm := by
  have near : ∀ᶠ y in 𝓝[≠] x,(angularValue d h y).IsSymm := by
    filter_upwards [eventually_away_poles d.nodes x] with y hy
    rw [normalized_angular d h hy]
    simp [Matrix.IsSymm,projected,Matrix.transpose_mul,(native_symmetric d h y).eq,Matrix.mul_assoc]
  have tc := (angular_continuous d h hx).continuousWithinAt.tendsto (s:={x}ᶜ)
  exact tendsto_nhds_unique (tendsto_transpose tc) (tc.congr' (near.mono fun _ sy => sy.eq.symm))

theorem shifted_continuous (d : D) : Continuous (fun y => shifted (spins d) (parameter d y)) := by
  apply continuous_matrix;intro i j;fin_cases i <;> fin_cases j <;> simp [shifted,parameter] <;> fun_prop

theorem normal_continuous (d : D) : Continuous (fun y => normal (spins d) (parameter d y)) := by
  apply continuous_pi;intro i;fin_cases i <;> simp [normal,parameter] <;> fun_prop

def angularResidue (d : D) (h : Signed d) (x : ℝ) : Form := fun i j =>
  nodeResidue (exterior d) (fun u => (reduced d h i j).eval u) x

theorem angular_residue_limit (d : D) (h : Signed d) {x : ℝ} (hx : x∈exterior d) :
    Tendsto (fun y : ℝ => (y-x) • angularValue d h y) (𝓝[≠] x) (𝓝 (angularResidue d h x)) := by
  apply tendsto_pi_nhds.mpr;intro i;apply tendsto_pi_nhds.mpr;intro j
  simpa [angularValue,angularResidue,evaluate,fraction,div_eq_mul_inv,mul_comm] using
    ordinary_residue (exterior d) (reduced d h i j) hx

theorem angular_residue_source (d : D) (h : Signed d) {x : ℝ} (hx : x∈exterior d) (w : ℝ) (v : V)
    (src : Tendsto (fun y : ℝ => (y-x) • native d y) (𝓝[≠] x) (𝓝 (w • poleSquare v))) :
    angularResidue d h x=w • outer (shifted (spins d) (parameter d x) *ᵥ v) := by
  have sl := ((shifted_continuous d).continuousAt (x:=x)).continuousWithinAt.tendsto (s:={x}ᶜ)
  have e := tendsto_matrix_product (tendsto_matrix_product sl src) (tendsto_transpose sl)
  rw [←projected_square]
  apply tendsto_nhds_unique (angular_residue_limit d h hx)
  apply e.congr'
  filter_upwards [eventually_away_poles d.nodes x] with y hy
  rw [normalized_angular d h hy,projected,Matrix.mul_smul,Matrix.smul_mul]

theorem scaled_contracted (s : ℝ) (F : M) (v : V) : contracted (s • F) v=s*contracted F v := by
  simp [contracted,Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring

theorem contracted_square (s : ℝ) (v w : V) : contracted (s • poleSquare v) w=s*(dotProduct v w)^2 := by
  simp [contracted,poleSquare,Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring

theorem contracted_tendsto {α : Type*} {l : Filter α} {F : α→M} {v : α→V} {A : M} {w : V}
    (hf : Tendsto F l (𝓝 A)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun y => contracted (F y) (v y)) l (𝓝 (contracted A w)) :=
  (continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)).continuousAt.tendsto.comp
    (hf.prodMk_nhds hv)

theorem dual_residue_source (d : D) (h : Signed d) {x : ℝ} (hx : x∈exterior d)
    (q : Poly) (eq : ∀ y∉d.nodes, (angularValue d h y).det=(y-d.A)*(d.B-y)*fraction (exterior d) q y)
    (w : ℝ) (v : V) (src : Tendsto (fun y : ℝ => (y-x) • (native d y)⁻¹) (𝓝[≠] x) (𝓝 (w • poleSquare v))) :
    nodeResidue (exterior d) (fun u => q.eval u) x=
      -(w*(dotProduct v (normal (spins d) (parameter d x)))^2)/((x-d.A)*(d.B-x)) := by
  obtain ⟨a,b⟩ := endpoints_outside d h
  have nx : (x-d.A)*(d.B-x)≠0 := mul_ne_zero (sub_ne_zero.mpr fun e => a (e ▸ hx))
    (sub_ne_zero.mpr fun e => b (e.symm ▸ hx))
  have c : Continuous (fun y : ℝ => (y-d.A)*(d.B-y)) := by fun_prop
  have cv := (c.continuousAt (x:=x)).continuousWithinAt.tendsto (s:={x}ᶜ)
  have nv := ((normal_continuous d).continuousAt (x:=x)).continuousWithinAt.tendsto (s:={x}ᶜ)
  have lim := (contracted_tendsto src nv).neg.div cv nx
  rw [contracted_square] at lim
  apply tendsto_nhds_unique (ordinary_residue (exterior d) q hx)
  apply lim.congr'
  filter_upwards [eventually_away_poles d.nodes x] with y hy
  have e := eq y hy
  rw [normalized_angular d h hy,inverse_cofactor _ (native_det d h hy)] at e
  have hn : y≠d.A ∧ y≠d.B := by
    rw [node_set] at hy;exact ⟨fun e => hy (e ▸ mem_insert_self _ _),
      fun e => hy (e ▸ mem_insert_of_mem (mem_insert_self _ _))⟩
  change -contracted ((y-x) • (native d y)⁻¹) _/((y-d.A)*(d.B-y))=_
  rw [scaled_contracted]
  apply (div_eq_iff (mul_ne_zero (sub_ne_zero.mpr hn.1) (sub_ne_zero.mpr hn.2.symm))).2
  linear_combination (y-x)*e

#print axioms native_det
#print axioms angular_residue_source
#print axioms dual_residue_source
end
end VacuumBlackHoles.GeneralHorizonNative
