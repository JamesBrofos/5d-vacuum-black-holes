import VacuumBlackHoles.RealRodMetricLimit

/-! A uniform bound on the real characteristic segment follows from the
divided smooth coefficients of the physical Gram and its axial derivative.
See `notes/real-rod-short-segments.md`. -/
namespace VacuumBlackHoles.GeneralTransfer.RealRodPairing

open Matrix Filter Set
open scoped Matrix Topology Matrix.Norms.Operator
noncomputable section

/-- In K = g diag(1,1,t)⁻¹ the top cross column has multiplier one and the
bottom row has multiplier t. Conjugating by diag(1,1,s) at t=sx splits them. -/
def rodFactor (H : Block) (q : Column) (d a b : ℝ) : M :=
  !![H 0 0, H 0 1, a * q 0;
     H 1 0, H 1 1, a * q 1;
     b * q 0, b * q 1, d]

private theorem conjugate_factor (s x : ℝ) (hs : s ≠ 0) (H : Block) (q : Column) (d : ℝ) :
    scale s⁻¹ * rodFactor H q d 1 (s*x) * scale s = rodFactor H q d s x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scale,rodFactor,Matrix.diagonal_mul,Matrix.mul_diagonal] <;> field_simp

private theorem scale_mul_inv (s : ℝ) (hs : s ≠ 0) : scale s * scale s⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scale,hs]

private theorem scale_inv (s : ℝ) (hs : s ≠ 0) : (scale s)⁻¹ = scale s⁻¹ :=
  Matrix.inv_eq_right_inv (scale_mul_inv s hs)

/-- Exact conjugation of the current, including a nonzero cross column. The
two input matrices use the coefficients of K and its derivative at fixed t. -/
theorem dividedCurrent (s x : ℝ) (hs : s ≠ 0)
    (H Hz : Block) (q qz : Column) (d dz : ℝ) :
    scale s⁻¹ * (rodFactor Hz qz dz 1 (s*x) * (rodFactor H q d 1 (s*x))⁻¹) * scale s =
      rodFactor Hz qz dz s x * (rodFactor H q d s x)⁻¹ := by
  rw [← conjugate_factor s x hs Hz qz dz, ← conjugate_factor s x hs H q d]
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,scale_inv s hs,scale_inv s⁻¹ (inv_ne_zero hs),inv_inv]
  let A := rodFactor Hz qz dz 1 (s*x)
  let K := rodFactor H q d 1 (s*x)
  calc
    _ = scale s⁻¹ * A * (scale s * scale s⁻¹) * K⁻¹ * scale s := by rw [scale_mul_inv s hs]; noncomm_ring
    _ = _ := by noncomm_ring

private theorem factor_continuousAt {H : ℝ × ℝ → Block} {q : ℝ × ℝ → Column}
    {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hH : ContinuousAt H p) (hq : ContinuousAt q p)
    (hd : ContinuousAt d p) : ContinuousAt (fun w => rodFactor (H w) (q w) (d w) w.1 w.2) p := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  have block (a b : Fin 2) : ContinuousAt (fun y => H y a b) p :=
    continuousAt_pi.mp (continuousAt_pi.mp hH a) b
  have col (a : Fin 2) : ContinuousAt (fun y => q y a) p := continuousAt_pi.mp hq a
  fin_cases i <;> fin_cases j <;> simp [rodFactor] <;>
    first | apply block | exact continuousAt_fst.mul (col _) | exact continuousAt_snd.mul (col _) | exact hd

/-- A continuous matrix function at the origin has one norm bound on every
sufficiently short closed segment 0 ≤ x ≤ s with s > 0. -/
private theorem bounded_segments {f : ℝ × ℝ → M} (h : ContinuousAt f (0,0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc 0 s, ‖f (s,x)‖ ≤ B := by
  let B := ‖f (0,0)‖ + 1
  have near : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), ‖f p‖ < B :=
    h.norm.tendsto.eventually_lt_const (by dsimp [B]; linarith)
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).eventually_lt_const hr] with s hs small
  intro x hx
  apply le_of_lt
  apply ball
  change dist (s,x) ((0,0) : ℝ × ℝ) < r
  simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonneg (Set.mem_Ioi.mp hs).le,
    abs_of_nonneg hx.1,max_eq_left hx.2] using small

/-- A single bound for the actual, conjugated axial current on the
shrinking segments. The coefficient functions are pulled back from
(t,z)=(s*x,k±(s−x)/2); each sign gives its own application. -/
theorem bounded_dividedCurrent {H Hz : ℝ × ℝ → Block} {q qz : ℝ × ℝ → Column}
    {d dz : ℝ × ℝ → ℝ} (hH : ContinuousAt H (0,0)) (hHz : ContinuousAt Hz (0,0))
    (hq : ContinuousAt q (0,0)) (hqz : ContinuousAt qz (0,0))
    (hd : ContinuousAt d (0,0)) (hdz : ContinuousAt dz (0,0))
    (det : (H (0,0)).det * d (0,0) ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc 0 s,
      ‖scale s⁻¹ * (rodFactor (Hz (s,x)) (qz (s,x)) (dz (s,x)) 1 (s*x) *
        (rodFactor (H (s,x)) (q (s,x)) (d (s,x)) 1 (s*x))⁻¹) * scale s‖ ≤ B := by
  let F := fun p : ℝ × ℝ => rodFactor (H p) (q p) (d p) p.1 p.2
  have nz : (F (0,0)).det ≠ 0 := by
    simpa [F,rodFactor,Matrix.det_fin_three,Matrix.det_fin_two,sub_mul] using det
  have inv : ContinuousAt (Inv.inv : M → M) (F (0,0)) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ nz
  obtain ⟨B,hB,bound⟩ := bounded_segments
    ((factor_continuousAt hHz hqz hdz).mul (inv.comp (factor_continuousAt hH hq hd)))
  refine ⟨B,hB,?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),bound] with s hs hb
  intro x hx
  rw [dividedCurrent s x (ne_of_gt hs)]
  exact hb x hx

/-- The undivided frame solves the transverse characteristic equation with
scalar multiplier +1/2 or −1/2. The conjugated current bound gives precisely
the hypothesis used by the short-segment Grönwall lemma. -/
theorem ShortSegment.of_rawCurrent {f A : ℝ → M} {s B c : ℝ} (hs : s ≠ 0)
    (hc : ‖c‖ ≤ 1) (cont : ContinuousOn f (Icc 0 s))
    (ode : ∀ x ∈ Ico 0 s, HasDerivWithinAt f (c • (A x * f x)) (Ici x) x)
    (bound : ∀ x ∈ Ico 0 s, ‖scale s⁻¹ * A x * scale s‖ ≤ B) :
    ShortSegment (fun x => scaledFrame s (f x)) s B := by
  refine ⟨continuousOn_const.mul cont,fun x => scale s⁻¹ * (c • (A x * f x)),?_⟩
  intro x hx
  refine ⟨(ode x hx).const_mul _,?_⟩
  have fact : scale s⁻¹ * (c • (A x * f x)) =
      c • ((scale s⁻¹ * A x * scale s) * scaledFrame s (f x)) := by
    rw [Matrix.mul_smul,scaledFrame]
    congr 1
    calc
      _ = scale s⁻¹ * A x * (scale s * scale s⁻¹) * f x := by rw [scale_mul_inv s hs]; noncomm_ring
      _ = _ := by noncomm_ring
  change ‖scale s⁻¹ * (c • (A x * f x))‖ ≤ _
  rw [fact]
  calc
    _ ≤ ‖c‖ * ‖(scale s⁻¹ * A x * scale s) * scaledFrame s (f x)‖ := norm_smul_le _ _
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = _ := one_mul _
    _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (bound x hx) (norm_nonneg _))

#print axioms bounded_dividedCurrent

end
end VacuumBlackHoles.GeneralTransfer.RealRodPairing
