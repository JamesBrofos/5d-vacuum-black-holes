import VacuumBlackHoles.FiveRodDoubleLimit

/-! A signed positive-length sequence attaining the static Myers–Perry double deletion. -/
namespace VacuumBlackHoles.FiveRod.DoubleCollapse
noncomputable section
open Filter Matrix CornerSpatial
open scoped Topology Matrix

private def static (d e : ℝ) : Data := ⟨⟨d,0,-(d/2),0,0,0,0⟩,e,0,0⟩

local macro "static_matrices" : tactic =>
  `(tactic| (norm_num [static, spectralNumerator, numerator, adapt, product, cleared, adj, block,
    FourRod.adjBlock, FourRod.block, FourRod.adjCore, FourRod.core, basisInv, FourRod.basis,
    FourRod.basisInv, FourRod.infinityMatrix, lower, upper, leftPotential, rightPotential,
    frame, winding, endpoint, Data.h, lamH] <;>
    try simp [Matrix.vecMul_apply_eq_sum, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three]))

set_option maxHeartbeats 3000000 in
private theorem static_symmetry (d e : ℝ) (hd : d^2+d-2*e^2=0) : SymmetricData 2 (static d e) := by
  intro y hy
  rw [spectral_fraction _ _ hy]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  have he : e^2=(d^2+d)/2 := by linarith only [hd]
  fin_cases i <;> fin_cases j <;> first | rfl | (static_matrices <;> ring_nf <;> rw [he] <;> ring)

private theorem static_signed (d e : ℝ) (hd : 0<d) (he : 0<e) (rel : d^2+d-2*e^2=0) :
    SignedCorners 2 (static d e) := by
  have de : other (static d e) .DE (endpoint (static d e) .DE) = -(d*e*(1+d)) := by
    simp [other,endpoint,static,Data.h,lamH];ring
  have er : other (static d e) .ER (endpoint (static d e) .ER) = e*(d+e)*(1+d+e) := by
    simp [other,endpoint,static,Data.h,lamH];ring
  obtain ⟨a,b,_,_⟩ := inner_entries 2 (static d e)
  obtain ⟨c,f,_,_⟩ := outer_entries 2 (static d e)
  unfold top at a b c f
  have vals :
      residue 2 (static d e) .D .DE = -e/d ∧ residue 2 (static d e) .E .DE = (d+1)/(4*e) ∧
      residue 2 (static d e) .E .ER = -(d+2*e)*(d+2*e+1)/(4*e*(d+e)) ∧
      residue 2 (static d e) .R .ER = e/(2*(d+e)) := by
    simp only [residue,entry,de,er,a,b,c,f]
    refine ⟨?_,?_,?_,?_⟩ <;> norm_num [bilinear,pr,qr,lambda,nu,sigma,H1,timeTerm,
      D,E,Y,Z,X,S,static,Data.h,lamH] <;> field_simp <;> ring
  obtain ⟨r1,r2,r3,r4⟩ := vals
  refine ⟨by norm_num [static,Data.h,lamH],hd,he,static_symmetry d e rel,?_,?_,?_,?_⟩
  · rw [r1]; exact div_neg_of_neg_of_pos (neg_neg_of_pos he) hd
  · rw [r2]; positivity
  · rw [r3]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by positivity)
  · rw [r4]; positivity

theorem static_double_witness :
    ∃ p : ℕ → Data, FiniteParameterLimit p (myersPerry 0 0) ∧
      (∀ i, SignedCorners 2 (p i)) ∧
      Tendsto (fun i => cornerRelative (residue 2 (p i) .E .ER) (residue 2 (p i) .R .ER)) atTop (𝓝 1) := by
  let t := fun i : ℕ => 1/((i:ℝ)+1)
  let e := fun i => t i/(2-(t i)^2)
  let d := fun i => t i*e i
  let p := fun i => static (d i) (e i)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto e atTop (𝓝 0) := by
    have q : Tendsto e atTop (𝓝 ((0:ℝ)/(2-0^2))) := ht.div ((tendsto_const_nhds (x := (2:ℝ))).sub (ht.pow 2)) (by norm_num)
    simpa only [zero_div] using q
  have hd : Tendsto d atTop (𝓝 0) := by simpa only [mul_zero] using ht.mul he
  have F : FiniteParameterLimit p (myersPerry 0 0) := by
    have f : Tendsto (fun i => -(d i/2)) atTop (𝓝 (-(0/2))) := (hd.div_const 2).neg
    refine ⟨hd,he,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (solve | simp [p,static,myersPerry]) | (simpa [p,static,myersPerry] using f)
  have T (i : ℕ) : SignedCorners 2 (p i) := by
    have hp : 0<t i := by unfold t;positivity
    have ht1 : t i≤1 := by unfold t; rw [div_le_one (by positivity)];linarith [Nat.cast_nonneg (α := ℝ) i]
    have pos : 0<2-(t i)^2 := by nlinarith [sq_le_sq' (by linarith [hp] : -1≤t i) ht1]
    have ep : 0<e i := div_pos hp pos
    apply static_signed _ _ (mul_pos hp ep) ep
    unfold e
    field_simp [pos.ne'];ring
  exact ⟨p,F,T,(double_collapse_outer_gap 0 0 2 (by norm_num) (by norm_num) F T).2.1⟩

#print axioms static_double_witness
end
end VacuumBlackHoles.FiveRod.DoubleCollapse
