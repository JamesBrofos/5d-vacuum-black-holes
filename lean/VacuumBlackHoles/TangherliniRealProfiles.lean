import VacuumBlackHoles.TangherliniRealLimits

/-! Explicit leading coefficients on the two axis rods and the horizon. All
nine scalar entries are computed from the signed real roots. -/
namespace VacuumBlackHoles.PublishedExamples.Tangherlini.RealBulk
noncomputable section
open Matrix SameSide GeneralTransfer RealBZConservation RealRoots Filter
open scoped Matrix Topology Matrix.Norms.Operator

/-- Physical-slot powers; exactly one is 1 at an open rod. -/
structure Orders where
  t : ℤ
  a : ℤ
  b : ℤ

def weights (k : Orders) (s : ℝ) := diagonal ((s^k.t)⁻¹) ((s^k.a)⁻¹) ((s^k.b)⁻¹)

structure Leading (y : ℝ) (k : Orders) (G L R : Fin 3 → ℝ) : Prop where
  g₀ : AtOrder (fun s => -n (y-1) s s/n y s s) (k.t+k.t) (G 0)
  g₁ : AtOrder (along (p (y-1))) (k.a+k.a) (G 1)
  g₂ : AtOrder (along (n y)) (k.b+k.b) (G 2)
  l₀ : AtOrder (fun s => -f (y-1) s s/f y s s) k.t (L 0)
  l₁ : AtOrder (fun s => -s/f (y-1) s s) k.a (L 1)
  l₂ : AtOrder (along (f y)) k.b (L 2)
  r₀ : AtOrder (fun s => -q y s s/q (y-1) s s) k.t (R 0)
  r₁ : AtOrder (fun s => -q (y-1) s s) k.a (R 1)
  r₂ : AtOrder (fun s => -s/q y s s) k.b (R 2)

abbrev leftOrder : Orders := ⟨0,0,1⟩
abbrev midOrder : Orders := ⟨1,0,0⟩
abbrev rightOrder : Orders := ⟨0,1,0⟩

private theorem assignOrder {F : ℝ → ℝ} {k l : ℤ} {a b : ℝ}
    (h : AtOrder F k a) (degree : k=l) (coefficient : a=b) : AtOrder F l b := by
  rwa [← degree,← coefficient]

theorem left_leading {y : ℝ} (hy : y < 0) :
    Leading y leftOrder ![y/(1-y),1-y,-1/y] ![-1,-1,1] ![y/(1-y),y-1,1/y] := by
  have a := negative_profile hy
  have b := negative_profile (show y-1<0 by linarith)
  have h0 := hy.ne
  constructor
  · apply assignOrder (b.n.neg.quot a.n (div_ne_zero one_ne_zero (neg_ne_zero.mpr h0))) (by decide)
    change -(1 / -(y-1))/(1/(-y)) = y/(1-y)
    rw [show -(y-1) = 1-y by ring]
    simp [div_eq_mul_inv,mul_comm]
  · exact assignOrder (b.p) (by decide) (by dsimp; ring)
  · exact assignOrder (a.n) (by decide) (by dsimp; ring)
  · exact assignOrder (b.f.neg.quot a.f one_ne_zero) (by decide) (by norm_num)
  · exact assignOrder (atOrder_id.neg.quot b.f one_ne_zero) (by decide) (by norm_num)
  · exact a.f
  · exact assignOrder (a.q.neg.quot b.q (by linarith)) (by decide) (by dsimp; ring)
  · exact assignOrder (b.q.neg) (by decide) (by dsimp; ring)
  · exact assignOrder (atOrder_id.neg.quot a.q (by linarith)) (by decide) (by dsimp; ring)

theorem middle_leading {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    Leading y midOrder ![-1/(y*(1-y)),1-y,y] ![-1/y,-1,y] ![1/(y-1),y-1,-1] := by
  have a := positive_profile h0
  have b := negative_profile (show y-1<0 by linarith)
  constructor
  · apply assignOrder (b.n.neg.quot a.n h0.ne') (by decide)
    change -(1 / -(y-1))/y = -1/(y*(1-y))
    rw [show -(y-1) = 1-y by ring]
    simp [div_eq_mul_inv]
  · exact assignOrder (b.p) (by decide) (by dsimp; ring)
  · exact a.n
  · exact assignOrder (b.f.neg.quot a.f h0.ne') (by decide) (by norm_num)
  · exact assignOrder (atOrder_id.neg.quot b.f one_ne_zero) (by decide) (by norm_num)
  · exact a.f
  · apply assignOrder (a.q.neg.quot b.q (by linarith)) (by decide)
    exact neg_div_neg_eq 1 (y-1)
  · exact assignOrder (b.q.neg) (by decide) (by dsimp; ring)
  · exact assignOrder (atOrder_id.neg.quot a.q one_ne_zero) (by decide) (by norm_num)

theorem right_leading {y : ℝ} (hy : 1 < y) :
    Leading y rightOrder ![(1-y)/y,1/(y-1),y] ![(1-y)/y,1/(1-y),y] ![-1,-1,-1] := by
  have h0 : 0 < y := by linarith
  have h1 : 0 < y-1 := by linarith
  have a := positive_profile h0
  have b := positive_profile h1
  constructor
  · exact assignOrder (b.n.neg.quot a.n h0.ne') (by decide) (by dsimp; ring)
  · exact b.p
  · exact a.n
  · exact assignOrder (b.f.neg.quot a.f h0.ne') (by decide) (by dsimp; ring)
  · apply assignOrder (atOrder_id.neg.quot b.f h1.ne') (by decide)
    change -1/(y-1) = 1/(1-y)
    rw [show 1-y = -(y-1) by ring,div_neg_eq_neg_div']
  · exact a.f
  · exact assignOrder (a.q.neg.quot b.q one_ne_zero) (by decide) (by norm_num)
  · exact b.q.neg
  · exact assignOrder (atOrder_id.neg.quot a.q one_ne_zero) (by decide) (by norm_num)

private theorem diag_tendsto {a b c : ℝ → ℝ} {F : Filter ℝ} {x y z : ℝ}
    (ha : Tendsto a F (𝓝 x)) (hb : Tendsto b F (𝓝 y)) (hc : Tendsto c F (𝓝 z)) :
    Tendsto (fun s => diagonal (a s) (b s) (c s)) F (𝓝 (diagonal x y z)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j <;> first | exact ha | exact hb | exact hc | exact tendsto_const_nhds

abbrev diagVec (a : Fin 3 → ℝ) := diagonal (a 0) (a 1) (a 2)

/-- In the physical basis the collapsing coordinate can be any of the three
diagonal entries. Both frames are scaled on the left and the Gram on both sides. -/
theorem Leading.limits {y : ℝ} {k : Orders} {G L R : Fin 3 → ℝ} (h : Leading y k G L R) :
    Tendsto (fun s => weights k s * g y s s * weights k s) (𝓝[>] 0) (𝓝 (diagVec G)) ∧
    Tendsto (fun s => weights k s * U y s s) (𝓝[>] 0) (𝓝 (diagVec L)) ∧
    Tendsto (fun s => weights k s * V y s s) (𝓝[>] 0) (𝓝 (diagVec R)) := by
  refine ⟨(diag_tendsto h.g₀ h.g₁ h.g₂).congr' ?_,(diag_tendsto h.l₀ h.l₁ h.l₂).congr' ?_,
    (diag_tendsto h.r₀ h.r₁ h.r₂).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with s hs
    change 0 < s at hs
    rw [metric_entries y hs hs]
    simp only [weights,diagonal_mul,zpow_add₀ hs.ne',div_eq_mul_inv,_root_.mul_inv_rev,along]
    congr 1 <;> ring
  · filter_upwards with s
    rw [plus_entries]
    simp only [weights,diagonal_mul,div_eq_mul_inv,along]
    congr 1 <;> ring
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with s hs
    change 0 < s at hs
    rw [minus_entries y hs.ne']
    simp only [weights,diagonal_mul,div_eq_mul_inv]
    congr 1 <;> ring

end
end VacuumBlackHoles.PublishedExamples.Tangherlini.RealBulk
