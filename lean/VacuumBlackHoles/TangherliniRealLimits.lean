import VacuumBlackHoles.TangherliniRealBulk

/-! One-sided diagonal limits of both independent endpoint factors. The
integer order is the power of ε divided out at a collapsing component. -/
namespace VacuumBlackHoles.PublishedExamples.Tangherlini.RealRoots
noncomputable section
open Filter
open scoped Topology

abbrev along (h : ScalarField) (s : ℝ) := h s s
def AtOrder (F : ℝ → ℝ) (k : ℤ) (a : ℝ) : Prop :=
  Tendsto (fun s => F s/s^k) (𝓝[>] 0) (𝓝 a)

theorem AtOrder.quot {F G : ℝ → ℝ} {k l : ℤ} {a b : ℝ} (hf : AtOrder F k a)
    (hg : AtOrder G l b) (hb : b ≠ 0) : AtOrder (fun s => F s/G s) (k-l) (a/b) := by
  apply (hf.div hg hb).congr'
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with s hs
  change 0 < s at hs
  change (F s/s^k)/(G s/s^l) = (F s/G s)/s^(k-l)
  rw [zpow_sub₀ hs.ne']
  exact div_div_div_comm (F s) (s^k) (G s) (s^l)

theorem AtOrder.neg {F : ℝ → ℝ} {k : ℤ} {a : ℝ} (h : AtOrder F k a) :
    AtOrder (fun s => -F s) k (-a) := by
  unfold AtOrder at h ⊢
  simpa only [neg_div] using Filter.Tendsto.neg h

theorem atOrder_id : AtOrder id 1 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with s hs
  change 0 < s at hs
  simp [hs.ne']

private theorem cont_n (d : ℝ) : Continuous (along (n d)) := by
  unfold along n radius axial
  fun_prop

private theorem cont_p (d : ℝ) : Continuous (along (p d)) := by
  unfold along p radius axial
  fun_prop

private theorem root_diagonal (d : ℝ) : n d 0 0 = (|d|+d)/2 ∧ p d 0 0 = (|d|-d)/2 := by
  simp [n,p,radius,axial,Real.sqrt_sq_eq_abs]

structure NegativeProfile (d : ℝ) : Prop where
  n : AtOrder (along (RealRoots.n d)) 2 (1/(-d))
  p : AtOrder (along (RealRoots.p d)) 0 (-d)
  f : AtOrder (along (RealRoots.f d)) 1 1
  q : AtOrder (along (RealRoots.q d)) 0 (-d)

structure PositiveProfile (d : ℝ) : Prop where
  n : AtOrder (along (RealRoots.n d)) 0 d
  p : AtOrder (along (RealRoots.p d)) 2 (1/d)
  f : AtOrder (along (RealRoots.f d)) 0 d
  q : AtOrder (along (RealRoots.q d)) 1 1

theorem negative_profile {d : ℝ} (hd : d < 0) : NegativeProfile d := by
  have eq := (root_diagonal d).2
  rw [abs_of_neg hd] at eq
  have p0 : Tendsto (along (p d)) (𝓝[>] 0) (𝓝 (-d)) := by
    convert (cont_p d).continuousAt.continuousWithinAt.tendsto using 1
    unfold along
    rw [eq]
    ring_nf
  have e0 : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsq : AtOrder (along (n d)) 2 (1/(-d)) := by
    apply (tendsto_const_nhds.div p0 (neg_ne_zero.mpr hd.ne)).congr'
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with s hs
    change 0 < s at hs
    have h := roots_product d hs.le hs.le
    have hp := (roots_pos d hs hs).2.ne'
    change 1 / p d s s = n d s s / s^(2:ℤ)
    norm_num
    field_simp [hs.ne',hp]
    nlinarith
  refine ⟨hsq,by simpa [AtOrder] using p0,?_,?_⟩
  · have lim := (e0.div p0 (neg_ne_zero.mpr hd.ne)).const_add 1
    apply (show Tendsto (fun s => 1+s/p d s s) _ (𝓝 1) by simpa using lim).congr'
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with s hs
    change 0 < s at hs
    have h := roots_product d hs.le hs.le
    change 1+s/p d s s = (s+n d s s)/s^(1:ℤ)
    field_simp [hs.ne',(roots_pos d hs hs).2.ne']
    linarith
  · simpa [AtOrder,along,q] using e0.add p0

theorem positive_profile {d : ℝ} (hd : 0 < d) : PositiveProfile d := by
  have eq := (root_diagonal d).1
  rw [abs_of_pos hd] at eq
  have n0 : Tendsto (along (n d)) (𝓝[>] 0) (𝓝 d) := by
    convert (cont_n d).continuousAt.continuousWithinAt.tendsto using 1
    unfold along
    rw [eq]
    ring_nf
  have e0 : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨by simpa [AtOrder] using n0,?_,by simpa [AtOrder,along,f] using e0.add n0,?_⟩
  · apply (tendsto_const_nhds.div n0 hd.ne').congr'
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with s hs
    change 0 < s at hs
    have h := roots_product d hs.le hs.le
    change 1/n d s s = p d s s/s^(2:ℤ)
    norm_num
    field_simp [hs.ne',(roots_pos d hs hs).1.ne']
    nlinarith
  · have lim := (e0.div n0 hd.ne').const_add 1
    apply (show Tendsto (fun s => 1+s/n d s s) _ (𝓝 1) by simpa using lim).congr'
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with s hs
    change 0 < s at hs
    have h := roots_product d hs.le hs.le
    change 1+s/n d s s = (s+p d s s)/s^(1:ℤ)
    field_simp [hs.ne',(roots_pos d hs hs).1.ne']
    linarith

end
end VacuumBlackHoles.PublishedExamples.Tangherlini.RealRoots
