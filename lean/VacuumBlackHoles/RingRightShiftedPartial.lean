import VacuumBlackHoles.RingExteriorDualPairings

/-! The partial fractions of the shifted right exterior spatial row on
the original nodes. The residue at each node is its actual signed square. -/
namespace VacuumBlackHoles.GeneralTransfer.ExteriorDual
noncomputable section
open Matrix SameSide GeneralGram.Indexed Finset Filter
open scoped Matrix Topology

def shiftedRight (d : GeneralTransfer.Data) (y : ℝ) :=
  rightForm d y 2 2+2*d.w1*rightForm d y 0 2+d.w1^2*rightForm d y 0 0

def shiftedWeight (d : GeneralTransfer.Data) (i : ℕ) :=
  lowerWeight d i*(lowerCol d i d.corners.length 2+d.w1*lowerCol d i d.corners.length 0)^2

theorem right_symmetric (d : GeneralTransfer.Data) (h : Signed d) (y : ℝ) : (rightForm d y).IsSymm := by
  rw [rightForm,mixed_diagonal]
  exact (numerator_symmetric _ _ _ _ (all_valid d h) (by simpa [GeneralTransfer.Data.spectral] using h.symmetry)).smul _

private theorem right_partial (d : GeneralTransfer.Data) (h : Signed d) (i j : Fin 3) (c : ℝ)
    (lim : Tendsto (fun y=>rightForm d y i j) atTop (𝓝 c)) {y : ℝ} (hy : y∉d.nodes) :
    rightForm d y i j=c+ ∑k∈range d.corners.length,
        (lowerWeight d k*(lowerCol d k d.corners.length i*lowerCol d k d.corners.length j))/(y-(nodeAt d k).atY) := by
  let n := d.corners.length
  let f := entryNumerator d n n i j
  have form (z : ℝ) (hz : z∉d.nodes) : fraction d.nodes f z=rightForm d z i j := by
    have eq := outside_mixed d h _ _ _ (rodAt d n) (rodAt d n) i j (full_path d (le_refl n)) hz
    simpa [f,entryNumerator,beforeAt,n,between,rodAt_end,rightForm] using eq
  have tail := partial_of_constant d.nodes f c (lim.congr' ((eventually_outside d.nodes).mono fun z hz=>(form z hz).symm)) hy
  rw [form y hy,nodes_sum_to_range d h] at tail
  rw [tail]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hi := mem_range.mp hk
  change entryResidue d n n i j (nodeAt d k).atY/_=_
  rw [entry_source d h (le_refl n) hi i j,upper_outside d k n i hi,zero_mul,mul_zero,sub_zero]

theorem shifted_partial (d : GeneralTransfer.Data) (h : Signed d) {y : ℝ} (hy : y∉d.nodes) :
    shiftedRight d y=d.w1^2+∑i∈range d.corners.length,shiftedWeight d i/(y-(nodeAt d i).atY) := by
  have frame := SameSide.right_axial (⟨0,0,0,0,[]⟩ : SameSide.Data ℝ)
  have lv := axial_left_limit d h (p:=d.corners.length) (le_refl _) (rodAt_end d ▸ frame)
  simp only [beforeAt,List.take_length,rodAt_end] at lv
  have m := right_time_axial_scaled d d.corners d.right 2 _ _ lv
  have b := axial_scaled d.corners [] d.right d.right 2 2 _ _ _ _ lv (right_exterior_axis d)
  have bs : Tendsto (fun y=>rightForm d y 2 2) atTop (𝓝 0) := unscale _ _ b
  have ms : Tendsto (fun y=>rightForm d y 0 2) atTop (𝓝 0) :=
    (unscale _ _ m).congr (fun y=>congrFun (congrFun (right_symmetric d h y).eq 0) 2)
  have ts : Tendsto (fun y=>rightForm d y 0 0) atTop (𝓝 1) := by
    simpa [rightForm] using (unscale _ _ (exterior_time_scaled d h).2).add (tendsto_const_nhds (x:=(1:ℝ)))
  rw [shiftedRight,right_partial d h _ _ 0 bs hy,right_partial d h _ _ 0 ms hy,right_partial d h _ _ 1 ts hy]
  simp only [zero_add,mul_add,mul_one,mul_sum]
  rw [show ∀ A B x C : ℝ,A+B+(x+C)=x+(A+B+C) by intros;ring,←sum_add_distrib,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold shiftedWeight
  ring

#print axioms shifted_partial

end
end VacuumBlackHoles.GeneralTransfer.ExteriorDual
