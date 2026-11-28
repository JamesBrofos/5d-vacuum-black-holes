import VacuumBlackHoles.RingHorizonInfinity
import VacuumBlackHoles.GeneralGramBoundary
import VacuumBlackHoles.RingExteriorSpinGram

/-! The spectral moment of the physical horizon-generator row paired with
itself or the left exterior axial row. Both finite chains are unrestricted. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.HorizonRow
noncomputable section
open GeneralTransfer SameSide Matrix Filter Finset GeneralTransfer.HorizonInfinity
open scoped Matrix Topology

def pair (d : GeneralTransfer.Data) (a b i : ℕ) : ℝ :=
  lowerWeight d i*(lowerCol d i a 2*lowerCol d i b 2) -
  upperWeight d i*(upperCol d i a 2*upperCol d i b 2)

theorem sum_pair (d : GeneralTransfer.Data) (h : Signed d) {a b : ℕ} (ab : a≤b)
    {u m n v p q : ℝ}
    (L : LeftFrameLimit (leftRow (beforeAt d a) (rodAt d a) 2) u m n)
    (R' : RightFrameLimit (rightRow (d.corners.drop b) (rodAt d b) 2) v p q) :
    (∑i∈range d.corners.length,pair d a b i)=m*p-n*q := by
  have eq := native_zero_sum d h _ _ _ _ _ 2 2 (full_path d ab) _ (scaled_pair L R')
  change (∑z∈d.nodes,entryResidue d a b 2 2 z)=_ at eq
  rw [nodes_sum_to_range d h] at eq
  exact (sum_congr rfl (fun i hi=>(entry_source d h ab (mem_range.mp hi) 2 2).symm)).trans eq

theorem horizon_paths (d : GeneralTransfer.Data) :
    rodAt d (d.firstPart.length+1)=d.H ∧
    beforeAt d (d.firstPart.length+1)=junctions 0 d.L (d.leftAxes++[d.H]) ∧
    d.corners.drop (d.firstPart.length+1)=junctions d.B d.H (d.rightAxes++[d.right]) := by
  refine ⟨?_,?_,(cut_horizon_lower d).2⟩
  · rw [←right_node_part d _ (Nat.lt_of_succ_lt (horizon_index_lt d)),node_horizon_lower]
    rfl
  · rw [(cut_horizon_upper d).1,Chain.junctions_append]
    rfl

theorem horizon_moments (d : GeneralTransfer.Data) (h : Signed d) :
    let n := d.firstPart.length+1
    (∑i∈range d.corners.length,pair d n n i)=d.w1^2-d.w2^2 ∧
    (∑i∈range d.corners.length,pair d 0 n i)= -d.w2 := by
  let n := d.firstPart.length+1
  obtain ⟨rh,lh,dh⟩ := horizon_paths d
  have Lv : LeftFrameLimit (leftRow (beforeAt d n) (rodAt d n) 2) 1 d.w1 d.w2 := by
    change LeftFrameLimit (leftRow (beforeAt d (d.firstPart.length+1)) _ _) _ _ _
    rw [rh,lh]
    exact valid_left_limit d _ _ (horizon_valid d.charges) (fun a ha=>valid_finite d h a (List.mem_append_left _ ha))
  have Rv : RightFrameLimit (rightRow (d.corners.drop n) (rodAt d n) 2) 1 d.w1 d.w2 := by
    change RightFrameLimit (rightRow (d.corners.drop (d.firstPart.length+1)) _ _) _ _ _
    rw [rh,dh]
    exact valid_right_limit d _ _ _ (horizon_valid d.charges) (fun a ha=>
      valid_finite d h a (List.mem_append_right _ (.tail _ ha)))
  have extL : LeftFrameLimit (leftRow (beforeAt d 0) (rodAt d 0) 2) 0 0 1 := by
    change LeftFrameLimit (leftRow [] d.L 2) 0 0 1
    exact ⟨by simpa using (left_exterior_axis d).time,(left_exterior_axis d).first,(left_exterior_axis d).second⟩
  exact ⟨by simpa only [pow_two] using sum_pair d h (le_refl n) Lv Rv,
    by simpa only [zero_mul,one_mul,zero_sub] using sum_pair d h (Nat.zero_le n) extL Rv⟩

#print axioms horizon_moments
end
end VacuumBlackHoles.GeneralGram.Indexed.HorizonRow
