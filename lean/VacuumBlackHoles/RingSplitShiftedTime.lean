import VacuumBlackHoles.RingProjectedHorizonSpin
import VacuumBlackHoles.RingExteriorDualPairings

/-! The shifted exterior time has a removable pole at the first junction.
The signed expansion here includes every distant angular pole. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
noncomputable section
open Matrix SameSide GeneralTransfer ExteriorDual HorizonRow Spin Finset Filter
open scoped Matrix Topology

def shiftedTime (d : GeneralTransfer.Data) (y : ℝ) :=
  leftForm d y 0 0-2*d.L.upper.1*leftForm d y 0 2+d.L.upper.1^2*leftForm d y 2 2
def shiftedMixed (d : GeneralTransfer.Data) (y : ℝ) :=
  leftForm d y 0 2-d.L.upper.1*leftForm d y 2 2
def shiftedComponent (d : GeneralTransfer.Data) (i : ℕ) :=
  upperCol d i 0 0-d.L.upper.1*upperCol d i 0 2
def timeSquare (d : GeneralTransfer.Data) (i : ℕ) :=
  upperWeight d i*(shiftedComponent d i)^2
def mixedProduct (d : GeneralTransfer.Data) (i : ℕ) :=
  upperWeight d i*shiftedComponent d i*upperCol d i 0 2

theorem initial_shift (d : GeneralTransfer.Data) (h : Signed d) :
    upperCol d 0 0 0=d.L.upper.1 ∧ upperCol d 0 0 2=1 ∧ shiftedComponent d 0=0 :=by
  have top : 0<d.corners.length:=by rw [corner_count];omega
  have c:=upper_own_vector d h 0 top
  rw [left_node_part d 0 top,rodAt_left] at c
  simp [shiftedComponent,c,nativeColumn]

private theorem left_partial (d : GeneralTransfer.Data) (h : Signed d) (i j : Fin 3) (c : ℝ)
    (lim : Tendsto (fun y=>leftForm d y i j) atTop (𝓝 c)) {y : ℝ} (hy : y∉d.nodes) :
    leftForm d y i j=c-∑k∈range d.corners.length,
        (upperWeight d k*(upperCol d k 0 i*upperCol d k 0 j))/(y-(nodeAt d k).atY) := by
  let f:=entryNumerator d 0 0 i j
  have form (z : ℝ) (hz : z∉d.nodes) : fraction d.nodes f z=leftForm d z i j:=by
    have eq:=outside_mixed d h _ _ _ (rodAt d 0) (rodAt d 0) i j (full_path d (le_refl 0)) hz
    simpa [f,entryNumerator,beforeAt,between,rodAt_left,leftForm] using eq
  have tail:=partial_of_constant d.nodes f c (lim.congr' ((eventually_outside d.nodes).mono fun z hz=>(form z hz).symm)) hy
  rw [form y hy,nodes_sum_to_range d h] at tail
  rw [tail,sub_eq_add_neg,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro k hk
  change entryResidue d 0 0 i j (nodeAt d k).atY/_=_
  rw [entry_source d h (le_refl 0) (mem_range.mp hk) i j,lower_outside d k 0 i (Nat.zero_le _)]
  ring

theorem shifted_expansions (d : GeneralTransfer.Data) (h : Signed d) {y : ℝ} (hy : y∉d.nodes) :
    shiftedTime d y=1-∑i∈range d.corners.length,timeSquare d i/(y-(nodeAt d i).atY) ∧
    shiftedMixed d y= -(∑i∈range d.corners.length,mixedProduct d i/(y-(nodeAt d i).atY)) :=by
  have frame : Axial d.L.toFrame:=by constructor <;> simp [GeneralTransfer.Data.L,leftRod,upperTimeZero,lowerTimeZero,spatialDet]
  have rv:=axial_right_limit d h (p:=0) (Nat.zero_le _) (show Axial (rodAt d 0).toFrame from frame)
  simp only [List.drop_zero,rodAt_left] at rv
  have m:=left_time_axial_scaled d d.corners d.L 2 _ _ rv
  have b:=axial_scaled [] d.corners d.L d.L 2 2 _ _ _ _ (left_exterior_axis d) rv
  have ts : Tendsto (fun y=>leftForm d y 0 0) atTop (𝓝 1):=by
    simpa [leftForm] using (unscale _ _ (exterior_time_scaled d h).1).add (tendsto_const_nhds (x:=(1:ℝ)))
  have M:=left_partial d h 0 2 0 (unscale _ _ m) hy
  have A:=left_partial d h 2 2 0 (unscale _ _ b) hy
  have T:=left_partial d h 0 0 1 ts hy
  simp only [shiftedTime,shiftedMixed,T,M,A,zero_sub,mul_neg,sub_neg_eq_add]
  constructor
  · have combine : (∑i∈range d.corners.length,timeSquare d i/(y-(nodeAt d i).atY))=
        (∑i∈range d.corners.length,upperWeight d i*(upperCol d i 0 0*upperCol d i 0 0)/(y-(nodeAt d i).atY))-
        2*d.L.upper.1*(∑i∈range d.corners.length,upperWeight d i*(upperCol d i 0 0*upperCol d i 0 2)/(y-(nodeAt d i).atY))+
        d.L.upper.1^2*(∑i∈range d.corners.length,upperWeight d i*(upperCol d i 0 2*upperCol d i 0 2)/(y-(nodeAt d i).atY)):=by
      simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
      exact sum_congr rfl fun i _=>by unfold timeSquare shiftedComponent;ring
    rw [combine];ring
  · rw [mul_sum,←sum_neg_distrib,←sum_add_distrib,←sum_neg_distrib]
    exact sum_congr rfl fun i _=>by unfold mixedProduct shiftedComponent;ring

def firstValue (d : GeneralTransfer.Data) (f : ℕ→ℝ) (c : ℝ) :=
  c+∑i∈(range d.corners.length).erase 0,f i/(nodeAt d i).atY

theorem removable (d : GeneralTransfer.Data) (h : Signed d) (f : ℕ→ℝ) (F : ℝ→ℝ) (c : ℝ)
    (z : f 0=0) (expansion : ∀y∉d.nodes,F y=c-∑i∈range d.corners.length,f i/(y-(nodeAt d i).atY)) :
    Tendsto F (𝓝[≠] (0:ℝ)) (𝓝 (firstValue d f c)) :=by
  let S:=(range d.corners.length).erase 0
  have top : 0<d.corners.length:=by rw [corner_count];omega
  have nz (i : ℕ) (hi : i∈S) : (nodeAt d i).atY≠0:=by
    rw [←(outer_positions d).1]
    exact strictly_ordered d h (mem_range.mp (mem_of_mem_erase hi)) top (ne_of_mem_erase hi)
  have lim : Tendsto (fun y : ℝ=>∑i∈S,f i/(y-(nodeAt d i).atY)) (𝓝[≠] 0)
      (𝓝 (∑i∈S,f i/(0-(nodeAt d i).atY))):=by
    apply tendsto_finsetSum
    intro i hi
    exact tendsto_const_nhds.div (continuousWithinAt_id.tendsto.sub_const _) (by simpa using nz i hi)
  have value:= (tendsto_const_nhds (x:=c)).sub lim
  simp only [zero_sub,div_neg,sum_neg_distrib,sub_neg_eq_add] at value
  apply value.congr'
  filter_upwards [eventually_away_poles d.nodes 0] with y hy
  rw [expansion y hy,←add_sum_erase _ _ (mem_range.mpr top),z,zero_div,zero_add]

theorem shifted_limits (d : GeneralTransfer.Data) (h : Signed d) :
    Tendsto (shiftedTime d) (𝓝[≠] 0) (𝓝 (firstValue d (timeSquare d) 1)) ∧
    Tendsto (shiftedMixed d) (𝓝[≠] 0) (𝓝 (firstValue d (mixedProduct d) 0)):=by
  have z:=(initial_shift d h).2.2
  exact ⟨removable d h _ _ _ (by simp [timeSquare,z]) (fun _ hy=>(shifted_expansions d h hy).1),
    removable d h _ _ _ (by simp [mixedProduct,z]) (fun _ hy=>by simpa using (shifted_expansions d h hy).2)⟩

#print axioms shifted_limits
end
end VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
