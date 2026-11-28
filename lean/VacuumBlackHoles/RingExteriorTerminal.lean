import VacuumBlackHoles.RingExteriorNative
import VacuumBlackHoles.RingAdmissibleData

/-! The last ordinary node contributes a reciprocal residue on the opposite
exterior. Unimodularity fixes the normalization and makes the split bound
strict on every diagram with exterior corners on both sides. -/

namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open Matrix SameSide GeneralTransfer RingExterior PublishedGeometry
open scoped Matrix BigOperators

def lastRightSite (d : GeneralTransfer.Data) := d.leftAxes.length+d.rightAxes.length+1

theorem terminal_mixed_weight (d : GeneralTransfer.Data) (h : Signed d)
    (finite : 0 < d.rightAxes.length) :
    upperWeight d (lastRightSite d) * upperCol d (lastRightSite d) 0 2 =
    (rodAt d (lastRightSite d)).inv 2 2 := by
  let z := lastRightSite d
  let i : Fin (d.rightAxes.length+1) := ⟨1,by omega⟩
  let s : RawSlot d := Sum.inl (axisSlot _)
  let t : RawSlot d := Sum.inr i.succ
  have rod : rightSite d i+1=z := by simp [rightSite,i,z,lastRightSite]
  have posS : position d s = 0 := rfl
  have posT : position d t = z := rod
  have rowS : nativeRow d s = 2 := rfl
  have rowT : nativeRow d t = 2 := rfl
  have count : d.corners.length = z+1 := by rw [corner_count];rfl
  have hz : z < d.corners.length := by omega
  have m := congrArg (fun A : Matrix (RawSlot d) (RawSlot d) ℝ => A s t)
    ((raw_node_sum d).trans (original_poleMoment d h))
  simp only [Matrix.sum_apply] at m
  have support (x : ℕ) (hx : x < z) : rawPole d x s t=0 := by
    simp [rawPole,square_entry,allLower,allUpper,posS,posT,rowS,rowT,
      lower_outside d x 0 2 (Nat.zero_le _),upper_outside d x z 2 hx]
  rw [count,Finset.sum_range_succ,Finset.sum_eq_zero (fun x hx => support x (Finset.mem_range.mp hx)),
    zero_add] at m
  have value : (rodSources d).infinity s t = -(rodAt d z).inv 2 2 := by
    change 1 * (0 * _) - 1 * (1 * (rodAt d (rightSite d i+1)).inv 2 2) +
      1 * (_ * 0) - 1 * (0 * _) = _
    rw [rod];ring
  rw [value] at m
  simp [rawPole,square_entry,allLower,allUpper,posS,posT,rowS,rowT,
    lower_outside d z 0 2 (Nat.zero_le _),upper_own d h z hz] at m
  exact m

theorem last_right_weight_le_sum (d : GeneralTransfer.Data) (h : Signed d)
    (finite : 0 < d.rightAxes.length) :
    ((rodAt d (lastRightSite d)).inv 2 2)^2 / upperWeight d (lastRightSite d) ≤
      farRightAngularWeight d := by
  let i : Fin d.rightAxes.length := ⟨0,finite⟩
  let term (j : Fin d.rightAxes.length) :=
    (rightSide d).fartherWeight j * ((rodSources d).rightAcross j (axisSlot _))^2
  have nonneg (j : Fin d.rightAxes.length) : 0 ≤ term j :=
    mul_nonneg (right_upper_pos d h j).le (sq_nonneg _)
  have le : term i ≤ ∑ j, term j := Finset.single_le_sum
    (f := term) (fun j _ => nonneg j) (Finset.mem_univ i)
  have site : rightSite d i.castSucc = lastRightSite d := by simp [rightSite,i,lastRightSite]
  change upperWeight d (rightSite d i.castSucc) * (upperCol d (rightSite d i.castSucc) 0 2)^2 ≤
    farRightAngularWeight d at le
  rw [site] at le
  have pos := right_upper_pos d h i
  rw [site] at pos
  refine le_trans (le_of_eq ?_) le
  rw [div_eq_iff pos.ne', ← terminal_mixed_weight d h finite]
  ring

private theorem smooth_left_nonzero (d : GeneralTransfer.Data) (lattice : AdmissibleLattice d)
    (finite : 0 < d.leftAxes.length) : (rodSources d).leftOther ≠ 0 := by
  obtain ⟨left,_,labels,_,corners,_⟩ := lattice
  obtain ⟨a,rest,leftEq⟩ := List.exists_cons_of_ne_nil
    (show d.leftAxes ≠ [] by intro e;simp [e] at finite)
  rw [leftEq,List.map_cons] at labels
  cases left with
  | nil => simp at labels
  | cons v chain =>
    have vEq := (List.cons.inj labels).1
    have unit := (List.isChain_cons_cons.mp corners).1
    have nz : v.first ≠ 0 := by
      intro e
      simp [PrimitiveAxis.determinant,leftExterior,e] at unit
    let j : Fin (d.leftAxes.length+1) := ⟨1,by omega⟩
    intro col
    have read := congrFun col j.succ
    change (rodAt d 1).inv 2 1 = 0 at read
    have rod : rodAt d 1=a := by simp [rodAt,rods,Data.finite,leftEq]
    rw [rod] at read
    have val := congrFun vEq 0
    change a.inv 2 1 = (v.first:ℝ) at val
    exact nz (by exact_mod_cast val.symm.trans read)

private theorem smooth_right_unit (d : GeneralTransfer.Data) (lattice : AdmissibleLattice d)
    (finite : 0 < d.rightAxes.length) : ((rodAt d (lastRightSite d)).inv 2 2)^2=1 := by
  obtain ⟨_,right,_,labels,_,corners⟩ := lattice
  obtain ⟨rest,a,rightEq⟩ := (List.eq_nil_or_concat' d.rightAxes).resolve_left
    (show d.rightAxes ≠ [] by intro e;simp [e] at finite)
  rw [rightEq,List.map_append] at labels
  obtain ⟨prev,v,rightList⟩ := (List.eq_nil_or_concat' right).resolve_left
    (by intro e;simp [e] at labels)
  rw [rightList,List.map_append] at labels
  simp only [List.map_cons,List.map_nil] at labels
  have dirs := List.append_inj_right' labels (by simp)
  have vEq : direction a = v.vector := by simpa using dirs
  rw [rightList,List.append_assoc] at corners
  have unit := (List.isChain_append_cons_cons.mp corners).2.1
  change (v.first*0-v.second*1).natAbs=1 at unit
  simp at unit
  have rod : rodAt d (lastRightSite d)=a := by
    unfold lastRightSite rodAt rods
    simp only [rightEq,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
      List.getD_cons_succ,Data.finite,List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
    change ((rest ++ [a]) ++ [d.right]).getD rest.length d.L = a
    simp
  rw [rod]
  have value := congrFun vEq 1
  change a.inv 2 2=(v.second:ℝ) at value
  rw [value]
  rcases Int.natAbs_eq_natAbs_iff.mp (show v.second.natAbs=(1:ℤ).natAbs from unit) with he|he <;>
    norm_num [he]

/-- The reciprocal exterior bound is strict for every physical split diagram,
whether or not its ordinary corners balance. -/
theorem split_terminal_strict (d : GeneralTransfer.Data) (h : Signed d)
    (lattice : AdmissibleLattice d) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length) :
    d.Dplus*d.Hplus*leftRatios d + 1 / upperWeight d (lastRightSite d) < 1 := by
  have le := last_right_weight_le_sum d h right
  rw [smooth_right_unit d lattice right] at le
  linarith only [le,(remote_exterior_bound d h).2 (smooth_left_nonzero d lattice left)]

#print axioms terminal_mixed_weight
#print axioms last_right_weight_le_sum
#print axioms split_terminal_strict
end
end VacuumBlackHoles.GeneralGram.Indexed
