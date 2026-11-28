import VacuumBlackHoles.GeneralGramPaths
import VacuumBlackHoles.GeneralTransferInfinity

/-! Both physical infinity asymptotics at any axial rod, including the
two semi-infinite axes. The horizon may occur anywhere in either exterior
partial product. -/
namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open Matrix SameSide GeneralTransfer

private theorem junctions_take (z : ℝ) (a : R) (xs : List R) (i : ℕ) :
    (junctions z a xs).take i=junctions z a (xs.take i) := by
  induction xs generalizing z a i with
  | nil => simp [junctions]
  | cons b xs ih => cases i <;> simp [junctions,ih]

private theorem junctions_drop (z : ℝ) (a : R) (xs : List R) (i : ℕ) :
    (junctions z a xs).drop i= junctions (Chain.lastY z (xs.take i))
      (Chain.lastRod a (xs.take i)) (xs.drop i) := by
  induction xs generalizing z a i with
  | nil => simp [junctions,Chain.lastY,Chain.lastRod]
  | cons b xs ih => cases i <;> simp [junctions,Chain.lastY,Chain.lastRod,ih]

private theorem last_take (a : R) (xs : List R) {i : ℕ} (hi : i≤xs.length) :
    Chain.lastRod a (xs.take i)=(a::xs).getD i a := by
  cases i with
  | zero => rfl
  | succ i =>
    have hx : i<xs.length := hi
    rw [←List.take_concat_get hx,List.concat_eq_append,Chain.lastRod_append]
    rw [List.getD_cons_succ,List.getD_eq_getElem _ _ hx]
    rfl

theorem finite_count (d : GeneralTransfer.Data) :
    d.corners.length=d.finite.length+1 := by
  simp [GeneralTransfer.Data.corners,length_junctions]

theorem rodAt_end (d : GeneralTransfer.Data) : rodAt d d.corners.length=d.right := by
  rw [corner_count,rodAt_right]

theorem axial_left_limit (d : GeneralTransfer.Data) (h : Signed d) {p : ℕ}
    (hp : p≤d.corners.length) (ax : Axial (rodAt d p).toFrame) :
    LeftLimit (leftRow (beforeAt d p) (rodAt d p) 2) ((rodAt d p).inv 2 1) ((rodAt d p).inv 2 2) := by
  cases p with
  | zero => exact left_exterior_axis d
  | succ i =>
    let xs := d.finite++[d.right]
    have hx : i<xs.length := by simpa [xs,finite_count] using hp
    have hi : i≤d.finite.length := by simpa [xs] using hx
    have rod : rodAt d (i+1)=xs[i] := by
      change (d.L::xs).getD (i+1) d.L=_
      rw [List.getD_cons_succ,List.getD_eq_getElem _ _ hx]
    have eq : beforeAt d (i+1)=
        junctions 0 d.L (d.finite.take i++[rodAt d (i+1)]) := by
      change (junctions 0 d.L xs).take (i+1)=_
      rw [junctions_take,←List.take_concat_get hx,List.concat_eq_append,rod]
      change junctions 0 d.L (((d.finite++[d.right]).take i)++[xs[i]])=_
      rw [List.take_append_of_le_length hi]
    rw [eq]
    exact left_axis_limit d _ _ ax (fun b hb => valid_finite d h b (List.mem_of_mem_take hb))

theorem axial_right_limit (d : GeneralTransfer.Data) (h : Signed d) {p : ℕ}
    (hp : p≤d.corners.length) (ax : Axial (rodAt d p).toFrame) :
    RightLimit (rightRow (d.corners.drop p) (rodAt d p) 2) ((rodAt d p).inv 2 1) ((rodAt d p).inv 2 2) := by
  rcases lt_or_eq_of_le hp with lt|rfl
  · let xs := d.finite++[d.right]
    have hi : p≤d.finite.length := by simpa [finite_count] using lt
    have hx : p≤xs.length := by simp [xs];omega
    have endRod : Chain.lastRod d.L (xs.take p)=rodAt d p := last_take d.L xs hx
    have eq : d.corners.drop p=junctions (Chain.lastY 0 (xs.take p)) (rodAt d p)
        (d.finite.drop p++[d.right]) := by
      change (junctions 0 d.L xs).drop p=_
      rw [junctions_drop,endRod]
      change junctions _ _ ((d.finite++[d.right]).drop p)=_
      rw [List.drop_append_of_le_length hi]
    rw [eq]
    exact right_axis_limit d _ _ _ ax (fun b hb => valid_finite d h b (List.mem_of_mem_drop hb))
  · rw [rodAt_end,List.drop_eq_nil_of_le (le_refl _)]
    exact right_exterior_axis d

end
end VacuumBlackHoles.GeneralGram.Indexed
