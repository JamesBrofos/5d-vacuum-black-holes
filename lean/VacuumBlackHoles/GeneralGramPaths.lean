import VacuumBlackHoles.GeneralGramRodNodes

/-! Subpaths of the list of original common-endpoint matrices. -/
namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open SameSide GeneralTransfer

theorem before_between (d : GeneralTransfer.Data) {a b : ℕ} (ab : a≤b) :
    beforeAt d a ++ between d a b = beforeAt d b := by
  unfold beforeAt between
  rw [←List.take_add,Nat.add_sub_of_le ab]

theorem between_drop (d : GeneralTransfer.Data) {a b : ℕ} (ab : a≤b) :
    between d a b ++ d.corners.drop b = d.corners.drop a := by
  simpa only [between,Nat.add_sub_of_le ab] using List.drop_take_append_drop d.corners a (b-a)

theorem between_join (d : GeneralTransfer.Data) {a b c : ℕ} (ab : a≤b) (bc : b≤c) :
    between d a b ++ between d b c = between d a c := by
  unfold between
  have eq : d.corners.drop b=(d.corners.drop a).drop (b-a) := by
    rw [List.drop_drop,Nat.add_sub_of_le ab]
  rw [eq,←List.take_add,show (b-a)+(c-b)=c-a by omega]

theorem drop_node (d : GeneralTransfer.Data) {i : ℕ} (hi : i<d.corners.length) :
    d.corners.drop i=nodeAt d i::afterAt d i := by
  rw [nodeAt,List.getD_eq_getElem _ _ hi]
  exact List.drop_eq_getElem_cons hi

theorem between_single (d : GeneralTransfer.Data) {i : ℕ} (hi : i<d.corners.length) :
    between d i (i+1)=[nodeAt d i] := by simp [between,drop_node d hi]

theorem inside_between (d : GeneralTransfer.Data) {a b i : ℕ}
    (ai : a ≤ i) (ib : i<b) (hi : i<d.corners.length) :
    between d a b=between d a i ++ (nodeAt d i :: between d (i+1) b) := by
  rw [←between_join d ai (Nat.le_of_lt ib),←between_join d (Nat.le_succ i) ib,
    between_single d hi,List.singleton_append]

theorem node_prefix (d : GeneralTransfer.Data) {a i : ℕ}
    (ia : i<a) (hi : i<d.corners.length) :
    beforeAt d i ++ nodeAt d i::between d (i+1) a=beforeAt d a := by
  rw [←before_between d (Nat.le_of_lt ia),inside_between d (Nat.le_refl i) ia hi]
  simp [between]

theorem node_suffix (d : GeneralTransfer.Data) {a i : ℕ}
    (ai : a ≤ i) (hi : i<d.corners.length) :
    between d a i ++ nodeAt d i::afterAt d i=d.corners.drop a := by
  rw [←drop_node d hi,between_drop d ai]

theorem full_path (d : GeneralTransfer.Data) {a b : ℕ} (ab : a≤b) :
    d.corners=beforeAt d a ++ between d a b ++ d.corners.drop b := by
  rw [before_between d ab,beforeAt,List.take_append_drop]

end
end VacuumBlackHoles.GeneralGram.Indexed
