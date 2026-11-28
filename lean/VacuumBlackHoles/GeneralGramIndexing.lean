import VacuumBlackHoles.GeneralTransferMixed
import VacuumBlackHoles.GeneralGramSources
import Mathlib.Data.List.GetD

/-! Index the *original* full rod and endpoint lists for the exterior moment.
Positions count ordinary rods from left to right. The local right-side axis
indices are reversed, so that both principal estimates have the same form. -/

namespace VacuumBlackHoles.GeneralGram
noncomputable section
open Matrix SameSide GeneralTransfer
open scoped Matrix BigOperators

namespace Indexed

def rods (d : GeneralTransfer.Data) := d.L :: (d.finite ++ [d.right])
def rodAt (d : GeneralTransfer.Data) (i : ℕ) := (rods d).getD i d.L
def nodeAt (d : GeneralTransfer.Data) (i : ℕ) := d.corners.getD i d.horizonLower

theorem length_junctions (y : ℝ) (a : R) (xs : List R) :
    (junctions y a xs).length=xs.length := by
  induction xs generalizing y a with
  | nil => rfl
  | cons b xs ih => simp [junctions,ih]

theorem left_junctions (y : ℝ) (a : R) (xs : List R) :
    (junctions y a xs).map Corner.left ++ [Chain.lastRod a xs] = a::xs := by
  induction xs generalizing y a with
  | nil => rfl
  | cons b xs ih => simpa only [junctions,List.map_cons,List.cons_append,Chain.lastRod,
      List.cons.injEq,true_and] using ih (y+b.length) b

theorem right_junctions (y : ℝ) (a : R) (xs : List R) :
    (junctions y a xs).map Corner.right=xs := by
  induction xs generalizing y a with
  | nil => rfl
  | cons b xs ih => simp [junctions,ih]

theorem corner_count (d : GeneralTransfer.Data) :
    d.corners.length = d.leftAxes.length+d.rightAxes.length+2 := by
  simp [GeneralTransfer.Data.corners,GeneralTransfer.Data.finite,length_junctions]
  omega

theorem left_node_part (d : GeneralTransfer.Data) (i : ℕ) (hi : i<d.corners.length) :
    (nodeAt d i).left = rodAt d i := by
  let xs := d.finite++[d.right]
  have e : d.corners.map Corner.left ++ [Chain.lastRod d.L xs] = rods d :=
    left_junctions 0 d.L xs
  change (d.corners.getD i d.horizonLower).left=(rods d).getD i d.L
  rw [List.getD_eq_getElem _ _ hi,←e,List.getD_append _ _ _ _ (by simpa using hi),
    List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

theorem right_node_part (d : GeneralTransfer.Data) (i : ℕ) (hi : i<d.corners.length) :
    (nodeAt d i).right = rodAt d (i+1) := by
  have e : d.corners.map Corner.right=d.finite++[d.right] := right_junctions 0 _ _
  change (d.corners.getD i d.horizonLower).right=(d.L::(d.finite++[d.right])).getD (i+1) d.L
  rw [List.getD_eq_getElem _ _ hi,List.getD_cons_succ,←e,
    List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map]

def leftSite (d : GeneralTransfer.Data) (i : Fin (d.leftAxes.length+1)) : ℕ := i
def rightSite (d : GeneralTransfer.Data) (i : Fin (d.rightAxes.length+1)) : ℕ :=
  d.leftAxes.length+d.rightAxes.length+1-i.val

def leftPos (d : GeneralTransfer.Data) : Fin (d.leftAxes.length+2) → ℕ :=
  Fin.cases 0 fun i => i.val

def rightPos (d : GeneralTransfer.Data) : Fin (d.rightAxes.length+2) → ℕ :=
  Fin.cases (d.leftAxes.length+d.rightAxes.length+2) fun i => rightSite d i+1

def localRow {n : ℕ} : Fin (n+2) → Fin 3 := Fin.cases 0 fun _ => 2

theorem leftSite_lt (d : GeneralTransfer.Data) (i : Fin (d.leftAxes.length+1)) :
    leftSite d i<d.corners.length := by rw [corner_count]; simp [leftSite]; omega

theorem rightSite_lt (d : GeneralTransfer.Data) (i : Fin (d.rightAxes.length+1)) :
    rightSite d i<d.corners.length := by rw [corner_count]; unfold rightSite; omega

theorem firstPart_length (d : GeneralTransfer.Data) : d.firstPart.length=d.leftAxes.length :=
  length_junctions _ _ _

theorem leftSite_last (d : GeneralTransfer.Data) :
    leftSite d (Fin.last d.leftAxes.length)=d.firstPart.length := (firstPart_length d).symm

theorem rightSite_last (d : GeneralTransfer.Data) :
    rightSite d (Fin.last d.rightAxes.length)=d.firstPart.length+1 := by
  rw [firstPart_length]; unfold rightSite; simp; omega

theorem node_horizon_lower (d : GeneralTransfer.Data) :
    nodeAt d d.firstPart.length = d.horizonLower := by
  simp [nodeAt,corners_horizon d]

theorem node_horizon_upper (d : GeneralTransfer.Data) :
    nodeAt d (d.firstPart.length+1) = d.horizonUpper := by
  simp [nodeAt,corners_horizon d,afterH_start d]

theorem rodAt_left (d : GeneralTransfer.Data) : rodAt d 0=d.L := rfl

theorem rodAt_right (d : GeneralTransfer.Data) :
    rodAt d (d.leftAxes.length+d.rightAxes.length+2)=d.right := by
  have a : d.leftAxes.length+d.rightAxes.length+2=d.finite.length+1 := by
    simp [GeneralTransfer.Data.finite];omega
  rw [a,rodAt,rods,List.getD_cons_succ,List.getD_append_right _ _ _ _ (le_refl _)]
  simp

/-- The finite list of intervening common-endpoint matrices. -/
def between (d : GeneralTransfer.Data) (a b : ℕ) := (d.corners.drop a).take (b-a)

/-- Projection of the upper physical column at node i onto the native row
at rod j. Its support is exactly the part at or before the given node. -/
def upperCol (d : GeneralTransfer.Data) (i j : ℕ) (row : Fin 3) : ℝ :=
  let c := nodeAt d i
  if j ≤ i then
    ((toEarlier (rodAt d j) c.left (between d j i) c.atY) *ᵥ
      nativeColumn c.left.upper) row
  else 0

/-- Projection of the lower physical column, supported strictly after the node. -/
def lowerCol (d : GeneralTransfer.Data) (i j : ℕ) (row : Fin 3) : ℝ :=
  let c := nodeAt d i
  if i<j then
    ((toLater (rodAt d j) c.right (between d (i+1) j) c.atY) *ᵥ
      nativeColumn c.right.lower) row
  else 0

theorem upper_outside (d : GeneralTransfer.Data) (i j : ℕ) (row : Fin 3) (h : i<j) :
    upperCol d i j row=0 := by simp [upperCol,not_le.mpr h]

theorem lower_outside (d : GeneralTransfer.Data) (i j : ℕ) (row : Fin 3) (h : j ≤ i) :
    lowerCol d i j row=0 := by simp [lowerCol,not_lt.mpr h]

theorem upper_own (d : GeneralTransfer.Data) (h : Signed d) (i : ℕ) (hi : i<d.corners.length) :
    upperCol d i i 2=1 := by
  have hc : nodeAt d i∈d.corners := by
    rw [nodeAt,List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have v := (all_valid d h _ hc).1.2
  simp [upperCol,between,toEarlier,forward,←left_node_part d i hi,v,nativeColumn]

theorem lower_own (d : GeneralTransfer.Data) (h : Signed d) (i : ℕ) (hi : i<d.corners.length) :
    lowerCol d i (i+1) 2=1 := by
  have hc : nodeAt d i∈d.corners := by
    rw [nodeAt,List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have v := (all_valid d h _ hc).2.2
  simp [lowerCol,between,toLater,backward,←right_node_part d i hi,v,nativeColumn]

end Indexed
end
end VacuumBlackHoles.GeneralGram
