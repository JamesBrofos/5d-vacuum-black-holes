import VacuumBlackHoles.GeneralGramPaths
import VacuumBlackHoles.GeneralGramRodSum

/-! Exact coefficients of every original mixed native row pair at all
physical nodes. The ordered pair can meet a node on the left of both rows,
on their right, or between them. -/
namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open Matrix SameSide GeneralTransfer Finset
open scoped Matrix BigOperators

/-- The scalar numerator for native components at ordered rod positions. -/
def entryNumerator (d : GeneralTransfer.Data) (a b : ℕ) (i j : Fin 3) :=
  padded (beforeAt d a) (between d a b) (d.corners.drop b) (rodAt d a) (rodAt d b) i j

def entryResidue (d : GeneralTransfer.Data) (a b : ℕ) (i j : Fin 3) (z : ℝ) :=
  nodeResidue d.nodes (fun y => (entryNumerator d a b i j).eval y) z

theorem entry_source (d : GeneralTransfer.Data) (h : Signed d) {a b x : ℕ}
    (ab : a≤b) (hx : x<d.corners.length) (i j : Fin 3) :
    entryResidue d a b i j (nodeAt d x).atY =
      lowerWeight d x*(lowerCol d x a i*lowerCol d x b j) -
      upperWeight d x*(upperCol d x a i*upperCol d x b j) := by
  unfold entryResidue entryNumerator
  by_cases bx : b≤x
  · have ax := ab.trans bx
    have suf := node_suffix d bx hx
    have src := upper_source d h (beforeAt d a) (between d a b) (between d b x)
      (nodeAt d x) (afterAt d x) (rodAt d a) (rodAt d b) i j
      (by rw [suf];exact full_path d ab)
    simp only [suf,between_join d ab bx,before_between d ax] at src
    rw [src,lower_outside d x a i ax,upperCol,upperCol,ite_eq_left ax,ite_eq_left bx,upperWeight]
    ring
  · by_cases xa : x<a
    · have xb := xa.trans_le ab
      have pre := node_prefix d xa hx
      have src := lower_source d h (beforeAt d x) (nodeAt d x) (between d (x+1) a)
        (between d a b) (d.corners.drop b) (rodAt d a) (rodAt d b) i j
        (by rw [pre];exact full_path d ab)
      simp only [pre,between_join d xa ab,between_drop d xb] at src
      rw [src,upper_outside d x a i xa,lowerCol,lowerCol,ite_eq_left xa,ite_eq_left xb,lowerWeight]
      simp [afterAt]
    · have ax := Nat.le_of_not_gt xa
      have xb := Nat.lt_of_not_ge bx
      have ins := inside_between d ax xb hx
      have src := separated_source d h (beforeAt d a) (between d a x) (nodeAt d x)
        (between d (x+1) b) (d.corners.drop b) (rodAt d a) (rodAt d b) i j
        (by rw [←ins];exact full_path d ab)
      rw [←ins] at src
      rw [src,lower_outside d x a i ax,upper_outside d x b j xb]
      ring

theorem slot_source (d : GeneralTransfer.Data) (h : Signed d) (s t : RawSlot d)
    (orderedRows : position d s≤position d t) (x : ℕ) (hx : x<d.corners.length) :
    entryResidue d (position d s) (position d t) (nativeRow d s) (nativeRow d t)
      (nodeAt d x).atY = rawPole d x s t :=
  entry_source d h orderedRows hx _ _

/-- The global node sum of the physical scalar mixed entry, written using
the two native signed endpoint columns at every actual transfer node. -/
theorem slot_sum (d : GeneralTransfer.Data) (h : Signed d) (s t : RawSlot d)
    (ord : position d s≤position d t) :
    (∑ z ∈ d.nodes, entryResidue d (position d s) (position d t) (nativeRow d s) (nativeRow d t) z) =
      ∑ x ∈ range d.corners.length, rawPole d x s t := by
  rw [nodes_sum_to_range d h]
  exact sum_congr rfl fun x hx => slot_source d h s t ord x (mem_range.mp hx)

theorem rawPole_symm (d : GeneralTransfer.Data) (x : ℕ) (s t : RawSlot d) :
    rawPole d x s t = rawPole d x t s := by
  simp only [rawPole,Matrix.sub_apply,square_entry]
  ring

theorem infinity_symm (d : GeneralTransfer.Data) (s t : RawSlot d) :
    (rodSources d).infinity s t=(rodSources d).infinity t s := by
  simp only [Sources.infinity,Matrix.sub_apply,Matrix.add_apply,square_entry]
  ring

#print axioms slot_sum
end
end VacuumBlackHoles.GeneralGram.Indexed
