import VacuumBlackHoles.SameSideMatrices
import Mathlib.Tactic.FinCases

/-! Transport of the original common-endpoint matrices along a coefficient
homomorphism, including passage from rational controls to real moduli. -/
namespace VacuumBlackHoles.SameSide
open Matrix
open scoped Matrix

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]


def Axis.map (f : R →+* S) (a : Axis R) : Axis S :=
  ⟨f a.slope, f a.length, f a.f0, f a.f1⟩
def Data.map (f : R →+* S) (p : Data R) : Data S :=
  ⟨f p.j1, f p.j2, f p.w1, f p.w2, p.axes.map (Axis.map f)⟩
def Frame.map (f : R →+* S) (a : Frame R) : Frame S :=
  ⟨f.mapMatrix a.basis, f.mapMatrix a.inv⟩
def Rod.map (f : R →+* S) (a : Rod R) : Rod S :=
  ⟨a.toFrame.map f, f a.length, (f a.lower.1,f a.lower.2), (f a.upper.1,f a.upper.2)⟩
def Corner.map (f : R →+* S) (c : Corner R) : Corner S :=
  ⟨f c.atY, c.left.map f, c.right.map f⟩

private theorem map_entries (f : R →+* S) (a b c d e g h i j : R) :
    f.mapMatrix (!![a,b,c;d,e,g;h,i,j] : Mat R) =
    !![f a,f b,f c;f d,f e,f g;f h,f i,f j] := by
  ext r s
  fin_cases r <;> fin_cases s <;> rfl

private theorem map_sum_by (f : R →+* S) {α : Type*} (as : List α) (g : α → R) :
    f (as.map g).sum = (as.map (fun a => f (g a))).sum := by
  induction as <;> simp_all

private theorem map_left (f : R →+* S) (p : Data R) : p.left.map f = (p.map f).left := by
  simp [Rod.map,Frame.map,Data.map,Axis.map,Data.left,map_sum_by,List.map_map,Function.comp_def]

private theorem map_horizon (f : R →+* S) (p : Data R) : p.horizon.map f = (p.map f).horizon := by
  simp [-RingHom.mapMatrix_apply,Rod.map,Frame.map,Data.map,Data.horizon,Data.h,map_entries]

private theorem map_right (f : R →+* S) (p : Data R) : p.right.map f = (p.map f).right := by
  simp [-RingHom.mapMatrix_apply,Rod.map,Frame.map,Data.map,Axis.map,Data.right,map_entries,map_sum_by,
    List.map_map,Function.comp_def]

private theorem map_finite (f : R →+* S) (a : Axis R) :
    (finiteRod a).map f = finiteRod (a.map f) := by
  simp [-RingHom.mapMatrix_apply,Rod.map,Frame.map,Axis.map,finiteRod,map_entries]

private theorem map_junctions (f : R →+* S) (as : List (Rod R)) (z : R) (a : Rod R) :
    (junctions z a as).map (Corner.map f) = junctions (f z) (a.map f) (as.map (Rod.map f)) := by
  induction as generalizing z a with
  | nil => rfl
  | cons b bs ih =>
    simp only [junctions,List.map_cons,Corner.map,ih,map_add,Rod.map]

theorem map_corners (f : R →+* S) (p : Data R) :
    p.corners.map (Corner.map f) = (p.map f).corners := by
  simp [Data.corners,map_junctions,map_left,map_right,map_horizon,Data.map,
    List.map_map,Function.comp_def,map_finite]

private theorem map_forward (f : R →+* S) (c : Corner R) (y : R) :
    f.mapMatrix (c.forward y) = (c.map f).forward (f y) := by
  simp [-RingHom.mapMatrix_apply,Corner.forward,Corner.map,Rod.map,Frame.map,Frame.adj,Frame.block,core,adjCore,map_entries]

private theorem map_backward (f : R →+* S) (c : Corner R) (y : R) :
    f.mapMatrix (c.backward y) = (c.map f).backward (f y) := by
  simp [-RingHom.mapMatrix_apply,Corner.backward,Corner.map,Rod.map,Frame.map,Frame.adj,Frame.block,core,adjCore,map_entries]

private theorem map_fp (f : R →+* S) (cs : List (Corner R)) (y : R) :
    f.mapMatrix (forwardProduct cs y) = forwardProduct (cs.map (Corner.map f)) (f y) := by
  induction cs <;> simp_all [-RingHom.mapMatrix_apply,forwardProduct,map_forward]

private theorem map_bp (f : R →+* S) (cs : List (Corner R)) (y : R) :
    f.mapMatrix (backwardProduct cs y) = backwardProduct (cs.map (Corner.map f)) (f y) := by
  induction cs <;> simp_all [-RingHom.mapMatrix_apply,backwardProduct,map_backward]

theorem map_spectral (f : R →+* S) (p : Data R) (y : R) :
    f.mapMatrix (spectral p y) = spectral (p.map f) (f y) := by
  simp only [spectral,map_mul,map_fp,map_corners,infinityForm,map_entries,map_neg,map_one,map_zero]

private theorem map_tr (f : R →+* S) (A : Mat R) :
    f.mapMatrix Aᵀ = (f.mapMatrix A)ᵀ := rfl

private theorem map_num (f : R →+* S) (l r : List (Corner R)) (a : Rod R) (y : R) :
    f.mapMatrix (numerator l r a y) =
      numerator (l.map (Corner.map f)) (r.map (Corner.map f)) (a.map f) (f y) := by
  simp only [numerator,Rod.map,Frame.map,map_neg,map_mul,map_tr,map_fp,map_bp,
    infinityForm,map_entries,map_one,map_zero]

end Ring

section Field
variable {R S : Type*} [Field R] [Field S]

def mapPair (f : R →+* S) (ab : R × R) : S × S := (f ab.1,f ab.2)

private theorem map_den (f : R →+* S) (cs : List (Corner R)) (x : R) :
    f (2 * (cs.map (fun c => x-c.atY)).prod) =
      2 * ((cs.map (Corner.map f)).map (fun c => f x-c.atY)).prod := by
  have two : f 2=2 := by simpa only [one_add_one_eq_two,map_one] using f.map_add 1 1
  simp [map_list_prod,List.map_map,Function.comp_def,Corner.map,two]

private theorem num_entry (f : R →+* S) (l r : List (Corner R)) (a : Rod R)
    (y : R) (i j : Fin 3) :
    f (numerator l r a y i j) =
      numerator (l.map (Corner.map f)) (r.map (Corner.map f)) (a.map f) (f y) i j := by
  change f.mapMatrix (numerator l r a y) i j = _
  rw [map_num]

/-- Physical endpoint residues and all lower triangular gauge entries
commute with extension of the coefficient field. -/
theorem map_cornerEntries (f : R →+* S) (p : Data R) (i j : Fin 3) :
    (cornerEntries p i j).map (mapPair f) = cornerEntries (p.map f) i j := by
  apply List.ext_getElem
  · simp [cornerEntries,←map_corners]
  · intro k hk hk'
    simp only [cornerEntries,←map_corners,List.getElem_map,List.getElem_mapIdx,
      mapPair,map_div₀,num_entry]
    simp only [map_den]
    simp only [Corner.map,List.map_cons,List.map_append,
      List.map_take,List.map_drop,List.map_nil]

#print axioms map_cornerEntries
end Field
end VacuumBlackHoles.SameSide
