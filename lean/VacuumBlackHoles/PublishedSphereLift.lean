import VacuumBlackHoles.HorizonLensQuotient
import Mathlib.Analysis.Convex.Contractible

/-! Covering lifts from the standard unit three-sphere by stereographic projection. -/

noncomputable section

namespace VacuumBlackHoles.PublishedExamples

open HorizonLens Set

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨ambient_finrank⟩

/-- The common part of the two stereographic charts is punctured Euclidean three-space. -/
private theorem pathConnected_overlap (a b : Sphere) (hab : a ≠ b) :
    IsPathConnected (({a}ᶜ : Set Sphere) ∩ {b}ᶜ) := by
  let c := stereographic' 3 a
  have ht (y : EuclideanSpace ℝ (Fin 3)) : y ∈ c.target := by simp [c]
  have hb : b ∈ c.source := by simpa [c] using hab.symm
  have hi : Continuous c.symm := continuousOn_univ.mp (by simpa [c] using c.continuousOn_symm)
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp)
  have hpath := (isPathConnected_compl_singleton_of_one_lt_rank hr (c b)).image hi
  have himage : c.symm '' ({c b}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) =
      (({a}ᶜ : Set Sphere) ∩ {b}ᶜ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨by simpa [c] using c.map_target (ht y), ?_⟩
      intro he
      exact hy ((c.right_inv (ht y)).symm.trans (congrArg c he))
    · rintro ⟨hxa, hxb⟩
      have hx : x ∈ c.source := by simpa [c] using hxa
      refine ⟨c x, ?_, c.left_inv hx⟩
      intro he
      exact hxb ((c.left_inv hx).symm.trans ((congrArg c.symm he).trans (c.left_inv hb)))
  rwa [himage] at hpath

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- A pointed lift on the complement of one pole, expressed as a function on the ambient sphere. -/
private theorem lift_off_pole (cov : IsCoveringMap p) (f : C(Sphere, X)) (a x : Sphere)
    (hx : x ∈ ({a}ᶜ : Set Sphere)) (z : E) (hz : p z = f x) :
    ∃ g : Sphere → E, ContinuousOn g {a}ᶜ ∧ g x = z ∧ ({a}ᶜ : Set Sphere).EqOn (p ∘ g) f := by
  let c := stereographic' 3 a
  have hi : Continuous c.symm := continuousOn_univ.mp (by simpa [c] using c.continuousOn_symm)
  let fc : C(EuclideanSpace ℝ (Fin 3), X) := ⟨f ∘ c.symm, f.continuous.comp hi⟩
  have hx' : x ∈ c.source := by simpa [c] using hx
  have hz' : p z = fc (c x) := by simpa [fc, c.left_inv hx'] using hz
  obtain ⟨G, ⟨hGx, hG⟩, _⟩ := cov.existsUnique_continuousMap_lifts fc (c x) z hz'
  refine ⟨G ∘ c, ?_, hGx, ?_⟩
  · exact G.continuous.comp_continuousOn (by simpa [c] using c.continuousOn)
  · intro y hy
    have hy' : y ∈ c.source := by simpa [c] using hy
    simpa [fc, Function.comp_def, c.left_inv hy'] using congrFun hG (c y)

/-- Every continuous map from the unit three-sphere lifts along a surjective covering. -/
theorem exists_sphere_lift (cov : IsCoveringMap p) (surj : Function.Surjective p)
    (f : C(Sphere, X)) : ∃ F : C(Sphere, E), p ∘ F = f := by
  classical
  let := sphere_pathConnected
  let a : Sphere := Classical.choice inferInstance
  let b := -a
  have hab : a ≠ b := ne_neg_of_mem_unit_sphere ℝ a
  let U := ({a}ᶜ : Set Sphere)
  let V := ({b}ᶜ : Set Sphere)
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hV : IsOpen V := isClosed_singleton.isOpen_compl
  have hUV : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y = a
    · exact Or.inr (hy ▸ hab)
    · exact Or.inl hy
  have hpath := pathConnected_overlap a b hab
  obtain ⟨x, hxU, hxV⟩ := hpath.nonempty
  obtain ⟨z, hz⟩ := surj (f x)
  obtain ⟨g, hg, hgx, hpg⟩ := lift_off_pole cov f a x hxU z hz
  obtain ⟨h, hh, hhx, hph⟩ := lift_off_pole cov f b x hxV z hz
  have heq : (U ∩ V).EqOn g h :=
    cov.eqOn_of_comp_eqOn hpath.isConnected.isPreconnected
      (hg.mono inter_subset_left) (hh.mono inter_subset_right)
      (fun y hy ↦ (hpg hy.1).trans (hph hy.2).symm) ⟨hxU, hxV⟩ (hgx.trans hhx.symm)
  let G := U.piecewise g h
  have heU : U.EqOn G g := fun y hy ↦ piecewise_eq_of_mem _ _ _ hy
  have heV : V.EqOn G h := by
    intro y hy
    by_cases hyU : y ∈ U
    · exact (heU hyU).trans (heq ⟨hyU, hy⟩)
    · exact piecewise_eq_of_notMem _ _ _ hyU
  have hG := (hg.congr heU).union_of_isOpen (hh.congr heV) hU hV
  rw [hUV, continuousOn_univ] at hG
  refine ⟨⟨G, hG⟩, funext fun y ↦ ?_⟩
  have hy : y ∈ U ∪ V := hUV ▸ mem_univ y
  rcases hy with hy | hy
  · exact (congrArg p (heU hy)).trans (hpg hy)
  · exact (congrArg p (heV hy)).trans (hph hy)

#print axioms exists_sphere_lift

end VacuumBlackHoles.PublishedExamples
