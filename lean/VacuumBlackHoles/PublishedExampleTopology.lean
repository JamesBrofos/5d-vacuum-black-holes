import VacuumBlackHoles.PublishedExampleSections
import VacuumBlackHoles.PublishedSphereLift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The topology input for the two controls, obtained from covering lifts and the lens fiber count. -/

namespace VacuumBlackHoles.PublishedExamples
open HorizonLens HorizonSection PublishedGeometry Set
noncomputable section

/-- The range of a continuous lift of an open map through a local homeomorphism is open. -/
private theorem open_range_lift {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : IsLocalHomeomorph p)
    (F : C(A,E)) (h : IsOpenMap (p ∘ F)) : IsOpen (range F) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, rfl⟩
  obtain ⟨e, hx, he⟩ := hp (F x)
  let V := F ⁻¹' e.source
  have hV : IsOpen V := e.open_source.preimage F.continuous
  refine ⟨e.source ∩ p ⁻¹' ((p ∘ F) '' V), ?_, e.open_source.inter
    ((h V hV).preimage hp.continuous), hx, x, hx, rfl⟩
  rintro z ⟨hz,w,hw,eq⟩
  exact ⟨w, e.injOn hw hz (by simpa only [Function.comp_apply, he] using eq)⟩

private theorem surjective_compact_lift {E X : Type*} [TopologicalSpace E] [T2Space E]
    [PreconnectedSpace E] [TopologicalSpace X] {p : E → X} (cov : IsCoveringMap p)
    (F : C(Sphere,E)) (h : IsOpenMap (p ∘ F)) : Function.Surjective F := by
  let := sphere_pathConnected
  have both : IsClopen (range F) :=
    ⟨(isCompact_range F.continuous).isClosed, open_range_lift cov.isLocalHomeomorph F h⟩
  exact range_eq_univ.mp (both.eq_univ (range_nonempty _))

theorem sphere_lens_order_from_lift {p : ℕ} [NeZero p] {q : ℤ} (hc : p.Coprime q.natAbs)
    (e : Sphere ≃ₜ Space p q) (F : C(Sphere,Sphere)) (lift : projection p q ∘ F = e) : p = 1 := by
  let := sphere_pathConnected
  have surj := surjective_compact_lift (projection_covering p q hc) F (lift ▸ e.isOpenMap)
  have inj : Function.Injective (projection p q) := by
    intro a b hab
    obtain ⟨x,rfl⟩ := surj a
    obtain ⟨y,rfl⟩ := surj b
    exact congrArg F (e.injective (by simpa only [← lift, Function.comp_apply] using hab))
  let z := e (Classical.arbitrary Sphere)
  have : Subsingleton (projection p q ⁻¹' {z}) :=
    ⟨fun a b => Subtype.ext (inj (a.property.trans b.property.symm))⟩
  have : Nonempty (projection p q ⁻¹' {z}) := by
    obtain ⟨w,hw⟩ := (projection_quotientCovering p q hc).surjective z
    exact ⟨⟨w,hw⟩⟩
  rw [← fiber_card p q hc z]
  exact Nat.card_unique

private def lensToCircle {p : ℕ} [NeZero p] {q : ℤ} (hc : p.Coprime q.natAbs)
    (e : RingSpace ≃ₜ Space p q) : C(Sphere,Circle) :=
  ⟨Prod.fst ∘ e.symm ∘ projection p q,
    continuous_fst.comp (e.symm.continuous.comp (projection_covering p q hc).continuous)⟩

private theorem ring_lift_impossible {p : ℕ} [NeZero p] {q : ℤ} (hc : p.Coprime q.natAbs)
    (e : RingSpace ≃ₜ Space p q) (F : C(Sphere,ℝ)) (lift : Circle.exp ∘ F = lensToCircle hc e) :
    False := by
  have ho : IsOpenMap (lensToCircle hc e) :=
    isOpenMap_fst.comp (e.symm.isOpenMap.comp (projection_covering p q hc).isOpenMap)
  have surj := surjective_compact_lift Circle.isCoveringMap_exp F (lift ▸ ho)
  have compact := isCompact_range F.continuous
  rw [surj.range_eq] at compact
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) (isCompact_univ_iff.mp compact)

/-- Any coprime lens presentation of the standard sphere has one sheet. -/
theorem sphere_lens_order {p : ℕ} [NeZero p] {q : ℤ} (hc : p.Coprime q.natAbs)
    (e : Sphere ≃ₜ Space p q) : p = 1 := by
  obtain ⟨F, lift⟩ := exists_sphere_lift (projection_covering p q hc)
    (projection_quotientCovering p q hc).surjective ⟨e, e.continuous⟩
  exact sphere_lens_order_from_lift hc e F lift

/-- The product of the circle with the two-sphere has no finite cyclic lens presentation. -/
theorem ring_lens_impossible {p : ℕ} [NeZero p] {q : ℤ} (hc : p.Coprime q.natAbs)
    (e : RingSpace ≃ₜ Space p q) : False := by
  obtain ⟨F, lift⟩ := exists_sphere_lift Circle.isCoveringMap_exp Circle.exp_surjective
    (lensToCircle hc e)
  exact ring_lift_impossible hc e F lift

#print axioms sphere_lens_order
#print axioms ring_lens_impossible
end
end VacuumBlackHoles.PublishedExamples
