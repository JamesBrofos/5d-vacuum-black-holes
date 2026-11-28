import VacuumBlackHoles.GeneralHorizonForm
import VacuumBlackHoles.SameSidePolynomialDegree

/-! Interpolation of the shifted angular matrix and its determinant on an
arbitrary finite set of exterior poles, including the empty set. -/
namespace VacuumBlackHoles.GeneralHorizonNative
noncomputable section
open Polynomial Finset SameSide General

abbrev PolyForm := Matrix (Fin 2) (Fin 2) Poly

theorem top_product {f g : Poly} {m n : ℕ} {a b : ℝ} (hf : Top f m a) (hg : Top g n b) :
    Top (f*g) (m+n) (a*b) := by
  have df := natDegree_le_iff_coeff_eq_zero.mpr hf.higher
  have dg := natDegree_le_iff_coeff_eq_zero.mpr hg.higher
  exact ⟨fun _ hk => coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le df dg).trans_lt hk),
    (coeff_mul_add_eq_of_natDegree_le df dg).trans (congrArg₂ _ hf.coeff hg.coeff)⟩

theorem nodal_top (s : Finset ℝ) : Top (nodeProduct s) s.card 1 := by
  have degree : (nodeProduct s).natDegree=s.card := Lagrange.natDegree_nodal
  exact ⟨fun _ hk => coeff_eq_zero_of_natDegree_lt (degree.trans_lt hk),by
    rw [← degree];exact Lagrange.nodal_monic.coeff_natDegree⟩

theorem top_drop {f : Poly} {n : ℕ} (h : Top f (n+1) 0) : Top f n (f.coeff n) :=
  (show TwoTop f n 0 (f.coeff n) from ⟨h,rfl⟩).lower

theorem proper_after_constant {f : Poly} (s : Finset ℝ) {a : ℝ} (h : Top f s.card a) :
    (f-C a*nodeProduct s).degree<s.card := by
  have ht := h.sub ((nodal_top s).scale a)
  simp only [mul_one,sub_self] at ht
  apply (degree_lt_iff_coeff_zero _ _).2
  intro i hi
  rcases eq_or_lt_of_le hi with e|lt
  · simpa only [←e] using ht.coeff
  · exact ht.higher _ lt

theorem affine_partial {f : Poly} (s : Finset ℝ) {a : ℝ} (hf : Top f (s.card+1) a) :
    ∃ c : ℝ, ∀ y ∉ s, f.eval y/(nodeProduct s).eval y = c+y*a+
      ∑ x∈s,nodeResidue s (fun u => f.eval u) x/(y-x) := by
  let g := f-C a*X*nodeProduct s
  have hx : Top (C a*X*nodeProduct s) (s.card+1) a := by
    have e := ((nodal_top s).shift 0).scale a
    simpa [mul_assoc] using e
  have hg : Top g s.card (g.coeff s.card) := top_drop (by simpa [g] using hf.sub hx)
  refine ⟨g.coeff s.card,fun y hy => ?_⟩
  have e := simple_pole_quotient s g _ y (proper_after_constant s hg) hy
  have values (x : ℝ) (hx : x ∈ s) : nodeResidue s (fun u => g.eval u) x =
      nodeResidue s (fun u => f.eval u) x := by
    simp [nodeResidue,g,show (nodeProduct s).eval x=0 from Lagrange.eval_nodal_at_node (v:=id) hx]
  have sums := Finset.sum_congr rfl (fun x hx => congrArg (fun v : ℝ => v/(y-x)) (values x hx))
  rw [sums] at e
  have dn : (nodeProduct s).eval y ≠ 0 := Lagrange.eval_nodal_not_at_node
    (fun i hi h => hy (h ▸ hi))
  dsimp only [g] at e ⊢
  simp only [eval_sub,eval_mul,eval_C,eval_X] at e
  field_simp [dn] at e ⊢
  linear_combination e

theorem nodal_divisor (s : Finset ℝ) (f : Poly) (h : ∀ z∈s,f.eval z=0) : nodeProduct s ∣ f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [nodeProduct]
  | @insert a s ha ih =>
    obtain ⟨g,e⟩ := (dvd_iff_isRoot.mpr (h a (mem_insert_self a s)) : X-C a ∣ f)
    have rest (z : ℝ) (hz : z ∈ s) : g.eval z=0 := by
      have v := h z (mem_insert_of_mem hz)
      rw [e,eval_mul,eval_sub,eval_X,eval_C] at v
      exact (mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr (fun w => ha (w ▸ hz)))
    obtain ⟨q,hq⟩ := ih g rest
    exact ⟨q,by rw [e,hq];simp [nodeProduct,Lagrange.nodal,ha,mul_assoc]⟩

/-- Divide out every exterior pole once, and the two simple zeros of the angular
    determinant at the horizon ends. The remaining quotient has the prescribed
    finite part at infinity. -/
theorem determinant_partial (s : Finset ℝ) {A B : ℝ} (ab : A<B) (hA : A∉s) (hB : B∉s)
    (F : PolyForm) (L : Form) (top : ∀ i j,Top (F i j) (s.card+1) (L i j))
    (atPole : ∀ x∈s,F.det.eval x=0) (atA : F.det.eval A=0) (atB : F.det.eval B=0)
    (leading : L.det ≠ 0) :
    ∃ q : Poly, F.det=(X-C A)*(C B-X)*nodeProduct s*q ∧ Top q s.card (-L.det) ∧
      ∀ y∉s,q.eval y/(nodeProduct s).eval y= -L.det+
        ∑ x∈s,nodeResidue s (fun u => q.eval u) x/(y-x) := by
  classical
  let n := s.card+1+(s.card+1)
  have dt : Top F.det n L.det := by
    simp only [Matrix.det_fin_two]
    exact (top_product (top 0 0) (top 1 1)).sub (top_product (top 0 1) (top 1 0))
  let p := nodeProduct (insert A (insert B s))
  have ap : A∉insert B s := by simp [ab.ne,hA]
  have dp : p.natDegree=s.card+2 := by simp [p,nodeProduct,card_insert_of_notMem,ap,hB]
  obtain ⟨g,e⟩ := nodal_divisor (insert A (insert B s)) F.det (by
    intro x hx;rcases mem_insert.mp hx with rfl|hx;exact atA
    rcases mem_insert.mp hx with rfl|hx;exact atB;exact atPole _ hx)
  change F.det=p*g at e
  have np : p ≠ 0 := Lagrange.nodal_ne_zero
  have fd : F.det ≠ 0 := by intro zero;apply leading;rw [←dt.coeff,zero,coeff_zero]
  have ng : g ≠ 0 := by intro z;apply fd;rw [e,z,mul_zero]
  have nd := natDegree_le_iff_coeff_eq_zero.mpr dt.higher
  rw [e,natDegree_mul np ng,dp] at nd
  have gd : g.natDegree ≤ s.card := by dsimp [n] at nd; omega
  have gc : g.coeff s.card=L.det := by
    have c := dt.coeff
    rw [e,show n=(s.card+2)+s.card by dsimp [n];omega,
      coeff_mul_add_eq_of_natDegree_le dp.le gd,←dp,show p.coeff p.natDegree=1 from Lagrange.nodal_monic.coeff_natDegree,one_mul] at c
    exact c
  have gt := (show Top g s.card L.det from ⟨natDegree_le_iff_coeff_eq_zero.mp gd,gc⟩).neg
  refine ⟨-g,?_,gt,fun y hy => simple_pole_quotient s _ _ _ (proper_after_constant s gt) hy⟩
  rw [e]
  simp [p,nodeProduct,Lagrange.nodal,ap,hB]
  ring

#print axioms affine_partial
#print axioms determinant_partial
end
end VacuumBlackHoles.GeneralHorizonNative
