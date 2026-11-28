import VacuumBlackHoles.SameSideInterpolation
import VacuumBlackHoles.SameSideMatrixPolynomials

/-! Coefficient bounds used for the arbitrary-node Gram and time moments.
A zero leading coefficient is permitted throughout. -/
namespace VacuumBlackHoles.SameSide
noncomputable section
open Polynomial Finset

structure Top (f : Poly) (n : ℕ) (a : ℝ) : Prop where
  higher : ∀ k, n<k → f.coeff k=0
  coeff : f.coeff n=a

structure TwoTop (f : Poly) (n : ℕ) (a b : ℝ) : Prop extends Top f (n+1) a where
  next : f.coeff n=b

theorem Top.add {f g : Poly} {n : ℕ} {a b : ℝ} (hf : Top f n a) (hg : Top g n b) :
    Top (f+g) n (a+b) := by
  exact ⟨fun k hk => by simp [hf.higher k hk,hg.higher k hk],by simp [hf.coeff,hg.coeff]⟩

theorem Top.sub {f g : Poly} {n : ℕ} {a b : ℝ} (hf : Top f n a) (hg : Top g n b) :
    Top (f-g) n (a-b) := by
  exact ⟨fun k hk => by simp [hf.higher k hk,hg.higher k hk],by simp [hf.coeff,hg.coeff]⟩

theorem Top.scale {f : Poly} {n : ℕ} {a : ℝ} (hf : Top f n a) (c : ℝ) :
    Top (C c*f) n (c*a) := by
  exact ⟨fun k hk => by simp [hf.higher k hk],by simp [hf.coeff]⟩

theorem Top.neg {f : Poly} {n : ℕ} {a : ℝ} (hf : Top f n a) : Top (-f) n (-a) := by
  exact ⟨fun k hk => by simp [hf.higher k hk],by simp [hf.coeff]⟩

theorem Top.promote {f : Poly} {n : ℕ} {a : ℝ} (hf : Top f n a) : Top f (n+1) 0 :=
  ⟨fun k hk => hf.higher k (by omega),hf.higher _ (by omega)⟩

theorem Top.shift {f : Poly} {n : ℕ} {a : ℝ} (hf : Top f n a) (z : ℝ) :
    Top ((X-C z)*f) (n+1) a := by
  constructor
  · intro k hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    simp [sub_mul,coeff_X_mul,hf.higher k (by omega),hf.higher (k+1) (by omega)]
  · simp [sub_mul,coeff_X_mul,hf.coeff,hf.higher (n+1) (by omega)]

theorem TwoTop.scale {f : Poly} {n : ℕ} {a b : ℝ} (hf : TwoTop f n a b) (c : ℝ) :
    TwoTop (C c*f) n (c*a) (c*b) := ⟨hf.toTop.scale c,by simp [hf.next]⟩

theorem TwoTop.sub {f g : Poly} {n : ℕ} {a b c d : ℝ} (hf : TwoTop f n a b)
    (hg : TwoTop g n c d) : TwoTop (f-g) n (a-c) (b-d) :=
  ⟨hf.toTop.sub hg.toTop,by simp [hf.next,hg.next]⟩

theorem TwoTop.lower {f : Poly} {n : ℕ} {b : ℝ} (hf : TwoTop f n 0 b) : Top f n b := by
  refine ⟨fun k hk => ?_,hf.next⟩
  rcases eq_or_lt_of_le (show n+1≤k by omega) with e|lt
  · simpa only [←e] using hf.coeff
  · exact hf.higher _ lt

theorem TwoTop.shift {f : Poly} {n : ℕ} {a b : ℝ} (hf : TwoTop f n a b) (z : ℝ) :
    TwoTop ((X-C z)*f) (n+1) a (b-z*a) :=
  ⟨hf.toTop.shift z,by simp [sub_mul,coeff_X_mul,hf.next,hf.coeff]⟩

theorem matrix_top (xs : List (Mat ℝ)) (i j : Fin 3) :
    Top (polynomialMatrix xs i j) xs.length ((1:Mat ℝ) i j) :=
  ⟨fun k hk => congrArg (fun A : Mat ℝ => A i j) (higher_coeff_zero xs k hk),
    congrArg (fun A : Mat ℝ => A i j) (leading_matrix xs)⟩

theorem matrix_two_top (B : Mat ℝ) (xs : List (Mat ℝ)) (i j : Fin 3) :
    TwoTop (polynomialMatrix (B::xs) i j) xs.length ((1:Mat ℝ) i j) ((B::xs).sum i j) :=
  ⟨matrix_top _ i j,congrArg (fun A : Mat ℝ => A i j) (subleading_matrix B xs)⟩

theorem Top.residue_sum {f : Poly} {n : ℕ} {a : ℝ} (h : Top f n a)
    (s : Finset ℝ) (card : s.card=n+1) :
    (∑ z∈s,nodeResidue s (fun x => f.eval x) z)=a := by
  have degree : f.degree<s.card := by
    rw [card]
    exact (degree_lt_iff_coeff_zero _ _).2 (fun k hk => h.higher k (by omega))
  rw [simple_pole_sum s f degree,card,Nat.add_sub_cancel,h.coeff]

theorem nodal_two_top (s : Finset ℝ) (n : ℕ) (hc : s.card=n+1) :
    TwoTop (nodeProduct s) n 1 (-(∑ z∈s,z)) := by
  have nd : (nodeProduct s).natDegree=n+1 := (Lagrange.natDegree_nodal ..).trans hc
  have lead := (Lagrange.nodal_monic (s:=s) (v:=id)).coeff_natDegree
  have sub : (nodeProduct s).nextCoeff= -(∑ z∈s,z) :=
    Polynomial.prod_X_sub_C_nextCoeff (s:=s) id
  have cf : (nodeProduct s).coeff n= -(∑ z∈s,z) := by
    simpa only [Polynomial.nextCoeff,nd,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] using sub
  exact ⟨⟨fun k hk => coeff_eq_zero_of_natDegree_lt (by omega),by rw [←nd];exact lead⟩,cf⟩

theorem residue_sum_after_constant {f : Poly} {n : ℕ} {a c : ℝ} (h : TwoTop f n c a)
    (s : Finset ℝ) (card : s.card=n+1) :
    (∑ z∈s,nodeResidue s (fun x => f.eval x) z)=a+c*(∑ z∈s,z) := by
  have sub := h.sub ((nodal_two_top s n card).scale c)
  simp only [mul_one,sub_self,mul_neg,sub_neg_eq_add] at sub
  have val := sub.lower.residue_sum s card
  rw [←val]
  apply Finset.sum_congr rfl
  intro z hz
  have zero : (nodeProduct s).eval z=0 := Lagrange.eval_nodal_at_node (v:=id) hz
  simp [nodeResidue,zero]

#print axioms residue_sum_after_constant
end
end VacuumBlackHoles.SameSide
