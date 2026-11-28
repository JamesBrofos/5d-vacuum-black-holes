import VacuumBlackHoles.FiveRodExtremalForward

namespace VacuumBlackHoles.FiveRod.Extremal
noncomputable section
open Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem quadratic_vanish (f : Fin 3→ℝ) (a b c : ℝ) (hab : a≠b) (hac : a≠c)
    (hbc : b≠c) (a0 : quadratic f a=0) (b0 : quadratic f b=0)
    (c0 : quadratic f c=0) : ∀ y, quadratic f y=0 := by
  unfold quadratic at a0 b0 c0 ⊢
  have ab : (a-b)*(f 2*(a+b)+f 1)=0 := by linear_combination a0-b0
  have ac : (a-c)*(f 2*(a+c)+f 1)=0 := by linear_combination a0-c0
  have x := (mul_eq_zero.mp ab).resolve_left (sub_ne_zero.mpr hab)
  have z := (mul_eq_zero.mp ac).resolve_left (sub_ne_zero.mpr hac)
  have cb : (b-c)*f 2=0 := by linear_combination x-z
  have q := (mul_eq_zero.mp cb).resolve_left (sub_ne_zero.mpr hbc)
  rw [q,zero_mul,zero_add] at x
  simpa [q,x] using fun (_ : ℝ) => a0

private theorem cubic_vanish (f : Fin 4→ℝ) (h d e : ℝ) (hh : 0<h) (hd : 0<d)
    (he : 0<e) (r₀ : cubic f 0=0) (r₁ : cubic f h=0) (r₂ : cubic f (h+d)=0)
    (r₃ : cubic f (h+d+e)=0) : ∀ y, cubic f y=0 := by
  have zero : f 0=0 := by simpa [cubic] using r₀
  let g : Fin 3→ℝ := ![f 1,f 2,f 3]
  have eq (y : ℝ) : cubic f y=quadratic g y*y := by simp [cubic,quadratic,g,zero]
  have root (y : ℝ) (hy : 0<y) (r : cubic f y=0) : quadratic g y=0 := by
    rw [eq] at r
    exact (mul_eq_zero.mp r).resolve_right hy.ne'
  have q := quadratic_vanish g h (h+d) (h+d+e) (by linarith) (by linarith) (by linarith)
    (root _ hh r₁) (root _ (by linarith) r₂) (root _ (by linarith) r₃)
  intro y
  rw [eq,q,zero_mul]

private theorem anti_zero {M : Mat} (hs : M.IsSymm) (a b : Fin 3) : anti M a b=0 :=
  sub_eq_zero.mpr (congrFun (congrFun hs.eq b) a)

theorem spectral_of_six (n : ℝ) (p : Data) (hh : 0<p.h) (hd : 0<p.lamD) (he : 0<p.e)
    (h02 : skew n p .LH 0 2=0) (d01 : skew n p .HD 0 1=0) (d02 : skew n p .HD 0 2=0)
    (e02 : skew n p .DE 0 2=0) (lhDiff : skew n p .LH 0 2-skew n p .LH 1 2=0)
    (deDiff : skew n p .DE 0 2-skew n p .DE 1 2=0)
    (p₀ : polePivot n p .LH 2≠0) (p₁ : polePivot n p .HD 0≠0)
    (p₂ : polePivot n p .DE 2≠0) (p₃ : polePivot n p .ER 2≠0) : SymmetricData n p := by
  have entry {i a b} (eq : skew n p i a b=0) := residueZero_of_skew hh hd he eq
  have l12 := entry (show skew n p .LH 1 2=0 by linarith)
  have e12 := entry (show skew n p .DE 1 2=0 by linarith)
  have rs₀ := pole_symmetry .LH 2 p₀ (fun k => by
    fin_cases k
    · exact entry h02
    · exact l12
    · rfl)
  have rs₁ := pole_symmetry .HD 0 p₁ (fun k => by
    fin_cases k
    · rfl
    · exact (entry d01).symm
    · exact (entry d02).symm)
  have rs₂ := pole_symmetry .DE 2 p₂ (fun k => by
    fin_cases k
    · exact entry e02
    · exact e12
    · rfl)
  obtain ⟨f,g,u,eq⟩ := skew_degrees n p
  have vanish (q : Fin 3→ℝ) (a : Fin 3)
      (deg : ∀ y, anti (spectralNumerator n p y) a 2=quadratic q y) :
      ∀ y, anti (spectralNumerator n p y) a 2=0 := by
    have root₀ := (deg _).symm.trans (anti_zero rs₀ a 2)
    have root₁ := (deg _).symm.trans (anti_zero rs₁ a 2)
    have root₂ := (deg _).symm.trans (anti_zero rs₂ a 2)
    have zn := quadratic_vanish q 0 p.h (p.h+p.lamD) (by linarith) (by linarith)
      (by linarith) root₀ root₁ root₂
    exact fun y => (deg y).trans (zn y)
  have a02 := vanish g 0 (fun y => (eq y).2.1)
  have a12 := vanish u 1 (fun y => (eq y).2.2)
  have rs₃ := pole_symmetry .ER 2 p₃ (fun k => by
    fin_cases k
    · exact sub_eq_zero.mp (a02 _)
    · exact sub_eq_zero.mp (a12 _)
    · rfl)
  have anti01 (i : Corner) (h : (spectralNumerator n p (endpoint p i)).IsSymm) :
      cubic f (endpoint p i)=0 := ((eq _).1).symm.trans (anti_zero h 0 1)
  have total := cubic_vanish f p.h p.lamD p.e hh hd he (anti01 _ rs₀) (anti01 _ rs₁)
    (anti01 _ rs₂) (anti01 _ rs₃)
  intro y hy
  rw [spectral_fraction _ _ hy]
  apply Matrix.IsSymm.smul
  have z01 := sub_eq_zero.mp ((eq y).1.trans (total y))
  have z02 := sub_eq_zero.mp (a02 y)
  have z12 := sub_eq_zero.mp (a12 y)
  ext a b
  simp only [Matrix.transpose_apply]
  fin_cases a <;> fin_cases b
  · rfl
  · exact z01.symm
  · exact z02.symm
  · exact z01
  · rfl
  · exact z12.symm
  · exact z02
  · exact z12
  · rfl

#print axioms spectral_of_six
end
end VacuumBlackHoles.FiveRod.Extremal
