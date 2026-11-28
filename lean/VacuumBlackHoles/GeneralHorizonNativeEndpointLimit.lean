import VacuumBlackHoles.GeneralHorizonNativeLimits
import VacuumBlackHoles.GeneralHorizonNativeEndpointGram

/-! Compute an endpoint angular quadratic form from the two physical incident
residues and the regular mixed pairing across that junction. -/
namespace VacuumBlackHoles.GeneralHorizonNative
noncomputable section
open Matrix Filter General GeneralTransfer SameSide
open scoped Matrix Topology

theorem testRow_eq (u j : Vec) (t : ℝ) : testRow u j t=u ᵥ* shifted j t := by
  ext i;fin_cases i <;> simp [testRow,vdot,shifted,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_two];ring

theorem bilinear_row (F : M) (v w : V) : bilinear F v w=dotProduct (v ᵥ* F) w :=
  Matrix.dotProduct_mulVec _ _ _

theorem row_unit (v : V) : dotProduct v hUnit=v 2 := by simp [hUnit,dotProduct,Fin.sum_univ_three]

theorem tendsto_entry {α m n : Type*} {l : Filter α} {f : α→Matrix m n ℝ} {a : Matrix m n ℝ}
    (hf : Tendsto f l (𝓝 a)) (i : m) (j : n) : Tendsto (fun y => f y i j) l (𝓝 (a i j)) :=
  (show Continuous (fun A : Matrix m n ℝ => A i j) from
    (continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp hf

theorem tendsto_row {α m n : Type*} {l : Filter α} {f : α→Matrix m n ℝ} {a : Matrix m n ℝ}
    (hf : Tendsto f l (𝓝 a)) (i : m) : Tendsto (fun y => f y i) l (𝓝 (a i)) :=
  (continuous_apply i).continuousAt.tendsto.comp hf

theorem tendsto_dot {α n : Type*} [Fintype n] {l : Filter α} {f g : α→n→ℝ} {a b : n→ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun y => dotProduct (f y) (g y)) l (𝓝 (dotProduct a b)) :=
  (continuous_fst.dotProduct continuous_snd).continuousAt.tendsto.comp (hf.prodMk_nhds hg)

theorem testRow_continuous (d : D) (u : Vec) : Continuous (fun y => testRow u (spins d) (parameter d y)) := by
  apply continuous_pi;intro i;fin_cases i <;> simp [testRow,parameter] <;> fun_prop

theorem endpoint_from_pairings (d : D) (h : Signed d) (x b a s : ℝ) (v : Vec)
    (outside : x∉exterior d) (nz : a*s≠0) (PF : ℝ→Rows) (cross : ℝ→M) (axis : ℝ→ℝ)
    (rp : ContinuousAt PF x) (rc : ContinuousAt cross x)
    (proj : ∀ᶠ y in 𝓝[≠] x,shifted (spins d) (parameter d y)*native d y=PF y)
    (row : ∀ᶠ y in 𝓝[≠] x,neighborRow v (spins d) b (y-x) ᵥ* native d y=cross y 2)
    (diag : ∀ᶠ y in 𝓝[≠] x,dotProduct (cross y 2) (neighborRow v (spins d) b (y-x))=axis y)
    (sh : Tendsto (fun y => (y-x)*native d y 2 2) (𝓝[≠] x) (𝓝 s))
    (sa : Tendsto (fun y => (y-x)*axis y) (𝓝[≠] x) (𝓝 a)) :
    -angularValue d h x=(1/(a*s)) • outer (perp v) := by
  apply form_of_quadratics (angular_symmetric d h outside) v nz
  intro u
  let T := fun y => tests u v (spins d) (parameter d y) b (y-x)
  let G := fun y => T y*native d y*(T y)ᵀ
  have sym (y : ℝ) := gram_symmetric (T y) (native d y) (native_symmetric d h y)
  have global : ∀ᶠ y in 𝓝[≠] x,(y-x)^2*(G y).det= -(wedge u v)^2 := by
    filter_upwards [eventually_away_poles d.nodes x,self_mem_nhdsWithin (s:={x}ᶜ)] with y hy nx
    exact gram_test_det _ _ _ _ _ _ (sub_ne_zero.mpr nx) _ (native_det d h hy)
  have l00 : Tendsto (fun y => G y 0 0) (𝓝[≠] x) (𝓝 (quad (angularValue d h x) u)) := by
    have c : Continuous (fun F : Form => quad F u) := by unfold quad;fun_prop
    apply (c.continuousAt.tendsto.comp (angular_continuous d h outside).continuousWithinAt.tendsto).congr'
    filter_upwards [eventually_away_poles d.nodes x] with y hy
    change quad (angularValue d h y) u=(T y*native d y*(T y)ᵀ) 0 0
    rw [normalized_angular d h hy,quad_projected,gram_entry];rfl
  have l11 : Tendsto (fun y => (y-x)*G y 1 1) (𝓝[≠] x) (𝓝 s) := by
    simpa only [G,gram_entry,show ∀ y,T y 1=hUnit from fun _ => rfl,bilinear_hUnit] using sh
  have l22 : Tendsto (fun y => (y-x)*G y 2 2) (𝓝[≠] x) (𝓝 a) := by
    apply sa.congr'
    filter_upwards [row,diag] with y r q
    simp only [G,gram_entry,bilinear_row,show T y 2=neighborRow v (spins d) b (y-x) from rfl,r,q]
  have pLim := rp.continuousWithinAt.tendsto (s:={x}ᶜ)
  have cLim := rc.continuousWithinAt.tendsto (s:={x}ᶜ)
  have l01 : Tendsto (fun y => G y 0 1) (𝓝[≠] x) (𝓝 ((u ᵥ* PF x) 2)) := by
    have c : Continuous (fun F : Rows => (u ᵥ* F) 2) := by
      simp [Matrix.vecMul_apply_eq_sum,Fin.sum_univ_two];fun_prop
    apply (c.continuousAt.tendsto.comp pLim).congr'
    filter_upwards [proj] with y q
    change (u ᵥ* PF y) 2=(T y*native d y*(T y)ᵀ) 0 1
    rw [gram_entry,bilinear_row,show T y 0=testRow u (spins d) (parameter d y) from rfl,
      show T y 1=hUnit from rfl,row_unit,testRow_eq,Matrix.vecMul_vecMul,q]
  have tl := ((testRow_continuous d u).continuousAt (x:=x)).continuousWithinAt.tendsto (s:={x}ᶜ)
  have l02 : Tendsto (fun y => G y 0 2) (𝓝[≠] x)
      (𝓝 (dotProduct (cross x 2) (testRow u (spins d) (parameter d x)))) := by
    apply (tendsto_dot (tendsto_row cLim 2) tl).congr'
    filter_upwards [row] with y q
    change _=(T y*native d y*(T y)ᵀ) 0 2
    rw [gram_entry,bilinear_sym _ (native_symmetric d h y),bilinear_row,
      show T y 2=neighborRow v (spins d) b (y-x) from rfl,q];rfl
  have l12 : Tendsto (fun y => G y 1 2) (𝓝[≠] x) (𝓝 (cross x 2 2)) := by
    apply (tendsto_entry cLim 2 2).congr'
    filter_upwards [row] with y q
    change _=(T y*native d y*(T y)ᵀ) 1 2
    rw [gram_entry,bilinear_sym _ (native_symmetric d h y),bilinear_row,
      show T y 2=neighborRow v (spins d) b (y-x) from rfl,q,show T y 1=hUnit from rfl,row_unit]
  have e := determinant_limit (Eventually.of_forall sym) global l00 l11 l22 l01 l02 l12
  linear_combination e

#print axioms endpoint_from_pairings
end
end VacuumBlackHoles.GeneralHorizonNative
