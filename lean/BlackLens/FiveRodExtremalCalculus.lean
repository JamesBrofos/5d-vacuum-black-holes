import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Exact rational differentiation and the real implicit function theorem for
the seven normalized endpoint equations. -/
namespace BlackLens.FiveRod.Extremal.Chart
noncomputable section
open Filter Matrix ContinuousLinearMap
open scoped Topology Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Vec (K : Type) := Fin 7 → K
abbrev Point (K : Type) := K × Vec K

inductive Expr where
  | c (value : ℚ) | s | x (i : Fin 7)
  | a (f g : Expr) | m (f g : Expr) | p (f : Expr) (k : ℕ)

namespace Expr
def eval {K : Type} [Field K] [CharZero K] (u : Point K) : Expr → K
  | .c q => q
  | .s => u.1
  | .x i => u.2 i
  | .a f g => eval u f+eval u g
  | .m f g => eval u f*eval u g
  | .p f k => eval u f^k

def directional {K : Type} [Field K] [CharZero K] (u d : Point K) : Expr → K
  | .c _ => 0
  | .s => d.1
  | .x i => d.2 i
  | .a f g => directional u d f+directional u d g
  | .m f g => eval u f*directional u d g+eval u g*directional u d f
  | .p f k => (k • eval u f^(k-1))*directional u d f

def slope (u : Point ℝ) : Expr → Point ℝ →L[ℝ] ℝ
  | .c _ => 0
  | .s => .fst ℝ ℝ (Vec ℝ)
  | .x i => (ContinuousLinearMap.proj i).comp (.snd ℝ ℝ (Vec ℝ))
  | .a f g => slope u f+slope u g
  | .m f g => eval u f • slope u g + eval u g • slope u f
  | .p f k => (k • eval u f^(k-1)) • slope u f

theorem strict (f : Expr) (u : Point ℝ) :
    HasStrictFDerivAt (fun t => eval t f) (slope u f) u := by
  induction f with
  | c q => exact hasStrictFDerivAt_const ..
  | s => exact hasStrictFDerivAt_fst
  | x i => exact ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Vec ℝ))).hasStrictFDerivAt
  | a f g hf hg => exact hf.add hg
  | m f g hf hg => exact hf.mul hg
  | p f k hf => exact hf.pow k

theorem continuous_eval (f : Expr) : Continuous (fun t : Point ℝ => eval t f) :=
  continuous_iff_continuousAt.mpr (fun t => (strict f t).continuousAt)

theorem slope_apply (f : Expr) (u d : Point ℝ) : slope u f d=directional u d f := by
  induction f <;> simp_all [slope,directional]

def realPoint (u : Point ℚ) : Point ℝ := (u.1,fun i => u.2 i)

theorem cast_eval (f : Expr) (u : Point ℚ) : eval (realPoint u) f=(↑(eval (K:=ℚ) u f):ℝ) := by
  induction f <;> simp_all [eval,realPoint]

theorem cast_directional (f : Expr) (u d : Point ℚ) :
    directional (realPoint u) (realPoint d) f=(↑(directional (K:=ℚ) u d f):ℝ) := by
  induction f with
  | c q => simp [directional]
  | s => rfl
  | x i => rfl
  | a f g hf hg => simp only [directional,hf,hg,Rat.cast_add]
  | m f g hf hg => simp only [directional,hf,hg,cast_eval,Rat.cast_add,Rat.cast_mul]
  | p f k hf => simp [directional,hf,cast_eval,nsmul_eq_mul]
end Expr

def jac (rows : Fin 7→Expr) (center : Vec ℚ) : Matrix (Fin 7) (Fin 7) ℚ :=
  fun i j => (rows i).directional (0,center) (0,Pi.single j 1)

def matrixMap (A : Matrix (Fin 7) (Fin 7) ℝ) : Vec ℝ →L[ℝ] Vec ℝ :=
  A.mulVecLin.toContinuousLinearMap

private theorem matrixMap_apply (A : Matrix (Fin 7) (Fin 7) ℝ) (v : Vec ℝ) :
    matrixMap A v=A *ᵥ v := rfl

private theorem matrixMap_mul (A B : Matrix (Fin 7) (Fin 7) ℝ) :
    (matrixMap A).comp (matrixMap B)=matrixMap (A*B) := by
  ext v i
  change (A *ᵥ (B *ᵥ v)) i=((A*B) *ᵥ v) i
  rw [Matrix.mulVec_mulVec]

private theorem matrixMap_one : matrixMap 1=ContinuousLinearMap.id ℝ (Vec ℝ) := by
  ext v i
  change ((1 : Matrix (Fin 7) (Fin 7) ℝ) *ᵥ v) i=v i
  rw [Matrix.one_mulVec]

private theorem matrix_of_columns (L : Vec ℝ →L[ℝ] Vec ℝ) :
    L=matrixMap (fun i j => L (Pi.single j 1) i) := by
  ext v i
  have reconstruct : ∑ j : Fin 7, v j • (Pi.single j (1:ℝ) : Vec ℝ) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  change L v i = ∑ j, L (Pi.single j 1) i*v j
  conv_lhs => rw [← reconstruct]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem mapped_inverse (A B : Matrix (Fin 7) (Fin 7) ℚ)
    (ab : A*B=1) (ba : B*A=1) :
    (matrixMap (A.map (Rat.castHom ℝ))).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=matrixMap (B.map (Rat.castHom ℝ)))
  · rw [matrixMap_mul,← Matrix.map_mul,ab,Matrix.map_one (Rat.castHom ℝ) (by simp) (by simp), matrixMap_one]
  · rw [matrixMap_mul,← Matrix.map_mul,ba,Matrix.map_one (Rat.castHom ℝ) (by simp) (by simp), matrixMap_one]

/-- The partial derivative against the seven unknowns is invertible at a
rational centre with the displayed rational inverse. -/
theorem partial_invertible (rows : Fin 7→Expr) (center : Vec ℚ)
    (inverse : Matrix (Fin 7) (Fin 7) ℚ)
    (right : jac rows center*inverse=1) (left : inverse*jac rows center=1) :
    ((ContinuousLinearMap.pi (fun i => (rows i).slope (Expr.realPoint ((0:ℚ),center)))).comp
      (ContinuousLinearMap.inr ℝ ℝ (Vec ℝ))).IsInvertible := by
  let u := Expr.realPoint ((0:ℚ),center)
  let L := ContinuousLinearMap.pi (fun i => (rows i).slope u)
  let A := (jac rows center).map (Rat.castHom ℝ)
  have part : (L.comp (ContinuousLinearMap.inr ℝ ℝ (Vec ℝ)))=matrixMap A := by
    rw [matrix_of_columns (L.comp (ContinuousLinearMap.inr ℝ ℝ (Vec ℝ)))]
    congr 1
    ext i j
    change (rows i).slope u (0,Pi.single j 1) = _
    have col : ((0,Pi.single j (1:ℝ)) : Point ℝ) =
        Expr.realPoint ((0,Pi.single j (1:ℚ)) : Point ℚ) := by
      apply Prod.ext
      · simp [Expr.realPoint]
      · funext k
        by_cases h : j=k
        · subst k; simp [Expr.realPoint]
        · simp [Expr.realPoint,Pi.single_apply,Ne.symm h]
    rw [Expr.slope_apply,col]
    exact Expr.cast_directional _ _ _
  exact part ▸ mapped_inverse _ _ right left

/-- A rational, explicitly inverted Jacobian proves the existence of a continuous
real zero branch near the parameter zero. -/
theorem implicit_curve (rows : Fin 7→Expr) (center : Vec ℚ)
    (inverse : Matrix (Fin 7) (Fin 7) ℚ)
    (zeros : ∀ i, (rows i).eval ((0:ℚ),center)=0)
    (right : jac rows center*inverse=1) (left : inverse*jac rows center=1) :
    ∃ curve : ℝ → Vec ℝ, Tendsto curve (𝓝 0) (𝓝 (fun i => (center i:ℝ))) ∧
      ∀ᶠ s in 𝓝 0, ∀ i, (rows i).eval (s,curve s)=0 := by
  let u := Expr.realPoint ((0:ℚ),center)
  let F := fun (x : Point ℝ) i => (rows i).eval x
  let L := ContinuousLinearMap.pi (fun i => (rows i).slope u)
  have hd : HasStrictFDerivAt F L u :=
    hasStrictFDerivAt_pi.mpr (fun i => (rows i).strict u)
  have ok := partial_invertible rows center inverse right left
  let curve := hd.implicitFunctionOfProdDomain ok
  have cn := hd.tendsto_implicitFunctionOfProdDomain ok
  have eq := hd.eventually_apply_implicitFunctionOfProdDomain ok
  have cu : u.1=0 := by simp [u,Expr.realPoint]
  rw [cu] at cn eq
  refine ⟨curve,cn,?_⟩
  filter_upwards [eq] with s h i
  have zr := congrFun h i
  change (rows i).eval (s,curve s)=(rows i).eval u at zr
  rw [zr,Expr.cast_eval,zeros,Rat.cast_zero]

#print axioms implicit_curve
end
end BlackLens.FiveRod.Extremal.Chart
