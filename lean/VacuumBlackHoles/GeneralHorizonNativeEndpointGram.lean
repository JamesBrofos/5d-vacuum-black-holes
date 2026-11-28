import VacuumBlackHoles.GeneralHorizonNativeAlgebra
import Mathlib.Topology.Instances.Matrix

/-! The regular angular endpoint scale from the native Gram determinant. An
arbitrary angular test row gives its quadratic form against the neighboring
rod vector, including a test row parallel to the rod. -/
namespace VacuumBlackHoles.GeneralHorizonNative
noncomputable section
open Matrix Filter General GeneralTransfer SameSide
open scoped Matrix Topology

def vdot (u j : Vec) : ℝ := u 0*j 0+u 1*j 1
def testRow (u j : Vec) (t : ℝ) : V := ![u 0,u 1,-t*vdot u j]
def hUnit : V := ![0,0,1]
def neighborRow (v j : Vec) (b s : ℝ) : V := s⁻¹ • ![-v 0,-v 1,b*vdot v j]
def tests (u v j : Vec) (t b s : ℝ) : M := ![testRow u j t,hUnit,neighborRow v j b s]

def bilinear (F : M) (v w : V) : ℝ := dotProduct v (F*ᵥw)

theorem det_tests (u v j : Vec) (t b s : ℝ) : (tests u v j t b s).det=wedge u v/s := by
  rw [Matrix.det_fin_three]
  simp [tests,testRow,hUnit,neighborRow,wedge,div_eq_mul_inv]
  ring

theorem gram_entry (T F : M) (i k : Fin 3) : (T*F*Tᵀ) i k=bilinear F (T i) (T k) := by
  simp [bilinear,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring

theorem gram_symmetric (T F : M) (hf : F.IsSymm) : (T*F*Tᵀ).IsSymm := by
  simp [Matrix.IsSymm,Matrix.transpose_mul,hf.eq,Matrix.mul_assoc]

theorem quad_projected (F : M) (j u : Vec) (t : ℝ) :
    quad (projected F j t) u=bilinear F (testRow u j t) (testRow u j t) := by
  simp [quad,projected,shifted,vdot,testRow,bilinear,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,
    Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring

theorem bilinear_hUnit (F : M) : bilinear F hUnit hUnit=F 2 2 := by
  simp [bilinear,hUnit,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem bilinear_sym (F : M) (sym : F.IsSymm) (v w : V) : bilinear F v w=bilinear F w v := by
  have e (i j : Fin 3) : F j i=F i j := congrArg (fun A : M => A i j) sym.eq
  simp [bilinear,Matrix.mulVec,dotProduct,Fin.sum_univ_three,e 0 1,e 0 2,e 1 2];ring

/-- This identity uses the unscaled native horizon row and the adjoining
physical generator divided by the pole coordinate. -/
theorem gram_test_det (u v j : Vec) (t b s : ℝ) (ns : s≠0) (F : M) (hf : F.det= -1) :
    s^2*((tests u v j t b s)*F*(tests u v j t b s)ᵀ).det= -(wedge u v)^2 := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,det_tests,hf];field_simp

/-- Multiply the two singular rows by y−x. The limiting matrix is upper
triangular because every pairing between the two different native rods is
regular at their shared endpoint. -/
theorem determinant_limit {x p v a h e k m : ℝ} {G : ℝ → M}
    (g : ∀ᶠ y in 𝓝[≠] x,(G y).IsSymm)
    (dd : ∀ᶠ y in 𝓝[≠] x,(y-x)^2*(G y).det= -v^2)
    (g00 : Tendsto (fun y => G y 0 0) (𝓝[≠] x) (𝓝 p))
    (g11 : Tendsto (fun y => (y-x)*G y 1 1) (𝓝[≠] x) (𝓝 h))
    (g22 : Tendsto (fun y => (y-x)*G y 2 2) (𝓝[≠] x) (𝓝 a))
    (g01 : Tendsto (fun y => G y 0 1) (𝓝[≠] x) (𝓝 e))
    (g02 : Tendsto (fun y => G y 0 2) (𝓝[≠] x) (𝓝 k))
    (g12 : Tendsto (fun y => G y 1 2) (𝓝[≠] x) (𝓝 m)) : p*h*a= -v^2 := by
  let rows := fun y : ℝ => !![G y 0 0,G y 0 1,G y 0 2;
    (y-x)*G y 0 1,(y-x)*G y 1 1,(y-x)*G y 1 2;
    (y-x)*G y 0 2,(y-x)*G y 1 2,(y-x)*G y 2 2]
  have dx : Tendsto (fun y : ℝ => y-x) (𝓝[≠] x) (𝓝 0) := by
    have c : Continuous (fun y : ℝ => y-x) := by fun_prop
    simpa using (c.continuousAt (x:=x)).continuousWithinAt.tendsto (s:={x}ᶜ)
  have endval : Tendsto rows (𝓝[≠] x) (𝓝 (!![p,e,k;0,h,0;0,0,a] : M)) := by
    apply tendsto_pi_nhds.mpr;intro i;apply tendsto_pi_nhds.mpr;intro j
    fin_cases i <;> fin_cases j <;> simp only [rows,Matrix.of_apply] <;>
      first | exact g00 | exact g01 | exact g02 | exact g11 | exact g22
            | simpa using dx.mul g01 | simpa using dx.mul g02 | simpa using dx.mul g12
  have ident : ∀ᶠ y in 𝓝[≠] x,(rows y).det= -v^2 := by
    filter_upwards [g,dd] with y sy eq
    have s (i j : Fin 3) : G y i j=G y j i := congrArg (fun A : M => A j i) sy.eq
    rw [← eq,Matrix.det_fin_three];simp [rows,Matrix.det_fin_three,s 1 0,s 2 0,s 2 1];ring
  have done := tendsto_nhds_unique ((continuous_id.matrix_det.continuousAt.tendsto).comp endval)
    ((tendsto_const_nhds (x:= -v^2)).congr' (ident.mono fun _ e => e.symm))
  simpa [Matrix.det_fin_three] using done

theorem form_of_quadratics {F : Form} (sym : F.IsSymm) (v : Vec) {a : ℝ} (na : a≠0)
    (tests_all : ∀ u,quad F u*a= -(wedge u v)^2) : -F=(1/a) • outer (perp v) := by
  have e (u : Vec) : quad F u= -(wedge u v)^2/a := (eq_div_iff na).2 (tests_all u)
  have a0 := e ![1,0];have a1 := e ![0,1];have a2 := e ![1,1]
  have uv : F 1 0=F 0 1 := congrArg (fun T : Form => T 0 1) sym.eq
  simp [quad,wedge,uv] at a0 a1 a2
  ext i j;fin_cases i <;> fin_cases j <;> simp [outer,perp,Matrix.vecMulVec,uv]
  all_goals field_simp [na] at *
  all_goals linarith only [a0,a1,a2]

#print axioms gram_test_det
#print axioms determinant_limit
#print axioms form_of_quadratics
end
end VacuumBlackHoles.GeneralHorizonNative
