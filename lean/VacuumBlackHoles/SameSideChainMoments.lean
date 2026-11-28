import VacuumBlackHoles.SameSideChainGram

/-! All six independent infinite Gram moments for arbitrary original lists. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix Polynomial Finset
open scoped Matrix

def Data.total (p : Data) : M := ∑z∈p.nodes,p.gramPole z
def Data.timePoly (p : Data) : Poly := p.V 0 0-C p.alpha*p.V 0 1
def Data.vPoly (p : Data) (i : Fin 3) : Poly := C p.m*p.T 1 i+C p.t*p.T 2 i
def Data.lastPoly (p : Data) : Poly :=
  C p.m*((X-C p.Z)*p.vPoly 1)-C (p.t*p.Beta)*p.vPoly 0-
    C (p.t*(p.leftX-p.rightX))*p.vPoly 1-C p.t*(X*p.vPoly 2)

theorem time_eval (p : Data) (h : Signed p) (y : ℝ) : p.timePoly.eval y=p.timeNum y := by
  simp [Data.timePoly,Data.timeNum,full_eval p h]

theorem v_eval (p : Data) (h : Signed p) (y : ℝ) (i : Fin 3) :
    (p.vPoly i).eval y=p.project (p.short y) i := by
  simp [Data.vPoly,Data.project,short_eval p h]

theorem time_two (p : Data) (h : Signed p) :
    TwoTop p.timePoly (p.inner.length+1) 1 (p.alpha^2-1-(starts 0 p.finite).sum) := by
  have e := (full_two p 0 0).sub ((full_two p 0 1).scale p.alpha)
  simp only [(full_coefficients p h).1,(full_coefficients p h).2] at e
  convert e using 1 <;> norm_num [Data.timePoly]
  ring

theorem v_top (p : Data) (i : Fin 3) :
    Top (p.vPoly i) (p.inner.length+1) (p.m*(1:M) 1 i+p.t*(1:M) 2 i) :=
  ((short_top p 1 i).scale p.m).add ((short_top p 2 i).scale p.t)

theorem last_top (p : Data) : Top p.lastPoly (p.inner.length+2) (p.m^2-p.t^2) := by
  have e := (((((v_top p 1).shift p.Z).scale p.m).sub
    (((v_top p 0).scale (p.t*p.Beta)).promote)).sub
    (((v_top p 1).scale (p.t*(p.leftX-p.rightX))).promote)).sub (((v_top p 2).shift 0).scale p.t)
  simpa [Data.lastPoly,pow_two] using e

theorem total_entry (p : Data) (i j : Fin 3) (f : Poly)
    (eq : ∀ y,p.gram y i j=f.eval y) :
    p.total i j=∑z∈p.nodes,nodeResidue p.nodes (fun y => f.eval y) z := by
  rw [Data.total,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro z hz
  simp [Data.gramPole,nodeResidue,Data.den,eq,div_eq_mul_inv,mul_comm]

theorem total_gram (p : Data) (h : Signed p) :
    p.total=outerMoment p.alpha p.m p.t 0 0 := by
  have card := (counts p h).2
  have v0 : Top (p.vPoly 0) (p.inner.length+1) 0 := by simpa using v_top p 0
  have v1 : Top (p.vPoly 1) (p.inner.length+1) p.m := by simpa using v_top p 1
  have v01 : Top (p.V 0 1) (p.inner.length+1) (-p.alpha) := by
    have e := full_two p 0 1
    rw [(full_coefficients p h).2] at e
    exact e.lower
  have entry (i j : Fin 3) (f : Poly) (coef : ℝ) (hf : Top f (p.inner.length+2) coef)
      (eq : ∀ y,p.gram y i j=f.eval y) : p.total i j=coef :=
    (total_entry p i j f eq).trans (hf.residue_sum p.nodes card)
  have g00 : p.total 0 0=p.alpha^2-1 := by
    rw [total_entry p 0 0 ((X-C p.Z)*p.timePoly) (by
      intro y;simp [Data.gram,Data.regularGram,Matrix.diagonal_mul,Data.delta,time_eval p h])]
    rw [residue_sum_after_constant ((time_two p h).shift p.Z) p.nodes card,sum_nodes p h]
    ring
  have g01 : p.total 0 1=p.alpha := by
    apply entry _ _ ((X-C p.Z)*(-p.V 0 1)) _ (by simpa using (v01.neg.shift p.Z))
    intro y;simp [Data.gram,Data.regularGram,Data.delta,Matrix.diagonal_mul,full_eval p h]
  have g02 : p.total 0 2=p.alpha*p.m := by
    apply entry _ _ ((X-C p.Z)*(C p.alpha*p.vPoly 1-p.vPoly 0)) _
      (by simpa using (((v1.scale p.alpha).sub v0).shift p.Z))
    intro y;simp [Data.gram,Data.regularGram,Data.delta,Matrix.diagonal_mul,v_eval p h]
  have g11 : p.total 1 1=1 := by
    apply entry _ _ (p.V 1 1) _ (full_top p 1 1)
    intro y;simp [Data.gram,Data.regularGram,Matrix.diagonal_mul,full_eval p h]
  have g12 : p.total 1 2=p.m := by
    apply entry _ _ ((X-C p.Z)*p.vPoly 1) _ (v1.shift p.Z)
    intro y;simp [Data.gram,Data.regularGram,Data.delta,Matrix.diagonal_mul,v_eval p h]
  have g22 : p.total 2 2=p.m^2-p.t^2 := by
    apply entry _ _ p.lastPoly _ (last_top p)
    intro y;simp [Data.gram,Data.regularGram,Data.delta,Matrix.diagonal_mul,Data.lastPoly,
      Data.lastDiagonal,v_eval p h];ring
  have sym (i j : Fin 3) : p.total j i=p.total i j := by
    simp only [Data.total,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro y hy
    fin_cases i <;> fin_cases j <;> simp [Data.gramPole,Data.gram,Data.regularGram,Matrix.diagonal_mul]
  ext i j;fin_cases i <;> fin_cases j <;> simp only [outerMoment,sub_zero,add_zero] <;>
    first | exact g00 | exact g01 | exact g02 | exact g11 | exact g12 | exact g22 |
      exact (sym 0 1).trans g01 | exact (sym 0 2).trans g02 | exact (sym 1 2).trans g12

theorem finite_moment (p : Data) (h : Signed p) :
    (∑z∈p.earlier,p.gramPole z)=outerMoment p.alpha p.m p.t p.u p.q := by
  have e := total_gram p h
  rw [Data.total,split_nodes,Finset.sum_insert (terminal_not_earlier p h),terminal_gram_pole p h] at e
  rw [eq_sub_of_add_eq' e]
  ext i j;fin_cases i <;> fin_cases j <;> simp [outerMoment,Matrix.diagonal]

#print axioms total_gram
#print axioms finite_moment
end
end VacuumBlackHoles.SameSide.Chain
