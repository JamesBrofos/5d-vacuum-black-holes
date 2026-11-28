import VacuumBlackHoles.SplitOneSpin
import VacuumBlackHoles.SplitReflection

/-! Two exterior time-column evaluations for unrestricted split spins. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix
open scoped Matrix

def Data.ell (p : Data) := -2*p.r .L .LD
def Data.s (p : Data) := 2*p.r .D .LD
def Data.upperD (p : Data) := -2*p.r .D .DH
def Data.upperH (p : Data) := 2*p.r .H .HE
def Data.q (p : Data) := -2*p.r .E .ER
def Data.u (p : Data) := 2*p.r .R .ER
def Data.alpha (p : Data) := -p.rightT
def Data.K (p : Data) := p.b*p.j1+p.j2
def Data.W (p : Data) := p.h+p.e
def Data.lowerE (p : Data) := 2*p.r .E .HE
def Data.z (p : Data) := (p.leftX-p.rightX)/p.Z

theorem leftVector_nonzero (p : Data) (h : Signed p) (i : Corner) :
    ∃ j,p.leftVector i j≠0 := by
  let B := before (fun j => p.factor i j false) i
  let G := beforeInv (fun j => p.factor i j true) i
  have gb : G*B=1 := mul_eq_one_comm.mp (prefix_cancel p h i)
  let U := B*(p.frame i.lo).basis
  let N := (p.frame i.lo).inv*G
  have cancel : N*U=1 := by
    simp only [N,U,Matrix.mul_assoc,←Matrix.mul_assoc G B,gb,Matrix.one_mul,(frame_cancel p i.lo).2]
  by_contra! no
  have vv : p.leftVector i=0 := funext no
  have v := congrArg (fun w : Vec => N*ᵥ w) vv
  change N *ᵥ (U *ᵥ p.upperVector i)=N *ᵥ 0 at v
  rw [Matrix.mulVec_mulVec,cancel,Matrix.one_mulVec,Matrix.mulVec_zero] at v
  have last := congrFun v 2
  norm_num [Data.upperVector] at last

private theorem final_bilinear (p : Data) (h : Signed p) (i j : Fin 3) :
    p.pole .L .ER i j= -(p.leftVector .ER i* ![0,p.rightX,1] j) := by
  rw [(vector_form p).2.2]
  have eq : p.leftMat p.Z (p.full p.Z)=
      -((p.leftAdj p.Z*p.finite .D p.Z*p.finite .H p.Z)*p.finite .E p.Z*
        p.rightBlock p.Z*C) := by
    simp only [Data.leftMat,Data.full,Data.lastTwo,Matrix.mul_assoc]
  simp only [Data.pole,Data.atY,Data.other,left_group p h.symmetry,eq]
  generalize p.leftAdj p.Z*p.finite .D p.Z*p.finite .H p.Z=M
  fin_cases j <;> simp [Data.finite,FiniteRod.hi,Data.atY,Data.jump,Data.dir,
    Data.rightBlock,Data.frame,Data.lower,SameSide.Frame.block,SameSide.core,SameSide.infinityForm,
    Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem terminal_column (p : Data) (h : Signed p) (j : Fin 3) :
    p.q*p.leftVector .ER j= ![0,p.rightX,1] j := by
  obtain ⟨i,ni⟩ := leftVector_nonzero p h .ER
  have eq := congrFun (congrFun (left_square p h .ER) i) j
  rw [final_bilinear p h] at eq
  change -(p.leftVector .ER i* ![0,p.rightX,1] j)=
    2*p.r .E .ER*(p.leftVector .ER i*p.leftVector .ER j) at eq
  apply (mul_left_cancel₀ ni)
  unfold Data.q
  linear_combination eq

theorem d_time (p : Data) (h : Signed p) :
    p.leftVector .DH 0=p.f-p.beta*p.x/p.d := by
  rw [(vector_form p).1]
  simp [Data.dir,Data.leftAdj,Data.frame,Data.upper,SameSide.Frame.adj,SameSide.adjCore]
  field_simp [h.d.ne'];ring

private theorem inner_time_column (p : Data) (h : Signed p) (i : Fin 3) :
    p.pole .L .DH i 0= -(p.J/p.h*p.leftVector .DH i) := by
  have eq : p.leftMat p.d (p.full p.d)=
      -(p.leftAdj p.d*(p.finite .D p.d*(p.finite .H p.d*p.finite .E p.d))*p.rightBlock p.d*C) := rfl
  rw [(vector_form p).1]
  simp only [Data.pole,Data.atY,Data.other,left_group p h.symmetry,eq]
  have yd : p.d-p.Y = -p.h := by unfold Data.Y;ring
  have zn : p.d-p.Z≠0 := by dsimp [Data.Z,Data.Y];linarith [h.horizon,h.e]
  generalize p.leftAdj p.d=M
  simp [Data.finite,FiniteRod.hi,Data.atY,Data.jump,Data.dir,Data.rightBlock,
    Data.frame,Data.lower,SameSide.Frame.block,SameSide.core,SameSide.infinityForm,Data.J,
    Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three,yd]
  field_simp [h.d.ne',h.horizon.ne',zn];ring

theorem d_weight (p : Data) (h : Signed p) :
    p.upperD*(p.f-p.beta*p.x/p.d)=p.J/p.h := by
  obtain ⟨i,ni⟩ := leftVector_nonzero p h .DH
  have eq := congrFun (congrFun (left_square p h .DH) i) 0
  rw [inner_time_column p h] at eq
  change -(p.J/p.h*p.leftVector .DH i)=2*p.r .D .DH*(p.leftVector .DH i*p.leftVector .DH 0) at eq
  rw [←d_time p h]
  apply (mul_left_cancel₀ ni)
  unfold Data.upperD
  linear_combination eq

theorem left_time_energy (p : Data) (h : Signed p) :
    p.J*p.f+p.beta*p.j2=p.Y*p.ell*p.beta^2+p.J^2/(p.h*p.upperD) := by
  have d0 : p.upperD≠0 := by unfold Data.upperD;linarith [h.dp]
  have y0 : p.Y≠0 := by dsimp [Data.Y];linarith [h.d,h.horizon]
  have skew := first_time_skew p h
  change p.ell*p.beta=_ at skew
  have wt := d_weight p h
  have ms : p.Y*p.ell*p.beta=p.j2+p.J*p.x/p.d := by
    field_simp [h.d.ne',y0] at skew ⊢
    linear_combination skew
  have ratio : p.f-p.beta*p.x/p.d=p.J/(p.h*p.upperD) := by
    apply (eq_div_iff (mul_ne_zero h.horizon.ne' d0)).2
    have q := (eq_div_iff h.horizon.ne').1 wt
    linear_combination q
  calc _=p.beta*(p.j2+p.J*p.x/p.d)+p.J*(p.f-p.beta*p.x/p.d) := by ring
       _=_ := by rw [←ms,ratio];ring

theorem reflect_data (p : Data) :
    p.reflect.h=p.h ∧ p.reflect.Y=p.W ∧ p.reflect.beta=p.alpha ∧ p.reflect.J=p.K ∧
    p.reflect.ell=p.u ∧ p.reflect.s=p.q ∧ p.reflect.upperD=p.lowerE ∧ p.reflect.q=p.s ∧
    p.reflect.u=p.ell ∧ p.reflect.z=p.z := by
  have l := reflected_residue p .R .ER
  have d := reflected_residue p .E .ER
  have D := reflected_residue p .E .HE
  have e := reflected_residue p .D .LD
  have r := reflected_residue p .L .LD
  simp only [Rod.flip,Corner.flip] at l d D e r
  have hh : p.reflect.h=p.h := by simp [Data.reflect,Data.h];ring
  have zz : p.reflect.Z=p.Z := by simp [Data.reflect,Data.Z,Data.Y,Data.h];ring
  refine ⟨hh,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change p.e+p.reflect.h=p.h+p.e;rw [hh];ring
  · simp [Data.beta,Data.alpha,Data.rightT,Data.reflect];ring
  · simp [Data.J,Data.K,Data.reflect];ring
  · unfold Data.ell Data.u;rw [l];ring
  · unfold Data.s Data.q;rw [d];ring
  · unfold Data.upperD Data.lowerE;rw [D];ring
  · unfold Data.q Data.s;rw [e];ring
  · unfold Data.u Data.ell;rw [r];ring
  · unfold Data.z;rw [zz]
    congr 1;simp [Data.leftX,Data.rightX,Data.reflect];ring

theorem split_energy (p : Data) (h : Signed p) :
    1-p.h=p.Y*p.ell*p.beta^2+p.W*p.u*p.alpha^2+
      p.J^2/(p.h*p.upperD)+p.K^2/(p.h*p.lowerE) := by
  have le := left_time_energy p h
  have re := left_time_energy p.reflect (reflected_signed p h)
  obtain ⟨hh,yy,beta,J,ell,_,dp,_,_,_⟩ := reflect_data p
  rw [hh,yy,beta,J,ell,dp] at re
  change p.K*p.g+p.alpha*p.j1=_ at re
  have mass : 1-p.h=p.J*p.f+p.K*p.g+p.beta*p.j2+p.alpha*p.j1 := by
    unfold Data.h Data.J Data.K Data.beta Data.alpha Data.rightT;ring
  linarith

#print axioms terminal_column
#print axioms d_weight
#print axioms split_energy
end
end VacuumBlackHoles.Split
