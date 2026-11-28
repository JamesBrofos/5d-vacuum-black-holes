import VacuumBlackHoles.SplitGramMoments

/-! The shifted left time row at the first split corner, including the determinant limit. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix Filter
open scoped Matrix Topology

def Data.cubicDen (p : Data) (y : ℝ) := (y-p.d)*(y-p.Y)*(y-p.Z)
def Data.timeRow (p : Data) (y : ℝ) := p.full y 0 0-p.beta*p.full y 0 2

def Data.regGram (p : Data) (y : ℝ) : Mat :=
  let V := p.full y
  let T := p.lastTwo y
  let g := -p.onD T 0+p.beta*p.onD T 2
  !![p.timeRow y,V 0 2,g;
     y*V 0 2,-V 2 2,-y*p.onD T 2;
     y*g,-y*p.onD T 2,p.dDiagonal y T]

private theorem factor_gram (p : Data) (y : ℝ) :
    p.gram y=diagonal ![y,1,1]*p.regGram y := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [Data.gram,Data.regGram,Data.timeRow,Matrix.diagonal_mul]

private theorem blocks_det (p : Data) (i : Rod) (b : ℝ×ℝ) (y : ℝ) :
    ((p.frame i).block b y).det=y ∧ ((p.frame i).adj b y).det=y^2 := by
  have a := congrArg Matrix.det (frame_cancel p i).1
  simp only [Matrix.det_mul,Matrix.det_one] at a
  have co : (SameSide.core b y).det=y := by simp [SameSide.core,Matrix.det_fin_three]
  have ad : (SameSide.adjCore b y).det=y^2 := by simp [SameSide.adjCore,Matrix.det_fin_three];ring
  constructor <;> simp only [SameSide.Frame.block,SameSide.Frame.adj,Matrix.det_mul,co,ad]
  · linear_combination y*a
  · linear_combination y^2*a

private theorem left_determinant (p : Data) (y : ℝ) :
    (p.num .L y).det= -(y*p.cubicDen y)^3 := by
  have f (i : Corner) : (p.step i y false).det=(y-p.atY i)^3 := by
    simp only [Data.step,Bool.false_eq_true,↓reduceIte,Matrix.det_mul,(blocks_det ..).1,
      (blocks_det ..).2];ring
  have inf : C.det=1 := by norm_num [SameSide.infinityForm,Matrix.det_fin_three]
  simp only [Data.num,Data.frame,product,Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one,
    Matrix.det_neg,Fintype.card_fin,Matrix.det_mul,Matrix.det_transpose,inf,f,Data.cubicDen,Data.atY]
  ring

private theorem regular_away (p : Data) (h : Signed p) (y : ℝ) (hy : y≠0) :
    (p.regGram y).det= -(p.cubicDen y)^3 := by
  have row : (p.rows y).det=1/y := by simp [Data.rows,Matrix.det_fin_three,div_eq_mul_inv]
  have dm : (diagonal ![y,(1:ℝ),1]).det=y := by simp [Matrix.det_diagonal,Fin.prod_univ_three]
  have eq := congrArg Matrix.det (gram_congruence p h.symmetry y hy)
  rw [factor_gram] at eq
  simp only [Matrix.det_mul,Matrix.det_transpose,dm,row,left_determinant] at eq
  field_simp [hy] at eq
  exact eq

private theorem regular_cont (p : Data) : Continuous (fun y => (p.regGram y).det) := by
  have cf (i : FiniteRod) : Continuous (p.finite i) := by
    change Continuous (fun y => (y-p.atY i.hi) • (1:Mat)+p.jump i)
    fun_prop
  have ct : Continuous p.lastTwo := (cf .H).mul (cf .E)
  have cv : Continuous p.full := (cf .D).mul ct
  have t (i j : Fin 3) := ct.matrix_elem i j
  have v (i j : Fin 3) := cv.matrix_elem i j
  simp [Matrix.det_fin_three,Data.regGram,Data.timeRow,Data.dDiagonal,Data.onD]
  fun_prop

theorem time_value_zero (p : Data) (h : Signed p) :
    p.timeRow 0/p.other .LD=1/((-2*p.r .L .LD)*(2*p.r .D .LD)) := by
  have near : ∀ᶠ y in 𝓝[≠] (0:ℝ),(p.regGram y).det= -(p.cubicDen y)^3 := by
    have mem : ∀ᶠ y in 𝓝[≠] (0:ℝ),y≠0 := self_mem_nhdsWithin
    exact mem.mono (fun y hy => regular_away p h y hy)
  have ct : Continuous (fun y => -(p.cubicDen y)^3) := by unfold Data.cubicDen;fun_prop
  have eq : (p.regGram 0).det= -(p.cubicDen 0)^3 :=
    tendsto_nhds_unique ((regular_cont p).continuousAt.continuousWithinAt.tendsto)
      (ct.continuousAt.continuousWithinAt.tendsto.congr' (near.mono fun _ e => e.symm))
  obtain ⟨L,D⟩ := physical_gram_diagonals p h.symmetry 0
  have val : (p.regGram 0).det=p.timeRow 0*(p.num .L 0 2 2)*(p.num .D 0 2 2) := by
    simp [Matrix.det_fin_three,Data.regGram,L,D]
  have same : p.cubicDen 0=p.other .LD := by simp [Data.cubicDen,Data.other]
  rw [val,same] at eq
  have n := other_ne p h.d h.horizon h.e .LD
  have a : p.num .L 0 2 2≠0 := by
    intro z;have m := h.l;simp [Data.r,Data.pole,Data.atY,z] at m
  have b : p.num .D 0 2 2≠0 := by
    intro z;have m := h.dm;simp [Data.r,Data.pole,Data.atY,z] at m
  simp only [Data.r,Data.pole,Data.atY,Matrix.smul_apply,smul_eq_mul]
  field_simp [n,a,b]
  linear_combination eq

theorem time_interpolation (p : Data) (h : Signed p) :
    p.timeRow 0/p.other .LD + p.gramPole .DH 0 0/p.d + p.gramPole .HE 0 0/p.Y +
      p.gramPole .ER 0 0/p.Z=1 := by
  obtain ⟨A,B,F,_,_,exp,_,_,_⟩ := expansions p
  have m : moment p p.timeRow=1 := by
    convert cubic p h 1 (A 0 0-p.beta*A 0 2) (B 0 0-p.beta*B 0 2)
      (F 0 0-p.beta*F 0 2) using 1
    apply congrArg (moment p);funext y;simp [Data.timeRow,exp];ring
  have yy : p.Y≠0 := by dsimp [Data.Y];linarith [h.d,h.horizon]
  have zz : p.Z≠0 := by dsimp [Data.Z,Data.Y];linarith [h.d,h.horizon,h.e]
  have val (i : Corner) : p.gramPole i 0 0=p.atY i*p.timeRow (p.atY i)/p.other i := by
    simp [Data.gramPole,Data.gram,Data.timeRow,div_eq_mul_inv,mul_comm,mul_assoc]
  rw [val,val,val]
  simp only [Data.atY]
  unfold moment at m
  field_simp [h.d.ne',yy,zz,other_ne p h.d h.horizon h.e] at m ⊢
  exact m

#print axioms time_value_zero
#print axioms time_interpolation
end
end VacuumBlackHoles.Split
