import VacuumBlackHoles.SplitMatrices

/-! Signed upper residues transported to the left exterior frame. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix
open scoped Matrix
abbrev square := FiveRod.OuterGram.outerSquare

def Data.factor (p : Data) (pole i : Corner) (rev : Bool) : Mat :=
  (if i=pole then 1 else (p.atY pole-p.atY i)⁻¹) • p.step i (p.atY pole) rev

def before (f : Corner → Mat) : Corner → Mat
  | .LD => 1 | .DH => f .LD | .HE => f .LD*f .DH | .ER => f .LD*f .DH*f .HE
def beforeInv (g : Corner → Mat) : Corner → Mat
  | .LD => 1 | .DH => g .LD | .HE => g .DH*g .LD | .ER => g .HE*g .DH*g .LD
def after (f : Corner → Mat) : Corner → Mat
  | .LD => f .DH*f .HE*f .ER | .DH => f .HE*f .ER | .HE => f .ER | .ER => 1

def Data.upperVector (p : Data) (i : Corner) : Vec := ![(p.upper i.lo).1,(p.upper i.lo).2,1]

def Data.leftVector (p : Data) (i : Corner) : Vec :=
  (before (fun j => p.factor i j false) i * (p.frame i.lo).basis) *ᵥ p.upperVector i

private theorem core_cancel (b : ℝ×ℝ) (x : ℝ) :
    SameSide.core b x*SameSide.adjCore b x=x • (1:Mat) ∧
    SameSide.adjCore b x*SameSide.core b x=x • (1:Mat) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [SameSide.core,SameSide.adjCore] <;> ring

theorem block_cancel (p : Data) (i : Rod) (b : ℝ×ℝ) (x : ℝ) :
    (p.frame i).block b x*(p.frame i).adj b x=x • (1:Mat) ∧
    (p.frame i).adj b x*(p.frame i).block b x=x • (1:Mat) := by
  obtain ⟨ba,ib⟩ := frame_cancel p i
  constructor <;> simp only [SameSide.Frame.block,SameSide.Frame.adj,Matrix.mul_assoc,
    ←Matrix.mul_assoc (p.frame i).inv (p.frame i).basis,ib,Matrix.one_mul,
    ←Matrix.mul_assoc (SameSide.core b x) (SameSide.adjCore b x),
    ←Matrix.mul_assoc (SameSide.adjCore b x) (SameSide.core b x),
    (core_cancel b x).1,(core_cancel b x).2,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,ba]

theorem factor_cancel (p : Data) (hd : 0<p.d) (hh : 0<p.h) (he : 0<p.e)
    (pole i : Corner) (hne : i≠pole) :
    p.factor pole i false*p.factor pole i true=1 := by
  have nz := distinct p hd hh he (Ne.symm hne)
  let x := p.atY pole-p.atY i
  have core := (block_cancel p i.hi (p.lower i.hi) x).1
  have lo := (block_cancel p i.lo (p.upper i.lo) x).2
  simp only [Data.factor,hne,↓reduceIte,Data.step,Bool.false_eq_true,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  change x⁻¹ • x⁻¹ • ((p.frame i.lo).adj (p.upper i.lo) x *
    ((p.frame i.hi).block (p.lower i.hi) x *
    ((p.frame i.hi).adj (p.lower i.hi) x*(p.frame i.lo).block (p.upper i.lo) x)))=1
  rw [←Matrix.mul_assoc _ _ ((p.frame i.lo).block _ _),core,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,lo,smul_smul,smul_smul,smul_smul]
  have one : x⁻¹*x⁻¹*x*x=1 := by field_simp [show x≠0 from nz]
  rw [one,one_smul]

private theorem along (p : Data) (t : Corner) :
    p.pole t.lo t = (p.frame t.lo).inv *
      product (fun j => p.factor t j false) (fun j => p.factor t j true) t.lo *
      (p.frame t.lo).invᵀ := by
  cases t <;> simp [Corner.lo,Data.pole,Data.other,Data.num,product,Data.factor,Data.atY,
    Matrix.transpose_smul,smul_smul,mul_comm,mul_assoc]

theorem at_left (p : Data) (t : Corner) :
    p.pole .L t=product (fun j => p.factor t j false) (fun j => p.factor t j true) .L := by
  cases t <;> simp [Data.pole,Data.other,Data.num,product,Data.factor,Data.atY,Data.frame,
    Matrix.transpose_smul,smul_smul,mul_comm,mul_assoc]

theorem prefix_cancel (p : Data) (h : Signed p) (t : Corner) :
    before (fun j => p.factor t j false) t * beforeInv (fun j => p.factor t j true) t = 1 := by
  have act (j : Corner) (hj : j≠t) (M : Mat) : p.factor t j false*(p.factor t j true*M)=M := by
    rw [←Matrix.mul_assoc,factor_cancel p h.d h.horizon h.e t j hj,Matrix.one_mul]
  cases t <;> simp only [before,beforeInv,Matrix.one_mul,Matrix.mul_assoc]
  · exact factor_cancel _ h.d h.horizon h.e _ _ (by decide)
  · rw [act .DH (by decide),factor_cancel _ h.d h.horizon h.e _ _ (by decide)]
  · rw [act .HE (by decide),act .DH (by decide),factor_cancel _ h.d h.horizon h.e _ _ (by decide)]

theorem product_cut (f g : Corner → Mat) (i : Corner) :
    product f g .L= -(C*(before f i*f i*after f i)ᵀ) ∧
    product f g i.lo= -(beforeInv g i*C*(f i*after f i)ᵀ) := by
  cases i <;> constructor <;> simp [product,Corner.lo,before,beforeInv,after,Matrix.mul_assoc]

theorem left_transport (p : Data) (h : Signed p) (i : Corner) :
    let U := before (fun j => p.factor i j false) i * (p.frame i.lo).basis
    p.pole .L i=U*p.pole i.lo i*Uᵀ := by
  let f := fun j => p.factor i j false
  let g := fun j => p.factor i j true
  obtain ⟨a,b⟩ := product_cut f g i
  have ab := (frame_cancel p i.lo).1
  have abt : (p.frame i.lo).invᵀ*(p.frame i.lo).basisᵀ=1 := by
    rw [←Matrix.transpose_mul,ab,Matrix.transpose_one]
  have cd : before f i*beforeInv g i=1 := prefix_cancel _ h i
  change p.pole .L i=(before f i*(p.frame i.lo).basis)*p.pole i.lo i*
    (before f i*(p.frame i.lo).basis)ᵀ
  rw [at_left,along,a,b]
  simp only [Matrix.transpose_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,
    ←Matrix.mul_assoc (p.frame i.lo).basis (p.frame i.lo).inv,ab,Matrix.one_mul,
    ←Matrix.mul_assoc (p.frame i.lo).invᵀ (p.frame i.lo).basisᵀ,abt,
    ←Matrix.mul_assoc (before f i) (beforeInv g i),cd]

private theorem own_symmetric (p : Data) (h : Signed p) (i : Corner) :
    (p.pole i.lo i).IsSymm := by
  let B := before (fun j => p.factor i j false) i
  let G := beforeInv (fun j => p.factor i j true) i
  let V := (p.frame i.lo).inv * G
  let U := B*(p.frame i.lo).basis
  have gu : G*B=1 := mul_eq_one_comm.mp (prefix_cancel p h i)
  have vu : V*U=1 := by
    simp only [V,U,Matrix.mul_assoc,←Matrix.mul_assoc G B,gu,Matrix.one_mul,(frame_cancel p i.lo).2]
  have eq : p.pole .L i=U*p.pole i.lo i*Uᵀ := left_transport p h i
  have sy : (p.pole .L i).IsSymm := (left_sym _ h.symmetry _).smul _
  have sy' := sy.eq
  rw [eq] at sy'
  have raw := congrArg (fun M : Mat => V*M*Vᵀ) sy'
  have vt : Uᵀ*Vᵀ=1 := by rw [←Matrix.transpose_mul,vu,Matrix.transpose_one]
  change (p.pole i.lo i)ᵀ=p.pole i.lo i
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,
    ←Matrix.mul_assoc V U,vu,Matrix.one_mul,vt,Matrix.mul_one] using raw

theorem upper_square (p : Data) (h : Signed p) (i : Corner) :
    p.pole i.lo i = (2*p.r i.lo i) • square (p.upperVector i) := by
  let f := fun j => p.factor i j false
  let g := fun j => p.factor i j true
  let a := i.lo
  let n := (p.frame a).inv
  let v := p.upperVector i
  let M := p.pole a i
  have sf : Mᵀ=M := (own_symmetric p h i).eq
  have eq : ∃ N : Mat, M=N*(SameSide.adjCore (p.upper a) 0)ᵀ := by
    let T := (p.frame i.hi).block (p.lower i.hi) 0
    refine ⟨-(n*beforeInv g i*C*(after f i)ᵀ*Tᵀ*nᵀ),?_⟩
    have raw := (product_cut f g i).2
    have atp : f i=(p.frame a).basis*SameSide.adjCore (p.upper a) 0*n*T := by
      simp [f,Data.factor,Data.step,SameSide.Frame.adj,T,a,n]
    have ac : (p.frame a).basisᵀ*nᵀ=1 := by
      rw [←Matrix.transpose_mul,(frame_cancel p a).2,Matrix.transpose_one]
    change p.pole i.lo i=_
    rw [along,raw,atp]
    change n * (-(beforeInv g i*C*((p.frame a).basis*SameSide.adjCore (p.upper a) 0*n*T*after f i)ᵀ))*nᵀ=_
    simp only [Matrix.transpose_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,ac,Matrix.mul_one]
  obtain ⟨N,hn⟩ := eq
  have row (r c : Fin 3) : M r c=M r 2*v c := by
    rw [hn]
    fin_cases c <;> simp [SameSide.adjCore,v,Data.upperVector,a,Matrix.mul_apply,Fin.sum_univ_three]
  have scal : M 2 2=2*p.r i.lo i  := by simp [M,a,Data.r]; ring
  ext j k
  change M j k=2*p.r i.lo i*(v j*v k)
  rw [row j k,show M j 2=M 2 j from congrFun (congrFun sf 2) j,row 2 j,scal]
  ring

theorem left_square (p : Data) (h : Signed p) (i : Corner) :
    p.pole .L i=(2*p.r i.lo i) • square (p.leftVector i) := by
  rw [left_transport p h i,upper_square p h i,Matrix.mul_smul,Matrix.smul_mul,
    FiveRod.OuterGram.square_congruence]
  rfl

#print axioms left_square
end
end VacuumBlackHoles.Split
