import VacuumBlackHoles.GeneralTransferData

/-! The disjoint-prefix/suffix formula for two native rods, and transport of
both columns at a common pole. Every denominator below is an original
physical transition determinant. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix
open scoped Matrix

def forward (l : List K) (y : ℝ) := (poleFactors l y)⁻¹ • forwardProduct l y
def backward (l : List K) (y : ℝ) := (poleFactors l y)⁻¹ • backwardProduct l y
def paired (S T J : M) := S*J*Tᵀ
def central : M := -infinityForm
def mixed (l r : List K) (a b : R) (y : ℝ) :=
  paired (a.inv*backward l y) (b.inv*forward r y) central

theorem paired_comp (A B S T J : M) :
    paired A B (paired S T J)=paired (A*S) (B*T) J := by
  simp [paired,Matrix.transpose_mul,Matrix.mul_assoc]

theorem forward_join (l r : List K) (y : ℝ) : forward (l++r) y=forward l y*forward r y := by
  simp [forward,poleFactors_append,forward_append,smul_smul,mul_comm]

theorem backward_join (l r : List K) (y : ℝ) : backward (l++r) y=backward r y*backward l y := by
  simp [backward,poleFactors_append,backward_append,smul_smul,mul_comm]

theorem inverses (xs : List K) (y : ℝ) (valid : ∀ c∈xs,validCorner c) (nz : poleFactors xs y≠0) :
    forward xs y*backward xs y=1 ∧ backward xs y*forward xs y=1 := by
  have e : backward xs y*forward xs y=1 := by
    rw [backward,forward,Matrix.smul_mul,Matrix.mul_smul,smul_smul,cancel_prefix xs y valid,smul_smul]
    simp [pow_two,nz,mul_assoc,mul_comm]
  exact ⟨mul_eq_one_comm.mp e,e⟩

theorem mixed_diagonal (l r : List K) (a : R) (y : ℝ) :
    mixed l r a a y=(poleFactors (l++r) y)⁻¹ • numerator l r a y := by
  simp [mixed,paired,central,numerator,forward,backward,poleFactors_append,Matrix.transpose_mul,
    smul_smul,Matrix.mul_assoc,mul_comm]

def upperMixed (l near : List K) (c : K) (r : List K) (a b : R) :=
  paired (a.inv*backward l c.atY) (b.inv*forward near c.atY*c.forward c.atY*forward r c.atY) central

def lowerMixed (l : List K) (c : K) (near r : List K) (a b : R) :=
  paired (a.inv*backward near c.atY*c.backward c.atY*backward l c.atY) (b.inv*forward r c.atY) central

def toEarlier (a b : R) (path : List K) (y : ℝ) := a.inv*forward path y*b.basis
def toLater (a b : R) (path : List K) (y : ℝ) := a.inv*backward path y*b.basis

theorem upper_native_mixed (l : List K) (c : K) (r : List K) :
    upperMixed l [] c r c.left c.left=(poleFactors (l++r) c.atY)⁻¹ • numerator l (c::r) c.left c.atY := by
  simp [upperMixed,paired,central,numerator,forward,backward,poleFactors_append,Matrix.transpose_mul,
    smul_smul,Matrix.mul_assoc,mul_comm]

theorem lower_native_mixed (l : List K) (c : K) (r : List K) :
    lowerMixed l c [] r c.right c.right=(poleFactors (l++r) c.atY)⁻¹ • numerator (l++[c]) r c.right c.atY := by
  simp [lowerMixed,paired,central,numerator,forward,backward,poleFactors_append,backward_append,
    Matrix.transpose_mul,smul_smul,Matrix.mul_assoc,mul_comm]

theorem upper_transport (l between near : List K) (c : K) (r : List K) (a b : R)
    (frame : c.left.toFrame.Valid) (v : ∀ k∈between++near,validCorner k)
    (nz : poleFactors (between++near) c.atY≠0) :
    paired (toEarlier a c.left (between++near) c.atY) (toEarlier b c.left near c.atY)
      (upperMixed (l++(between++near)) [] c r c.left c.left)=upperMixed l near c r a b := by
  have cancel := (inverses _ _ v nz).1
  have first : toEarlier a c.left (between++near) c.atY*(c.left.inv*backward (l++(between++near)) c.atY) =
      a.inv*backward l c.atY := by
    simp only [toEarlier,backward_join l (between++near),Matrix.mul_assoc]
    rw [←Matrix.mul_assoc c.left.basis c.left.inv _,frame.1,Matrix.one_mul,
      ←Matrix.mul_assoc (forward _ _) (backward _ _) _,cancel,Matrix.one_mul]
  have second : toEarlier b c.left near c.atY*(c.left.inv*forward [] c.atY*c.forward c.atY*forward r c.atY) =
      b.inv*forward near c.atY*c.forward c.atY*forward r c.atY := by
    have e : forward [] c.atY=1 := by simp [forward]
    simp only [toEarlier,e,Matrix.mul_one,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc c.left.basis c.left.inv _,frame.1,Matrix.one_mul]
  rw [upperMixed,paired_comp,first,second];rfl

theorem lower_transport (l : List K) (c : K) (near between r : List K) (a b : R)
    (frame : c.right.toFrame.Valid) (v : ∀ k∈near++between,validCorner k)
    (nz : poleFactors (near++between) c.atY≠0) :
    paired (toLater a c.right near c.atY) (toLater b c.right (near++between) c.atY)
      (lowerMixed l c [] ((near++between)++r) c.right c.right)=lowerMixed l c near r a b := by
  have cancel := (inverses _ _ v nz).2
  have first : toLater a c.right near c.atY*(c.right.inv*backward [] c.atY*c.backward c.atY*backward l c.atY) =
      a.inv*backward near c.atY*c.backward c.atY*backward l c.atY := by
    have e : backward [] c.atY=1 := by simp [backward]
    simp only [toLater,e,Matrix.mul_one,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc c.right.basis c.right.inv _,frame.1,Matrix.one_mul]
  have second : toLater b c.right (near++between) c.atY*(c.right.inv*forward ((near++between)++r) c.atY) =
      b.inv*forward r c.atY := by
    simp only [toLater,forward_join,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc c.right.basis c.right.inv _,frame.1,Matrix.one_mul]
    rw [←Matrix.mul_assoc (forward near _) (forward between _) _,←forward_join,
      ←Matrix.mul_assoc (backward _ _) (forward _ _) _,cancel,Matrix.one_mul]
  rw [lowerMixed,paired_comp,first,second];rfl

theorem paired_square (S T : M) (v : V) :
    paired S T (poleSquare v)=Matrix.vecMulVec (S*ᵥv) (T*ᵥv) := by
  ext i j
  simp [paired,poleSquare,Matrix.vecMulVec,Matrix.mul_apply,
    Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem upper_columns (l between near : List K) (c : K) (r : List K) (a b : R)
    (frame : c.left.toFrame.Valid) (v : ∀ k∈between++near,validCorner k)
    (nz : poleFactors (between++near) c.atY≠0)
    (sym : (numerator (l++(between++near)) (c::r) c.left c.atY).IsSymm) :
    let k := 2*leftResidue (l++(between++near)) c r
    let w := nativeColumn c.left.upper
    upperMixed l near c r a b=k • Matrix.vecMulVec
      (toEarlier a c.left (between++near) c.atY *ᵥ w) (toEarlier b c.left near c.atY *ᵥ w) := by
  rw [←upper_transport l between near c r a b frame v nz,upper_native_mixed,upper_residue _ _ _ frame sym]
  dsimp only
  simp only [paired,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun W : M => (2*leftResidue (l++(between++near)) c r) • W) (paired_square _ _ _)

theorem lower_columns (l : List K) (c : K) (near between r : List K) (a b : R)
    (frame : c.right.toFrame.Valid) (v : ∀ k∈near++between,validCorner k)
    (nz : poleFactors (near++between) c.atY≠0)
    (sym : (numerator (l++[c]) ((near++between)++r) c.right c.atY).IsSymm) :
    let k := 2*rightResidue l c ((near++between)++r)
    let w := nativeColumn c.right.lower
    lowerMixed l c near r a b=k • Matrix.vecMulVec
      (toLater a c.right near c.atY *ᵥ w) (toLater b c.right (near++between) c.atY *ᵥ w) := by
  rw [←lower_transport l c near between r a b frame v nz,lower_native_mixed,lower_residue _ _ _ frame sym]
  dsimp only
  simp only [paired,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun W : M => (2*rightResidue l c ((near++between)++r)) • W) (paired_square _ _ _)

#print axioms upper_columns
#print axioms lower_columns
end
end VacuumBlackHoles.GeneralTransfer
