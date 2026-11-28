import VacuumBlackHoles.GeneralTransferMixed
import VacuumBlackHoles.GeneralTransferPartial

/-! Polynomial representatives of the original mixed products with the exact
common denominator over the full physical pole set. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Polynomial Finset
open scoped Matrix

def polyFrame (a : SameSide.Frame ℝ) : SameSide.Frame (ℝ[X]) := ⟨C.mapMatrix a.basis,C.mapMatrix a.inv⟩
def polyRod (a : R) : SameSide.Rod (ℝ[X]) :=
  ⟨polyFrame a.toFrame,C a.length,(C a.lower.1,C a.lower.2),(C a.upper.1,C a.upper.2)⟩
def polyCorner (c : K) : SameSide.Corner (ℝ[X]) := ⟨C c.atY,polyRod c.left,polyRod c.right⟩

private theorem constant_matrix (A : M) (y : ℝ) : (evalRingHom y).mapMatrix (C.mapMatrix A)=A := by
  ext i j;simp

private theorem core_eval (b : ℝ × ℝ) (z y : ℝ) :
    (evalRingHom y).mapMatrix (core (C b.1,C b.2) (X-C z))=core b (y-z) ∧
    (evalRingHom y).mapMatrix (adjCore (C b.1,C b.2) (X-C z))=adjCore b (y-z) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [core,adjCore]

theorem corner_eval (c : K) (y : ℝ) :
    (evalRingHom y).mapMatrix ((polyCorner c).forward X)=c.forward y ∧
    (evalRingHom y).mapMatrix ((polyCorner c).backward X)=c.backward y := by
  constructor <;> simp only [polyCorner,Corner.forward,Corner.backward,polyRod,polyFrame,Frame.block,Frame.adj,
    map_mul,constant_matrix,(core_eval _ _ _).1,(core_eval _ _ _).2]

theorem product_eval (xs : List K) (y : ℝ) :
    (evalRingHom y).mapMatrix (forwardProduct (xs.map polyCorner) X)=forwardProduct xs y ∧
    (evalRingHom y).mapMatrix (backwardProduct (xs.map polyCorner) X)=backwardProduct xs y := by
  induction xs with
  | nil => simp [-RingHom.mapMatrix_apply]
  | cons c xs ih => simp [map_mul,ih,(corner_eval c y).1,(corner_eval c y).2,-RingHom.mapMatrix_apply]

def polyMixed (l r : List K) (a b : R) : SameSide.Mat (ℝ[X]) :=
  -(C.mapMatrix a.inv*backwardProduct (l.map polyCorner) X*C.mapMatrix infinityForm*
    (forwardProduct (r.map polyCorner) X)ᵀ*(C.mapMatrix b.inv)ᵀ)

def rawMixed (l r : List K) (a b : R) (y : ℝ) : M :=
  -(a.inv*backwardProduct l y*infinityForm*(forwardProduct r y)ᵀ*b.invᵀ)

theorem polyMixed_eval (l r : List K) (a b : R) (y : ℝ) (i j : Fin 3) :
    (polyMixed l r a b i j).eval y=rawMixed l r a b y i j := by
  have trans (A : SameSide.Mat (ℝ[X])) : (evalRingHom y).mapMatrix Aᵀ=((evalRingHom y).mapMatrix A)ᵀ := rfl
  have e : (evalRingHom y).mapMatrix (polyMixed l r a b)=rawMixed l r a b y := by
    simp only [polyMixed,rawMixed,map_neg,map_mul,trans,constant_matrix,(product_eval _ y).1,(product_eval _ y).2]
  exact congrArg (fun A : M => A i j) e

theorem normalized_mixed (l r : List K) (a b : R) (y : ℝ) :
    mixed l r a b y=(poleFactors (l++r) y)⁻¹ • rawMixed l r a b y := by
  simp [mixed,paired,central,rawMixed,forward,backward,poleFactors_append,Matrix.transpose_mul,
    smul_smul,Matrix.mul_assoc,mul_comm]

def padded (l mid r : List K) (a b : R) (i j : Fin 3) : ℝ[X] :=
  polyMixed l r a b i j*((mid.map fun c => X-C c.atY).prod)

theorem padded_eval (l mid r : List K) (a b : R) (i j : Fin 3) (y : ℝ) :
    (padded l mid r a b i j).eval y=rawMixed l r a b y i j*poleFactors mid y := by
  have e : ((mid.map fun c => X-C c.atY).prod : ℝ[X]).eval y=poleFactors mid y := by
    induction mid with
    | nil => simp
    | cons c cs ih => simp [ih]
  simp [padded,polyMixed_eval,e]

theorem denominator_all (d : Data) (h : Signed d) (y : ℝ) :
    (nodeProduct d.nodes).eval y=poleFactors d.corners y := by
  rw [nodeProduct,Lagrange.eval_nodal,Data.nodes,List.prod_toFinset _ (nodes_distinct d h)]
  simp [poleFactors,List.map_map,Function.comp_def]

theorem outside_mixed (d : Data) (h : Signed d) (l mid r : List K) (a b : R) (i j : Fin 3)
    (cut : d.corners=l++mid++r) {y : ℝ} (hy : y∉d.nodes) :
    fraction d.nodes (padded l mid r a b i j) y=mixed l r a b y i j := by
  have allnz : poleFactors d.corners y≠0 := (denominator_all d h y).symm ▸ nodal_nonzero _ hy
  rw [cut,poleFactors_append,poleFactors_append] at allnz
  have md : poleFactors mid y≠0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp allnz).1).2
  rw [fraction,denominator_all d h,padded_eval,cut,poleFactors_append,poleFactors_append,normalized_mixed,
    poleFactors_append]
  simp only [Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
  field_simp [md]

#print axioms outside_mixed
end
end VacuumBlackHoles.GeneralTransfer
