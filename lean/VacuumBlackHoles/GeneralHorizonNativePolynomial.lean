import VacuumBlackHoles.GeneralHorizonNativeAlgebra
import VacuumBlackHoles.GeneralHorizonNativeFractions
import VacuumBlackHoles.GeneralTransferPolynomial

/-! The normalized shifted horizon matrix as a polynomial over the exterior
node product. Its two physical horizon poles cancel entrywise. -/
namespace VacuumBlackHoles.GeneralHorizonNative
noncomputable section
open Matrix Polynomial Finset General GeneralTransfer SameSide
open scoped Matrix

abbrev D := GeneralTransfer.Data

def earlier (d : D) := d.firstPart.map Corner.atY
def later (d : D) := d.lastPart.map Corner.atY
def exterior (d : D) := (earlier d ++ later d).toFinset

theorem list_nodes (d : D) : d.corners.map Corner.atY = earlier d ++ d.A::d.B::later d := by
  rw [corners_horizon,afterH_start];simp [earlier,later,GeneralTransfer.Data.horizonLower,
    GeneralTransfer.Data.horizonUpper]

theorem node_set (d : D) : d.nodes=insert d.A (insert d.B (exterior d)) := by
  ext x;simp [GeneralTransfer.Data.nodes,list_nodes,exterior]

theorem ordered (d : D) (h : Signed d) : d.A<d.B := lt_add_of_pos_right _ h.horizon

theorem exterior_split (d : D) (h : Signed d) {x : ℝ} (hx : x∈exterior d) :
    x<d.A ∨ d.B<x := by
  have p := nodes_sorted d h
  rw [list_nodes,List.pairwise_append] at p
  have q := List.pairwise_cons.mp (List.pairwise_cons.mp p.2.1).2
  rcases List.mem_append.mp (List.mem_toFinset.mp hx) with hl|hr
  · exact Or.inl (p.2.2 _ hl _ (.head _))
  · exact Or.inr (q.1 _ hr)

theorem endpoints_outside (d : D) (h : Signed d) : d.A∉exterior d ∧ d.B∉exterior d := by
  have o := ordered d h
  constructor <;> intro e <;> rcases exterior_split d h e with lt|lt <;> linarith

def beforeH (d : D) := d.firstPart++[d.horizonLower]
def native (d : D) (y : ℝ) := mixed (beforeH d) d.afterH d.H d.H y

def parameter (d : D) (y : ℝ) := (y-d.A)/d.h

def length_quotient (d : D) (y : ℝ) := (y-d.A)*(y-d.B)

theorem cut_horizon (d : D) : d.corners=beforeH d++d.afterH := by
  simpa only [beforeH,List.append_assoc,List.singleton_append] using corners_horizon d

theorem source_normalized (d : D) (y : ℝ) : native d y=(poleFactors d.corners y)⁻¹ • d.horizonNum y := by
  rw [native,mixed_diagonal,←cut_horizon];rfl

theorem source_symmetric (d : D) (h : Signed d) (y : ℝ) : (d.horizonNum y).IsSymm :=
  numerator_symmetric (beforeH d) d.afterH d.H y (fun c hc => all_valid d h c (cut_horizon d ▸ List.mem_append_left _ hc))
    (by simpa only [← cut_horizon,GeneralTransfer.Data.spectral] using h.symmetry)

def rawRows (d : D) : Matrix (Fin 2) (Fin 3) Poly :=
  !![1,0,-((X-C d.A)*C (d.j1/d.h));0,1,-((X-C d.A)*C (d.j2/d.h))]

def rawAngular (d : D) : PolyForm := rawRows d*polyMixed (beforeH d) d.afterH d.H d.H*(rawRows d)ᵀ

def evaluate {m n : Type*} (y : ℝ) (T : Matrix m n Poly) : Matrix m n ℝ :=
  fun i j => (T i j).eval y

theorem evaluate_mul {l m n : Type*} [Fintype m] (y : ℝ) (S : Matrix l m Poly) (T : Matrix m n Poly) :
    evaluate y (S*T)=evaluate y S*evaluate y T := by ext i j;simp [evaluate,Matrix.mul_apply,eval_finsetSum]

theorem rows_eval (d : D) (y : ℝ) : evaluate y (rawRows d)=shifted (spins d) (parameter d y) := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [evaluate,rawRows,shifted,spins,parameter] <;> ring

theorem raw_eval (d : D) (y : ℝ) : evaluate y (rawAngular d)=projected (d.horizonNum y) (spins d)
    (parameter d y) := by
  have num : evaluate y (polyMixed (beforeH d) d.afterH d.H d.H)=d.horizonNum y := by
    ext i j;exact polyMixed_eval _ _ _ _ _ _ _
  rw [rawAngular,evaluate_mul,evaluate_mul,show evaluate y (rawRows d)ᵀ=(evaluate y (rawRows d))ᵀ from rfl,
    rows_eval,num];rfl

theorem raw_zeros (d : D) (h : Signed d) : evaluate d.A (rawAngular d)=0 ∧ evaluate d.B (rawAngular d)=0 := by
  have valid := horizon_valid d.charges
  have lower := lower_native d.firstPart d.horizonLower d.afterH valid (source_symmetric d h d.A)
  change d.horizonNum d.A=d.horizonNum d.A 2 2 • poleSquare (nativeColumn (0,0)) at lower
  have e : d.horizonNum d.B=numerator (beforeH d) (d.horizonUpper::d.lastPart) d.H d.B := by
    rw [GeneralTransfer.Data.horizonNum,afterH_start];rfl
  have upper := upper_native (beforeH d) d.horizonUpper d.lastPart valid (e ▸ source_symmetric d h d.B)
  change numerator (beforeH d) (d.horizonUpper::d.lastPart) d.H d.B=
    _ • poleSquare (nativeColumn (d.j1,d.j2)) at upper
  rw [←e] at upper
  constructor
  · rw [raw_eval,lower,projected_square,show parameter d d.A=0 by simp [parameter],native_lower_annihilated]
    ext i j;simp [outer,Matrix.vecMulVec]
  · rw [raw_eval,upper,projected_square,show parameter d d.B=1 by simp [parameter,GeneralTransfer.Data.B,h.horizon.ne']]
    change _ • outer (shifted (spins d) 1 *ᵥ nativeColumn (spins d 0,spins d 1))=0
    rw [native_upper_annihilated];ext i j;simp [outer,Matrix.vecMulVec]

theorem raw_divisible (d : D) (h : Signed d) (i j : Fin 2) :
    (X-C d.A)*(X-C d.B) ∣ rawAngular d i j := by
  classical
  have zeros := raw_zeros d h
  have hd := nodal_divisor ({d.A,d.B} : Finset ℝ) (rawAngular d i j) (by
    intro x hx;rcases mem_insert.mp hx with rfl|hx
    · exact congrArg (fun f : Form => f i j) zeros.1
    · have eq := mem_singleton.mp hx;subst x;exact congrArg (fun f : Form => f i j) zeros.2)
  simpa [nodeProduct,Lagrange.nodal,(ordered d h).ne] using hd

def reduced (d : D) (h : Signed d) : PolyForm := fun i j => Classical.choose (raw_divisible d h i j)

theorem reduced_eval (d : D) (h : Signed d) (y : ℝ) :
    evaluate y (rawAngular d)=length_quotient d y • evaluate y (reduced d h) := by
  ext i j
  have e := congrArg (fun f : Poly => f.eval y) (Classical.choose_spec (raw_divisible d h i j))
  simpa [evaluate,length_quotient,reduced] using e

def angularValue (d : D) (h : Signed d) (y : ℝ) : Form :=
  ((nodeProduct (exterior d)).eval y)⁻¹ • evaluate y (reduced d h)

theorem den_factored (d : D) (h : Signed d) (y : ℝ) :
    poleFactors d.corners y=length_quotient d y * (nodeProduct (exterior d)).eval y := by
  obtain ⟨ha,hb⟩ := endpoints_outside d h
  rw [←denominator_all d h,node_set]
  simp [nodeProduct,Lagrange.eval_nodal,ha,hb,(ordered d h).ne,length_quotient,mul_assoc]

theorem normalized_angular (d : D) (h : Signed d) {y : ℝ} (hy : y∉d.nodes) :
    angularValue d h y=projected (native d y) (spins d) (parameter d y) := by
  have absent := hy
  rw [node_set] at absent
  have no : y≠d.A ∧ y≠d.B := ⟨fun e => absent (e ▸ mem_insert_self _ _),
    fun e => absent (e ▸ mem_insert_of_mem (mem_insert_self _ _))⟩
  have nz : length_quotient d y≠0 := mul_ne_zero (sub_ne_zero.mpr no.1) (sub_ne_zero.mpr no.2)
  rw [source_normalized,projected,Matrix.mul_smul,Matrix.smul_mul,←projected,←raw_eval,reduced_eval d h,
    smul_smul,den_factored d h]
  simp [angularValue,nz,mul_comm]

#print axioms raw_zeros
#print axioms normalized_angular
end
end VacuumBlackHoles.GeneralHorizonNative
