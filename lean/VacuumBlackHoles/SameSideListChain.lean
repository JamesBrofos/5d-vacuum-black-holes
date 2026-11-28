import VacuumBlackHoles.SameSideGlobalCorners
import VacuumBlackHoles.SameSideMatrixPolynomials

/-! The original ordered rod product in collected reverse form, for any
number of finite rods. The node list and the affine matrix factors use the
same physical endpoint recursion. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix Polynomial
open scoped Matrix

abbrev M := SameSide.Mat ℝ
abbrev R := SameSide.Rod ℝ
abbrev K := SameSide.Corner ℝ

def lastY (z : ℝ) : List R → ℝ
  | [] => z
  | a::xs => lastY (z+a.length) xs

def lastRod (a : R) : List R → R
  | [] => a
  | b::xs => lastRod b xs

def starts (z : ℝ) : List R → List ℝ
  | [] => []
  | a::xs => z::starts (z+a.length) xs

theorem junctions_nodes (z : ℝ) (a : R) (xs : List R) :
    (junctions z a xs).map Corner.atY=starts z xs := by
  induction xs generalizing z a with
  | nil => rfl
  | cons b xs ih => simp [junctions,starts,ih]

theorem junctions_append (z : ℝ) (a : R) (xs ys : List R) :
    junctions z a (xs++ys)=junctions z a xs++junctions (lastY z xs) (lastRod a xs) ys := by
  induction xs generalizing z a with
  | nil => rfl
  | cons b xs ih => simp [junctions,lastY,lastRod,ih]

theorem starts_append (z : ℝ) (xs ys : List R) :
    starts z (xs++ys)=starts z xs++starts (lastY z xs) ys := by
  induction xs generalizing z with
  | nil => rfl
  | cons a xs ih => simp [starts,lastY,ih]

theorem lastY_append (z : ℝ) (xs ys : List R) : lastY z (xs++ys)=lastY (lastY z xs) ys := by
  induction xs generalizing z with
  | nil => rfl
  | cons a xs ih => simp [lastY,ih]

theorem starts_length (z : ℝ) (xs : List R) : (starts z xs).length=xs.length := by
  induction xs generalizing z with
  | nil => rfl
  | cons a xs ih => simp [starts,ih]

theorem lastY_value (z : ℝ) (xs : List R) : lastY z xs=z+(xs.map Rod.length).sum := by
  induction xs generalizing z with
  | nil => simp [lastY]
  | cons a xs ih => simp [lastY,ih,add_assoc]

def grouped (z : ℝ) : List R → ℝ → M
  | [],_ => 1
  | a::xs,y => grouped (z+a.length) xs y *
      (a.block a.upper (y-(z+a.length))*a.adj a.lower (y-z))

theorem grouped_append (z : ℝ) (xs ys : List R) (y : ℝ) :
    grouped z (xs++ys) y=grouped (lastY z xs) ys y*grouped z xs y := by
  induction xs generalizing z with
  | nil => simp [lastY,grouped]
  | cons a xs ih => simp [lastY,grouped,ih,Matrix.mul_assoc]

/-- In each pair the interior frame and its inverse are adjacent in (119). -/
theorem backward_grouped (z : ℝ) (a : R) (xs : List R) (terminal : R) (y : ℝ) :
    backwardProduct (junctions z a (xs++[terminal])) y =
      terminal.adj terminal.lower (y-lastY z xs)*grouped z xs y*a.block a.upper (y-z) := by
  induction xs generalizing z a with
  | nil => simp [junctions,lastY,grouped,Corner.backward]
  | cons b xs ih =>
    simp only [List.cons_append,junctions,backward_cons,ih,lastY,grouped,Corner.backward,Matrix.mul_assoc]

def jumpCore (b : ℝ × ℝ) (d : ℝ) : M := !![0,0,b.1;0,0,b.2;0,0,-d]

def jump (a : R) : M := a.basis*jumpCore a.upper a.length*a.inv

def offsets (z : ℝ) : List R → List M
  | [] => []
  | a::xs => offsets (z+a.length) xs++[jump a-z • (1:M)]

theorem offsets_append (z : ℝ) (xs ys : List R) :
    offsets z (xs++ys)=offsets (lastY z xs) ys++offsets z xs := by
  induction xs generalizing z with
  | nil => simp [lastY,offsets]
  | cons a xs ih => simp [lastY,offsets,ih,List.append_assoc]

theorem offsets_length (z : ℝ) (xs : List R) : (offsets z xs).length=xs.length := by
  induction xs generalizing z with
  | nil => rfl
  | cons a xs ih => simp [offsets,ih]

theorem collected_one (a : R) (ha : a.toFrame.Valid) (gauge : a.lower=(0,0)) (z y : ℝ) :
    a.block a.upper (y-(z+a.length))*a.adj a.lower (y-z)=(y-z) • (1:M)+jump a := by
  have e : core a.upper (y-(z+a.length))*adjCore (0,0) (y-z)=
      (y-z) • (1:M)+jumpCore a.upper a.length := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [core,adjCore,jumpCore]
    ring
  simp only [Frame.block,Frame.adj,Matrix.mul_assoc,gauge,jump]
  rw [←Matrix.mul_assoc a.inv a.basis,ha.2,Matrix.one_mul,←Matrix.mul_assoc (core _ _) (adjCore _ _),e]
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,ha.1]

theorem grouped_affine (z : ℝ) (xs : List R) (y : ℝ)
    (valid : ∀ a∈xs, a.toFrame.Valid ∧ a.lower=(0,0)) :
    grouped z xs y=((offsets z xs).map fun B => y • (1:M)+B).prod := by
  induction xs generalizing z with
  | nil => rfl
  | cons a xs ih =>
    have ha := valid a (.head _)
    rw [grouped,collected_one a ha.1 ha.2,ih _ (fun b hb => valid b (.tail _ hb)),offsets]
    simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one]
    congr 1
    module

theorem polynomial_grouped (z : ℝ) (xs : List R) (y : ℝ)
    (valid : ∀ a∈xs, a.toFrame.Valid ∧ a.lower=(0,0)) :
    (evalRingHom y).mapMatrix (polynomialMatrix (offsets z xs))=grouped z xs y := by
  rw [evaluate_matrix_product,grouped_affine _ _ _ valid]

#print axioms backward_grouped
#print axioms polynomial_grouped
end
end VacuumBlackHoles.SameSide.Chain
