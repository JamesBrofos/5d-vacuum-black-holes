import VacuumBlackHoles.GeneralTransferCollected

/-! Changing complementary generators preserves the cleared transfer products
and the native 22-entry if lengths and physical jumps agree, and the two
physical generator rows differ only by orientation. No pole is divided out. -/
namespace VacuumBlackHoles.GeneralTransfer.FrameChange
noncomputable section
open SameSide Matrix
open scoped Matrix

structure Equivalent (a b : R) : Prop where
  source : a.toFrame.Valid ∧ a.lower = (0,0)
  target : b.toFrame.Valid ∧ b.lower = (0,0)
  length : a.length = b.length
  jump : forwardJump a = forwardJump b

theorem Equivalent.refl (a : R) (valid : a.toFrame.Valid) (gauge : a.lower = (0,0)) :
    Equivalent a a := ⟨⟨valid,gauge⟩,⟨valid,gauge⟩,rfl,rfl⟩

def forwardGroup (z : ℝ) : List R → ℝ → M
  | [],_ => 1
  | a::xs,y => (a.block a.lower (y-z)*a.adj a.upper (y-(z+a.length))) *
      forwardGroup (z+a.length) xs y

theorem forward_one (z y : ℝ) (a : R) (va : a.toFrame.Valid) (gauge : a.lower=(0,0)) :
    a.block a.lower (y-z)*a.adj a.upper (y-(z+a.length)) =
      (y-(z+a.length)) • (1:M) + forwardJump a := by
  have coreEq : core (0,0) (y-z)*adjCore a.upper (y-(z+a.length))=
      (y-(z+a.length)) • (1:M)-Chain.jumpCore a.upper a.length := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [core,adjCore,Chain.jumpCore]
    ring
  simp only [Frame.block,Frame.adj,gauge,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc a.inv a.basis,va.2,Matrix.one_mul,←Matrix.mul_assoc (core _ _) (adjCore _ _),coreEq]
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,va.1,forwardJump,Chain.jump,Matrix.mul_assoc]
  rw [sub_eq_add_neg]

theorem grouped_forward (z : ℝ) (a : R) (xs : List R) (b : R) (y : ℝ) :
    forwardProduct (junctions z a (xs++[b])) y =
      a.adj a.upper (y-z)*forwardGroup z xs y*b.block b.lower (y-Chain.lastY z xs) := by
  induction xs generalizing z a with
  | nil => simp [junctions,Chain.lastY,forwardGroup,Corner.forward]
  | cons c xs ih =>
    simp only [List.cons_append,junctions,forward_cons,ih,Chain.lastY,forwardGroup,Corner.forward,Matrix.mul_assoc]

theorem equal_groups {xs ys : List R} (links : List.Forall₂ Equivalent xs ys) (z y : ℝ) :
    Chain.lastY z xs = Chain.lastY z ys ∧ forwardGroup z xs y = forwardGroup z ys y ∧
    Chain.grouped z xs y = Chain.grouped z ys y := by
  induction links generalizing z with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons a b xs ys link _ ih =>
    obtain ⟨length,fw,bw⟩ := ih (z+b.length)
    have jumps : Chain.jump a = Chain.jump b := neg_injective link.jump
    simp only [Chain.lastY,forwardGroup,Chain.grouped]
    rw [forward_one z y a link.source.1 link.source.2, forward_one z y b link.target.1 link.target.2,
      Chain.collected_one a link.source.1 link.source.2, Chain.collected_one b link.target.1 link.target.2,
      link.length,link.jump,jumps,length,fw,bw]
    exact ⟨rfl,rfl,rfl⟩

theorem equal_products {xs ys : List R} (links : List.Forall₂ Equivalent xs ys) (z : ℝ) (a b : R) (y : ℝ) :
    forwardProduct (junctions z a (xs++[b])) y = forwardProduct (junctions z a (ys++[b])) y ∧
    backwardProduct (junctions z a (xs++[b])) y = backwardProduct (junctions z a (ys++[b])) y := by
  obtain ⟨len,fw,bw⟩ := equal_groups links z y
  simp only [grouped_forward,Chain.backward_grouped,len,fw,bw,and_self]

private theorem scaled_mul (A B T : M) (σ : ℝ) (row : ∀ k, A 2 k = σ*B 2 k) (j : Fin 3) :
    (A*T) 2 j = σ*(B*T) 2 j := by
  simp [Matrix.mul_apply,Fin.sum_univ_three,row]
  ring

private theorem scale_after_adj (a b : R) (fa fb : ℝ×ℝ) (x : ℝ) (A : M) (σ : ℝ)
    (va : a.toFrame.Valid) (vb : b.toFrame.Valid) (row : ∀ k, a.inv 2 k = σ*b.inv 2 k)
    (j : Fin 3) : (a.inv*a.adj fa x*A) 2 j = σ*(b.inv*b.adj fb x*A) 2 j :=
  scaled_mul _ _ A σ (fun i => by
    rw [native_adj_row a fa x va,native_adj_row b fb x vb,row]) j

theorem equal_left_row {xs ys : List R} (links : List.Forall₂ Equivalent xs ys) (z : ℝ)
    (L a b : R) (y σ : ℝ) (va : a.toFrame.Valid) (vb : b.toFrame.Valid)
    (row : ∀ k, a.inv 2 k = σ*b.inv 2 k) (j : Fin 3) :
    (a.inv*backwardProduct (junctions z L (xs++[a])) y) 2 j =
      σ*(b.inv*backwardProduct (junctions z L (ys++[b])) y) 2 j := by
  obtain ⟨len,_,bw⟩ := equal_groups links z y
  simp only [Chain.backward_grouped,len,bw,Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using
    scale_after_adj a b a.lower b.lower (y-Chain.lastY z ys)
      (Chain.grouped z ys y*L.block L.upper (y-z)) σ va vb row j

theorem equal_right_row {xs ys : List R} (links : List.Forall₂ Equivalent xs ys) (z : ℝ)
    (a b outer : R) (y σ : ℝ) (va : a.toFrame.Valid) (vb : b.toFrame.Valid)
    (row : ∀ k, a.inv 2 k = σ*b.inv 2 k) (j : Fin 3) :
    (a.inv*forwardProduct (junctions z a (xs++[outer])) y) 2 j =
      σ*(b.inv*forwardProduct (junctions z b (ys++[outer])) y) 2 j := by
  obtain ⟨len,fw,_⟩ := equal_groups links z y
  simp only [grouped_forward,len,fw,Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using
    scale_after_adj a b a.upper b.upper (y-z)
      (forwardGroup z ys y*outer.block outer.lower (y-Chain.lastY z ys)) σ va vb row j

private theorem paired_diagonal (A B A' B' T : M) (σ : ℝ) (unit : σ^2=1)
    (left : ∀ j, A 2 j = σ*A' 2 j) (right : ∀ j, B 2 j = σ*B' 2 j) :
    (A*T*Bᵀ) 2 2 = (A'*T*B'ᵀ) 2 2 := by
  rcases sq_eq_one_iff.mp unit with rfl|rfl <;>
    simp [Matrix.mul_apply,Fin.sum_univ_three,left,right]
  ring

theorem equal_diagonal {xs ys us vs : List R}
    (left : List.Forall₂ Equivalent xs ys) (right : List.Forall₂ Equivalent us vs)
    (z w : ℝ) (L a b outer : R) (y σ : ℝ) (unit : σ^2=1)
    (va : a.toFrame.Valid) (vb : b.toFrame.Valid) (row : ∀ j, a.inv 2 j=σ*b.inv 2 j) :
    numerator (junctions z L (xs++[a])) (junctions w a (us++[outer])) a y 2 2 =
    numerator (junctions z L (ys++[b])) (junctions w b (vs++[outer])) b y 2 2 := by
  have eq := paired_diagonal _ _ _ _ infinityForm σ unit
    (equal_left_row left z L a b y σ va vb row) (equal_right_row right w a b outer y σ va vb row)
  simpa only [numerator,Matrix.neg_apply,Matrix.transpose_mul,Matrix.mul_assoc,neg_inj] using eq

#print axioms equal_products
#print axioms equal_diagonal
end
end VacuumBlackHoles.GeneralTransfer.FrameChange
