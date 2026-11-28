import VacuumBlackHoles.RingZeroMomentumClassification

/-! Rodwise reflection in the doubled spectral coordinate. The third local
row stays distinguished even on the horizon where the first two are swapped. -/
namespace VacuumBlackHoles.GeneralTransfer.Reversal
noncomputable section
open SameSide Matrix
open scoped Matrix

def swap : M := !![1,0,0; 0,0,1; 0,1,0]
def localSwap : M := !![0,1,0; 1,0,0; 0,0,1]
def gaugeTurn (f : ℝ × ℝ) : M := !![1,0,-f.1; 0,1,-f.2; 0,0,-1]
def turn (a : R) (f : ℝ × ℝ) := a.basis * gaugeTurn f * a.inv

local macro "entries" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
  simp [Matrix.mul_apply,Fin.sum_univ_three,swap,localSwap,gaugeTurn,core,adjCore,Chain.jumpCore]
  <;> ring))

@[simp] theorem swap_sq : swap*swap=1 := by entries
@[simp] theorem localSwap_sq : localSwap*localSwap=1 := by entries
@[simp] theorem swap_transpose : swapᵀ=swap := by entries
@[simp] theorem gaugeTurn_sq (f : ℝ × ℝ) : gaugeTurn f*gaugeTurn f=1 := by entries
theorem core_flip (f b : ℝ × ℝ) (x : ℝ) : core (f-b) (-x)=core b x*gaugeTurn f := by entries
theorem adj_flip (f b : ℝ × ℝ) (x : ℝ) : adjCore (f-b) (-x)=-(gaugeTurn f*adjCore b x) := by entries

def axis (a : R) : R := ⟨⟨swap*a.basis,a.inv*swap⟩,a.length,a.lower,a.upper⟩
def permute (a : R) : R :=
  ⟨⟨a.basis*localSwap,localSwap*a.inv⟩,a.length,a.lower.swap,a.upper.swap⟩
def mirror (d : Data) : Data :=
  ⟨d.j2,d.j1,d.w2,d.w1,d.rightAxes.reverse.map axis,d.leftAxes.reverse.map axis⟩

private theorem core_permute (b : ℝ × ℝ) (x : ℝ) :
    localSwap*core b.swap x*localSwap=core b x := by entries
private theorem adj_permute (b : ℝ × ℝ) (x : ℝ) :
    localSwap*adjCore b.swap x*localSwap=adjCore b x := by entries
private theorem jump_permute (b : ℝ × ℝ) (x : ℝ) :
    localSwap*Chain.jumpCore b.swap x*localSwap=Chain.jumpCore b x := by entries

theorem permute_block (a : R) (b : ℝ × ℝ) (x : ℝ) :
    (permute a).block b.swap x=a.block b x := by
  change (a.basis*localSwap)*core b.swap x*(localSwap*a.inv)=_
  calc
    _ = a.basis*(localSwap*core b.swap x*localSwap)*a.inv := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [core_permute];rfl
theorem permute_adj (a : R) (b : ℝ × ℝ) (x : ℝ) :
    (permute a).adj b.swap x=a.adj b x := by
  change (a.basis*localSwap)*adjCore b.swap x*(localSwap*a.inv)=_
  calc
    _ = a.basis*(localSwap*adjCore b.swap x*localSwap)*a.inv := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [adj_permute];rfl
theorem permute_jump (a : R) : forwardJump (permute a) = forwardJump a := by
  change -((a.basis*localSwap)*Chain.jumpCore a.upper.swap a.length*(localSwap*a.inv))=_
  congr 1
  calc
    _ = a.basis*(localSwap*Chain.jumpCore a.upper.swap a.length*localSwap)*a.inv := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [jump_permute];rfl

theorem jump_axis (a : R) : forwardJump (axis a)=swap*forwardJump a*swap := by
  simp [forwardJump,Chain.jump,axis,Matrix.mul_assoc]

@[simp] theorem mirror_h (d : Data) : (mirror d).h = d.h := by
  simp [mirror,Data.h,Data.charges,SameSide.Data.h];ring
theorem mirror_horizon (d : Data) : (mirror d).H=permute (axis d.H) := by
  unfold Data.H Data.charges SameSide.Data.horizon
  congr 1
  · congr 1 <;> (dsimp [permute,axis,mirror]; entries)
  · exact mirror_h d

theorem sum_conjugate (xs : List M) : (xs.map (fun x => swap*x*swap)).sum=swap*xs.sum*swap := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Matrix.mul_add,Matrix.add_mul]
theorem mirror_jump (d : Data) : (mirror d).totalJump=swap*d.totalJump*swap := by
  simp only [Data.totalJump,Data.finite,List.map_append,List.map_cons,
    List.sum_append,List.sum_cons,mirror_horizon,permute_jump,jump_axis]
  simp only [mirror,List.map_map,Function.comp_def,jump_axis,Matrix.mul_add,
    Matrix.add_mul]
  have one (xs : List R) :
      (xs.reverse.map (fun x => swap*forwardJump x*swap)).sum=swap*(xs.map forwardJump).sum*swap := by
    rw [List.map_reverse,List.sum_reverse,←sum_conjugate,List.map_map]
    rfl
  rw [one,one]
  abel

def flip (a : R) (f : ℝ × ℝ) : R :=
  ⟨(axis a).toFrame,a.length,f-a.upper,f-a.lower⟩

theorem flip_axis (a : R) (zero : a.lower=(0,0)) : flip a a.upper=axis a := by
  simp [flip,axis,zero,show (0 : ℝ × ℝ)=(0,0) by rfl]

/-- A matched pair of native rods. The turn matrix is expressed in the old
global frame and the last inverse-frame row links the two native readings. -/
structure Pair where
  old : R
  newRod : R
  H : M
  sq : H*H=1
  row : ∀ j, newRod.inv 2 j=(old.inv*swap) 2 j
  negrow : ∀ j, (old.inv*H) 2 j= -old.inv 2 j
  len : newRod.length=old.length
  blockLower : ∀ x,newRod.block newRod.lower (-x)=swap*old.block old.upper x*H*swap
  blockUpper : ∀ x,newRod.block newRod.upper (-x)=swap*old.block old.lower x*H*swap
  adjLower : ∀ x,newRod.adj newRod.lower (-x)= -(swap*H*old.adj old.upper x*swap)
  adjUpper : ∀ x,newRod.adj newRod.upper (-x)= -(swap*H*old.adj old.lower x*swap)

theorem cancel (A B : M) (v : A*B=1) (X : M) : A*(B*X)=X := by rw [←Matrix.mul_assoc,v,Matrix.one_mul]

def ofFlip (a : R) (f : ℝ × ℝ) (v : a.toFrame.Valid) : Pair where
  old := a
  newRod := flip a f
  H := turn a f
  sq := by
    calc
      _ = a.basis*(gaugeTurn f*((a.inv*a.basis)*gaugeTurn f))*a.inv := by simp [turn,Matrix.mul_assoc]
      _ = 1 := by rw [v.2,Matrix.one_mul,gaugeTurn_sq,Matrix.mul_one,v.1]
  row _ := rfl
  negrow j := by
    have id : a.inv*turn a f=gaugeTurn f*a.inv := by
      rw [turn,←Matrix.mul_assoc,←Matrix.mul_assoc,v.2,Matrix.one_mul]
    rw [id]
    simp [gaugeTurn,Matrix.mul_apply,Fin.sum_univ_three]
  len := rfl
  blockLower x := by
    change (swap*a.basis)*core (f-a.upper) (-x)*(a.inv*swap)=_
    rw [core_flip]
    unfold Frame.block turn
    simp only [Matrix.mul_assoc,cancel _ _ v.2]
  blockUpper x := by
    change (swap*a.basis)*core (f-a.lower) (-x)*(a.inv*swap)=_
    rw [core_flip]
    unfold Frame.block turn
    simp only [Matrix.mul_assoc,cancel _ _ v.2]
  adjLower x := by
    change (swap*a.basis)*adjCore (f-a.upper) (-x)*(a.inv*swap)=_
    rw [adj_flip]
    unfold Frame.adj turn
    simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,cancel _ _ v.2]
  adjUpper x := by
    change (swap*a.basis)*adjCore (f-a.lower) (-x)*(a.inv*swap)=_
    rw [adj_flip]
    unfold Frame.adj turn
    simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,cancel _ _ v.2]

def Pair.permuted (p : Pair) : Pair where
  old := p.old
  newRod := permute p.newRod
  H := p.H
  sq := p.sq
  row j := by
    change (localSwap*p.newRod.inv) 2 j=_
    simpa [localSwap,Matrix.mul_apply,Fin.sum_univ_three] using p.row j
  negrow := p.negrow
  len := p.len
  blockLower x := (permute_block _ _ _).trans (p.blockLower x)
  blockUpper x := (permute_block _ _ _).trans (p.blockUpper x)
  adjLower x := (permute_adj _ _ _).trans (p.adjLower x)
  adjUpper x := (permute_adj _ _ _).trans (p.adjUpper x)

end
end VacuumBlackHoles.GeneralTransfer.Reversal
