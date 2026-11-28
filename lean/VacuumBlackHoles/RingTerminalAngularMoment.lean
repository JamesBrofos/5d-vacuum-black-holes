import VacuumBlackHoles.RingTerminalAngularSites

/-! Contract the full native spatial moment against the affine dependence
at the lower horizon point and at the penultimate point. -/
namespace VacuumBlackHoles.GeneralTransfer.TerminalAngular
noncomputable section
open Matrix SameSide SameSide.Chain GeneralGram GeneralGram.Indexed Finset
open scoped Matrix BigOperators

def coefficients (Y e k l t c x : ℝ) : Vec := ![t*(x-Y),-k*t*c-l*(x-Y),k*t*(Y+e-x)]

def bilinear (A : M) (u v : Vec) := u ⬝ᵥ (A*ᵥv)

private theorem bilinear_sum (n : ℕ) (A : ℕ→M) (u v : Vec) :
    bilinear (∑ i∈range n,A i) u v = ∑ i∈range n,bilinear (A i) u v := by
  induction n with
  | zero => simp [bilinear]
  | succ n ih =>
    simp only [sum_range_succ, bilinear, Matrix.add_mulVec,dotProduct_add] at *
    rw [ih]

theorem square_contraction {ι : Type*} (g : Fin 3→ι) (a b : ι→ℝ) (u v : Vec) (A B : ℝ) :
    bilinear ((square A a-square B b).submatrix g g) u v =
    A*(u ⬝ᵥ (a ∘ g))*(v ⬝ᵥ (a ∘ g))-B*(u ⬝ᵥ (b ∘ g))*(v ⬝ᵥ (b ∘ g)) := by
  simp [bilinear,dotProduct,Matrix.mulVec,Fin.sum_univ_three,square_entry]
  ring

theorem limit_form (Y e k l t c : ℝ) (unit : t^2=1) :
    let u := coefficients Y e k l t c 0
    let v := coefficients Y e k l t c Y
    let m : Vec := ![k,0,1]
    let n : Vec := ![l,t,0]
    (u ⬝ᵥ m)*(v ⬝ᵥ m)-(u ⬝ᵥ n)*(v ⬝ᵥ n)=k^2*(e^2-c^2) := by
  simp [coefficients,dotProduct,Fin.sum_univ_three]
  linear_combination (k^2*e^2-k^2*c^2*(1+t^2))*unit

theorem at_last (Y e k l t c c2 q : ℝ) (ep : 0<e) (tu : t^2=1) (tc : t*c2=e) :
    let u := coefficients Y e k l t c 0
    let v := coefficients Y e k l t c Y
    let lo : Vec := ![0,0,1]
    let hi : Vec := ![(k*c+l*c2)/e,1,0]
    q*(u ⬝ᵥ lo)*(v ⬝ᵥ lo)-q*(u ⬝ᵥ hi)*(v ⬝ᵥ hi) =
      k^2*(Y+e)*q*(e^2-c^2)/e := by
  have c2eq : c2=t*e := by linear_combination t*tc-c2*tu
  simp [coefficients,dotProduct,Fin.sum_univ_three,c2eq]
  field_simp [ep.ne']
  linear_combination (k^2*(Y+e)*q*(e^2-c^2)-k*l*Y*q*c*e*t)*tu

theorem at_open (Y e k l t c x w : ℝ) (a : Vec) (x0 : 0≤x) (xY : x<Y)
    (wx : x≠0 → 0≤w) (H : relation Y e k l t c x (a 0) (a 1) (a 2)=0) :
    w*(coefficients Y e k l t c 0 ⬝ᵥ a)*(coefficients Y e k l t c Y ⬝ᵥ a) ≤ 0 := by
  let d := t*a 0-l*a 1-k*t*a 2
  have read (y : ℝ) : coefficients Y e k l t c y ⬝ᵥ a=(y-x)*d := by
    simp [coefficients,dotProduct,Fin.sum_univ_three]
    unfold d relation at *
    linarith only [H]
  rw [read,read]
  by_cases z : x=0
  · simp [z]
  · have n := mul_nonpos_of_nonneg_of_nonpos (wx z)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr x0)
        (mul_nonneg (sub_pos.mpr xY).le (sq_nonneg d)))
    linarith only [n]

def endSlot (d : GeneralTransfer.Data) (i : Fin (d.rightAxes.length+1)) : RawSlot d := Sum.inr i.succ

theorem raw_contraction (d : GeneralTransfer.Data) (h : Signed d) (g : Fin 3→RawSlot d)
    (sp : ∀ i,Spatial d (g i)) (u v : Vec) :
    (∑ i∈range d.corners.length, bilinear ((rawPole d i).submatrix g g) u v) =
      (u ⬝ᵥ (fun i => (rodAt d (position d (g i))).inv 2 1))*
        (v ⬝ᵥ (fun i => (rodAt d (position d (g i))).inv 2 1))-
      (u ⬝ᵥ (fun i => (rodAt d (position d (g i))).inv 2 2))*
        (v ⬝ᵥ (fun i => (rodAt d (position d (g i))).inv 2 2)) := by
  have entries := (raw_node_sum d).trans (original_poleMoment d h)
  have sum : (∑ i∈range d.corners.length,(rawPole d i).submatrix g g)=
      (rodSources d).infinity.submatrix g g := by
    ext a b
    simpa [Matrix.sum_apply] using congrArg (fun M : Matrix (RawSlot d) (RawSlot d) ℝ => M (g a) (g b)) entries
  have entry (a b : Fin 3) := infinity_entry d (g a) (g b)
  rw [←bilinear_sum,sum]
  simp [bilinear,Matrix.mulVec,dotProduct,Fin.sum_univ_three,entry,
    fun i => (spatial_coords d (sp i)).1,fun i => (spatial_coords d (sp i)).2.1,
    fun i => (spatial_coords d (sp i)).2.2.1,fun i => (spatial_coords d (sp i)).2.2.2]
  ring

end
end VacuumBlackHoles.GeneralTransfer.TerminalAngular
