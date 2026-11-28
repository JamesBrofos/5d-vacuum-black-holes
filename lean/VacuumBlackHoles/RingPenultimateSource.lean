import VacuumBlackHoles.RingTimeJumpFactor
import VacuumBlackHoles.RingPenultimateHorizon

/-! Every entry of the penultimate residue in the one-sided time and
angular Gram rows, in the supplied finite frames. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix GeneralTransfer TimeJump
open scoped Matrix

def Data.penultimateColumn (p : Data) : Fin 3→ℝ :=
  ![-p.last.upper.1,column p.last 1/p.last.length,1]

private def transportLast (p : Data) := p.right.inv*backwardProduct [p.terminal] p.Y*p.last.basis

private theorem last_column_eval (p : Data) (h : Signed p) :
    (p.rows p.Y*transportLast p) *ᵥ nativeColumn p.last.lower = p.delta p.Y • p.penultimateColumn := by
  let δ := p.delta p.Y
  let C : M := !![-δ,0,0;0,1,0;0,p.m,p.t]
  have n := signed_last p h
  have dist : δ= -p.last.length := by change p.Y-p.Z= _;rw [(upper_positions p).1];ring
  have nz : δ≠0 := by rw [dist];exact neg_ne_zero.mpr n.positive.ne'
  have pre : p.rows p.Y*adjCore p.right.lower δ*p.right.inv=C := by
    ext i j;fin_cases i <;> fin_cases j <;>
      simp [C,Data.rows,Data.right,adjCore,Matrix.mul_apply,Fin.sum_univ_three] <;>
      dsimp only [δ] at * <;> field_simp [nz]
    all_goals ring
  have mat : p.rows p.Y*transportLast p=C*p.last.basis*core p.last.upper δ := by
    change p.rows p.Y*(p.right.inv*backwardProduct [p.terminal] p.Y*p.last.basis)=_
    rw [backward_cons,backward_nil,Matrix.one_mul]
    change p.rows p.Y*(p.right.inv*(p.right.adj p.right.lower δ*p.last.block p.last.upper δ)*p.last.basis)=_
    simp only [Frame.adj,Frame.block,Matrix.mul_assoc]
    rw [n.frame.inv_basis,Matrix.mul_one]
    rw [←Matrix.mul_assoc p.right.inv p.right.basis,(right_axial p).inv_basis,Matrix.one_mul]
    simp only [←Matrix.mul_assoc,pre]
  have c : p.last.basis *ᵥ (core p.last.upper δ *ᵥ nativeColumn p.last.lower)=
      -(column p.last) := by
    funext i
    simp [nativeColumn,n.gauge,core,Matrix.mulVec,dotProduct,Fin.sum_univ_three,column,dist]
    ring
  rw [mat,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,c]
  have row := axial_pairing p.last n
  simp [generator,dotProduct,Fin.sum_univ_three,n.frame.inv_lower.2] at row
  ext i
  fin_cases i <;> simp [C,Data.penultimateColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    time_column p.last n,dist,Data.m,Data.t,show p.delta p.Y = -p.last.length from dist] <;>
    field_simp [n.positive.ne']
  all_goals first | solve | ring | linear_combination -row

set_option maxHeartbeats 600000 in
theorem penultimate_gram_pole (p : Data) (h : Signed p) :
    p.gramPole p.Y=p.penultimateLower • poleSquare p.penultimateColumn := by
  let δ := p.delta p.Y
  let W := p.rows p.Y
  let B := transportLast p
  let N := numerator p.before [p.terminal] p.last p.Y
  let r := p.penultimateLower
  let D := p.den p.Y
  have n := signed_last p h
  have dist : δ= -p.last.length := by change p.Y-p.Z= _;rw [(upper_positions p).1];ring
  have nz : δ≠0 := by rw [dist];exact neg_ne_zero.mpr n.positive.ne'
  have preCut := before_penultimate p
  have term : ∀ k∈[p.terminal],validCorner k := by
    intro k hk;have kEq : k=p.terminal := by simpa using hk
    exact kEq ▸ ⟨n.frame.valid,(right_axial p).valid⟩
  have good (k : K) (hk : k∈p.before) := all_valid p h k (List.mem_append_left [p.terminal] hk)
  have sym := numerator_symmetric p.before [p.terminal] p.last p.Y good h.symmetry
  have phys := lower_residue p.beforePenultimate p.penultimate [p.terminal] n.frame.valid
    (show (numerator (p.beforePenultimate++[p.penultimate]) [p.terminal] p.last p.Y).IsSymm by rw [←preCut];exact sym)
  have den := (denominator_split p h _ _ _ (penultimate_cut p)).1
  have lower : D⁻¹ • N=r • poleSquare (nativeColumn p.last.lower) := by
    change (p.den p.Y)⁻¹ • numerator p.before [p.terminal] p.last p.Y=_
    rw [show p.den p.Y=_ from den,preCut]
    exact phys
  have shift := lower_transport_congruence p.beforePenultimate p.penultimate [p.terminal] p.right p.Y n.frame.valid term
  have trans : B*N*Bᵀ=δ^2 • p.rightNum p.Y := by
    simp only [show p.penultimate.right=p.last by rfl,←preCut,poleFactors_cons,poleFactors_nil,mul_one,
      show p.terminal.atY=p.Z by rfl] at shift
    exact shift
  have left : W*(B*(D⁻¹ • N)*Bᵀ)*Wᵀ=δ^2 • p.gramPole p.Y := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,trans,smul_smul,Data.gramPole,
      gram_congruence p h p.Y nz,W,D]
    rw [mul_comm]
  rw [lower] at left
  have congruence (A : M) (v : Fin 3→ℝ) : A*poleSquare v*Aᵀ=poleSquare (A *ᵥ v) :=
    FiveRod.OuterGram.square_congruence A v
  simp only [Matrix.mul_smul,Matrix.smul_mul,congruence,Matrix.mulVec_mulVec] at left
  have v := last_column_eval p h
  change (W*B) *ᵥ nativeColumn p.last.lower=δ • p.penultimateColumn at v
  rw [v] at left
  ext i j
  have entry := congrArg (fun X : M => X i j) left
  simp only [Matrix.smul_apply,smul_eq_mul,poleSquare,Pi.smul_apply] at entry ⊢
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  linear_combination -entry

#print axioms penultimate_gram_pole
end
end VacuumBlackHoles.SameSide.Chain
