import VacuumBlackHoles.RingReversalSigned
import VacuumBlackHoles.RingEndpointTimeRows

/-! Reflection transports the entire exterior time measure, including
every interior atom of either finite axis list. -/
namespace VacuumBlackHoles.GeneralTransfer.Reversal
noncomputable section
open SameSide Matrix Finset GeneralGram.Indexed
open scoped Matrix

private theorem path_nodes {Z : ℝ} {a b : Pair} (p : Path Z a b) :
    p.back.map Corner.atY=(p.old.map Corner.atY).map (Z-·) := by
  induction p with
  | nil => rfl
  | cons z t ih => simp [Path.back,Path.old,ih]

private theorem path_eps {Z : ℝ} {a b : Pair} (p : Path Z a b) :
    p.eps=(-1:ℝ)^p.old.length := by
  induction p with
  | nil => simp [Path.eps,Path.old]
  | cons z t ih => simp [Path.eps,Path.old,ih,pow_succ]

theorem reflected_nodes (d : Data) (h : Signed d) :
    (mirror d).nodes=d.nodes.image (d.Z-·) := by
  change (((mirror d).corners.map Corner.atY).toFinset)=_
  rw [←path_new d h,List.map_reverse,List.toFinset_reverse,path_nodes,path_old]
  ext w
  simp only [List.mem_toFinset,List.mem_map,mem_image,Data.nodes]

private theorem native_time_values (d : Data) (y : ℝ) :
    (leftTimePoly d).eval y=forwardProduct d.corners y 0 0 ∧
    (rightTimePoly d).eval y=backwardProduct d.corners y 0 0 := by
  simp only [leftTimePoly,rightTimePoly,padded_eval,poleFactors_nil,mul_one,rawMixed,
    backward_nil,forward_nil]
  generalize forwardProduct d.corners y=F
  generalize backwardProduct d.corners y=G
  constructor <;> simp [Data.L,leftRod,Data.right,infinityForm,Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three]

private theorem exterior_time_turn (d : Data) (G : M) :
    (swap*(rightEnd d).H*G*(leftEnd d).H*swap) 0 0=G 0 0 := by
  simp [rightEnd,leftEnd,ofFlip,turn,gaugeTurn,Data.L,Data.right,leftRod,swap,Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three]

theorem reflected_time_polynomial (d : Data) (h : Signed d) (y : ℝ) :
    (leftTimePoly (mirror d)).eval (d.Z-y)=(-1:ℝ)^d.corners.length*(rightTimePoly d).eval y := by
  have eq := ((path d h).products y).1
  rw [path_old,path_new,path_eps,path_old] at eq
  rw [(native_time_values _ _).1,(native_time_values _ _).2,eq,Matrix.smul_apply,smul_eq_mul,exterior_time_turn]

/-- At corresponding simple poles reflection changes the sign of the
Laurent residue. Its positive exterior time weight therefore agrees. -/
theorem reflected_time_pole (d : Data) (h : Signed d) {y : ℝ} (hy : y∈d.nodes) :
    rightPressureWeight (mirror d) (d.Z-y)=leftPressureWeight d y := by
  let f := fun y : ℝ => d.Z-y
  have inj : Function.Injective f := by intro a b eq;dsimp [f] at eq;linarith only [eq]
  have e : ((mirror d).nodes).erase (f y)=(d.nodes.erase y).image f := by
    rw [reflected_nodes d h,Finset.image_erase inj]
  have denom : (∏ w∈(mirror d).nodes.erase (f y), (f y-w))=
      (-1:ℝ)^(d.nodes.erase y).card*(∏ w∈d.nodes.erase y, (y-w)) := by
    rw [e,prod_image (fun _ _ _ _ eq => inj eq)]
    have flip (w : ℝ) : f y-f w= -(y-w) := by dsimp [f];ring
    simp only [flip,prod_neg]
  have size : (d.nodes.erase y).card+1=d.corners.length := by
    rw [card_erase_add_one hy,Data.nodes,List.toFinset_card_of_nodup (nodes_distinct d h),List.length_map]
  change -((leftTimePoly (mirror d)).eval (f y)/(∏ w∈(mirror d).nodes.erase (f y), (f y-w)))=_
  rw [show (leftTimePoly (mirror d)).eval (f y)=_ from reflected_time_polynomial d h y,denom,←size,pow_succ]
  change _=(rightTimePoly d).eval y/(∏ w∈d.nodes.erase y,(y-w))
  field_simp

theorem reflected_time_budget (d : Data) (h : Signed d) :
    leftBudget (mirror d)=rightBudget d := by
  let f := fun y : ℝ => d.Z-y
  have inj : Function.Injective f := by intro a b eq;dsimp [f] at eq;linarith only [eq]
  have setEq : leftTimeNodes (mirror d)=(rightTimeNodes d).image f := by
    ext w
    simp only [leftTimeNodes,rightTimeNodes,reflected_nodes d h,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,bound⟩
      exact ⟨y,⟨hy,by rw [(sites d).2] at bound;linarith only [bound]⟩,rfl⟩
    · rintro ⟨y,⟨hy,lt⟩,rfl⟩
      refine ⟨⟨y,hy,rfl⟩,?_⟩
      rw [(sites d).2];dsimp [f];linarith only [lt]
  unfold leftBudget rightBudget
  rw [setEq,sum_image (fun _ _ _ _ eq => inj eq)]
  apply sum_congr rfl
  intro y hy
  rw [show rightPressureWeight (mirror d) (f y)=_ from reflected_time_pole d h (mem_filter.mp hy).1,
    (sites d).2]
  dsimp only [f];ring

#print axioms reflected_time_pole
#print axioms reflected_time_budget
end
end VacuumBlackHoles.GeneralTransfer.Reversal
