import VacuumBlackHoles.RingExteriorAngularCofactors
import VacuumBlackHoles.GeneralTransferCollected

/-! For a horizon-first ring chart, the first finite spatial row in the
left reference frame is an explicit cofactor row of the exterior form. All
later rods drop out of its time column, including when both spins are present. -/
namespace VacuumBlackHoles.GeneralTransfer.ExteriorDual
noncomputable section
open Matrix SameSide
open scoped Matrix

private theorem first_row (p : SameSide.Data ℝ) (b : ℝ×ℝ) (a : R)
    (axis : Axial a.toFrame) (dir : a.inv 2=![0,0,1]) (y : ℝ) :
    let Q := forward (firstSteps p b a) y
    leftRow (firstSteps p b a) a 2 y= ![-Q 2 0,-p.w1*Q 2 0,Q 0 0+p.w1*Q 1 0] := by
  let l := leftRod b
  have cut : firstSteps p b a=junctions 0 l ([p.horizon]++[a]) := by simp [firstSteps,l,junctions,SameSide.Data.horizon]
  have read (j : Fin 3) := native_left_row 0 l [p.horizon] a y axis.valid j
  have act := axial_block_column axis a.lower (y-p.h)
  have c0 := act.1
  have c1 := act.2.1
  have c2 := act.2.2
  have group : forward (firstSteps p b a) y =
      (y*(y-p.h))⁻¹ • (l.adj b y*(p.horizon.block p.horizon.lower y*
      (p.horizon.adj p.horizon.upper (y-p.h)*a.block a.lower (y-p.h)))) := by
    simp [forward,firstSteps,Corner.forward,l,Matrix.mul_assoc,leftRod]
  have hor : p.horizon.length=p.h := rfl
  simp only [List.nil_append,List.cons_append,zero_add,Chain.lastY,hor,collectedB,Matrix.one_mul,
    lowerFactor,sub_zero,Matrix.mul_smul,Matrix.smul_mul,horizon_collected,Matrix.smul_apply,
    smul_eq_mul] at read
  dsimp only
  funext i
  conv_lhs => rw [leftRow,cut]
  simp only [List.cons_append,List.nil_append]
  rw [read,group]
  generalize a.block a.lower (y-p.h)=B at c0 c1 c2 ⊢
  fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct,dir,c0,c1,c2,horizonCollected,
    l,leftRod,Frame.block,Frame.adj,core,adjCore,SameSide.Data.horizon,SameSide.Data.h] <;> ring

theorem first_native_row (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1])
    {y : ℝ} (hy : y∉d.nodes) :
    let F := leftForm d y
    leftRow (GeneralGram.Indexed.beforeAt d 2) a 2 y= ![-F 0 2,-d.w1*F 0 2,F 0 0+d.w1*F 0 1] := by
  let pref := firstSteps d.charges d.L.upper a
  have n : d.firstPart=[] := by simp [GeneralTransfer.Data.firstPart,left,junctions]
  have low : d.A=0 := by simp [GeneralTransfer.Data.A,left,Chain.lastY]
  have rod : d.leftNeighbor=d.L := by simp [GeneralTransfer.Data.leftNeighbor,left,Chain.lastRod]
  have first : d.rightNeighbor=a := by simp [GeneralTransfer.Data.rightNeighbor,order]
  have head : [d.horizonLower,d.horizonUpper]=pref := by
    simp [GeneralTransfer.Data.horizonLower,GeneralTransfer.Data.horizonUpper,GeneralTransfer.Data.B,low,
      rod,first,pref,firstSteps,GeneralTransfer.Data.H,GeneralTransfer.Data.h,GeneralTransfer.Data.L,leftRod]
  have cut : d.corners=pref++d.lastPart := by rw [corners_horizon,afterH_start,n,←head];rfl
  have pos : GeneralGram.Indexed.beforeAt d 2=pref := by rw [GeneralGram.Indexed.beforeAt,cut,←head];simp
  have an := h.axes a (by simp [GeneralTransfer.Data.axes,order])
  have step := first_row d.charges d.L.upper a an.frame dir y
  have hn := (outside_parts d pref [] d.lastPart (by simpa only [List.append_nil] using cut) hy).2.2
  have ht := (axis_transfers_fix_time d.lastPart y (after_horizon_axial d h).2 hn).1
  have eq := congrArg (fun T : M=>T*ᵥtimeUnit) (forward_join pref d.lastPart y)
  rw [←cut,←Matrix.mulVec_mulVec,ht] at eq
  have col (i : Fin 3) : forward d.corners y i 0=forward pref y i 0 := by
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three,timeUnit] using congrFun eq i
  have time (i : Fin 3) : leftForm d y 0 i=forward pref y i 0 := by
    rw [←col]
    simp [leftForm,mixed,paired,backward,GeneralTransfer.Data.L,leftRod,central,infinityForm,
      Matrix.mul_apply,Fin.sum_univ_three]
  dsimp only
  rw [pos,time,time,time]
  exact step

#print axioms first_native_row
end
end VacuumBlackHoles.GeneralTransfer.ExteriorDual
