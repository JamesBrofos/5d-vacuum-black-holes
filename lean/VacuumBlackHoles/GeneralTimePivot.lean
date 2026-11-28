import VacuumBlackHoles.GeneralTransferMixed
import VacuumBlackHoles.SameSideChainPressure

/-! At a horizon endpoint, an exterior time column crosses every ordinary
axis transition unchanged. The remaining native horizon factor identifies
the time-time residue with the negative of the transported time component. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix
open scoped Matrix

def timeUnit : V := ![1,0,0]

private theorem times_unit (M : GeneralTransfer.M) (i : Fin 3) :
    (M *ᵥ timeUnit) i = M i 0 := by
  simp [timeUnit,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

private theorem mul_unit {M : GeneralTransfer.M} {c : ℝ} (h : timeColumn M c) :
    M *ᵥ timeUnit = c • timeUnit := by
  funext i
  rw [times_unit]
  fin_cases i <;> simp [timeUnit,h.1,h.2.1,h.2.2]

private theorem backward_time (xs : List K) (y : ℝ) (ax : ∀ c∈xs, axialCorner c) :
    timeColumn (backwardProduct xs y) (poleFactors xs y) := by
  induction xs with
  | nil => simp [timeColumn,lowerTimeZero]
  | cons c xs ih =>
    have hc := ax c (.head _)
    have f := timeColumn_mul (axial_adj_column hc.2 c.right.lower (y-c.atY))
      (axial_block_column hc.1 c.left.upper (y-c.atY))
    have g : timeColumn (c.backward y) (y-c.atY) := by
      simpa only [Corner.backward,neg_mul_neg,mul_one] using f
    rw [backward_cons,poleFactors_cons,mul_comm]
    exact timeColumn_mul (ih (fun k hk => ax k (.tail _ hk))) g

theorem axis_transfers_fix_time (xs : List K) (y : ℝ) (ax : ∀ c∈xs, axialCorner c)
    (nz : poleFactors xs y ≠ 0) :
    forward xs y *ᵥ timeUnit = timeUnit ∧ backward xs y *ᵥ timeUnit = timeUnit := by
  constructor
  · simp [forward,Matrix.smul_mulVec,mul_unit (forward_time_column xs y ax),smul_smul,nz]
  · simp [backward,Matrix.smul_mulVec,mul_unit (backward_time xs y ax),smul_smul,nz]

theorem horizon_adjoint_time (d : Data) (b : ℝ × ℝ) :
    d.H.adj b 0 *ᵥ timeUnit = d.H.basis *ᵥ nativeColumn b := by
  simp only [Frame.adj,← Matrix.mulVec_mulVec]
  have e : adjCore b 0 *ᵥ (d.H.inv *ᵥ timeUnit)=nativeColumn b := by
    funext i;fin_cases i <;> simp [adjCore,Data.H,SameSide.Data.horizon,timeUnit,nativeColumn,
      Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  rw [e]

private theorem central_left (T : M) :
    paired 1 T central 0 0=(T *ᵥ timeUnit) 0 := by
  simp [paired,central,infinityForm,Matrix.mul_apply,Fin.sum_univ_three,times_unit]

private theorem central_right (S : M) (d : Data) :
    paired S d.right.inv central 0 0=(S *ᵥ timeUnit) 0 := by
  simp [paired,central,infinityForm,Data.right,Matrix.mul_apply,Fin.sum_univ_three,times_unit]

def Data.toUpper (d : Data) := d.firstPart++[d.horizonLower]
def Data.leftPivot (d : Data) :=
  ((toEarlier d.L d.H d.toUpper d.B) *ᵥ nativeColumn d.H.upper) 0
def Data.rightPivot (d : Data) :=
  ((toLater d.right d.H d.afterH d.A) *ᵥ nativeColumn d.H.lower) 0

/-- The two residue evaluations use only axial frame data on the far side
of the selected pole. Nonvanishing follows separately from the time moment. -/
theorem upper_time_reading (d : Data) (axR : Axial d.rightNeighbor.toFrame)
    (axs : ∀ c∈d.lastPart, axialCorner c) (nz : poleFactors d.lastPart d.B ≠ 0) :
    upperMixed [] d.toUpper d.horizonUpper d.lastPart d.L d.L 0 0 = -d.leftPivot := by
  have e := (axis_transfers_fix_time d.lastPart d.B axs nz).1
  have f := mul_unit (axial_block_column axR d.rightNeighbor.lower 0)
  have g : d.horizonUpper.forward d.B *ᵥ timeUnit = -(d.H.basis *ᵥ nativeColumn d.H.upper) := by
    change (d.H.adj d.H.upper (d.B-d.B)*d.rightNeighbor.block d.rightNeighbor.lower (d.B-d.B)) *ᵥ _ = _
    rw [sub_self,← Matrix.mulVec_mulVec,f,neg_one_smul,Matrix.mulVec_neg,horizon_adjoint_time]
  have one : d.L.inv=1 := rfl
  simp only [upperMixed,Data.horizonUpper,one,backward,backward_nil,poleFactors_nil,inv_one,one_smul,
    Matrix.one_mul]
  rw [central_left]
  change ((forward d.toUpper d.B*d.horizonUpper.forward d.B*forward d.lastPart d.B)*ᵥtimeUnit) 0=_
  rw [← Matrix.mulVec_mulVec,e,← Matrix.mulVec_mulVec,g,Matrix.mulVec_neg]
  simp [Data.leftPivot,toEarlier,one,← Matrix.mulVec_mulVec]

theorem lower_time_reading (d : Data) (axL : Axial d.leftNeighbor.toFrame)
    (axs : ∀ c∈d.firstPart, axialCorner c) (nz : poleFactors d.firstPart d.A ≠ 0) :
    lowerMixed d.firstPart d.horizonLower d.afterH [] d.right d.right 0 0 = -d.rightPivot := by
  have e := (axis_transfers_fix_time d.firstPart d.A axs nz).2
  have f := mul_unit (axial_block_column axL d.leftNeighbor.upper 0)
  have g : d.horizonLower.backward d.A *ᵥ timeUnit = -(d.H.basis *ᵥ nativeColumn d.H.lower) := by
    change (d.H.adj d.H.lower (d.A-d.A)*d.leftNeighbor.block d.leftNeighbor.upper (d.A-d.A)) *ᵥ _ = _
    rw [sub_self,← Matrix.mulVec_mulVec,f,neg_one_smul,Matrix.mulVec_neg,horizon_adjoint_time]
  simp only [lowerMixed,Data.horizonLower,forward,forward_nil,poleFactors_nil,inv_one,one_smul,Matrix.mul_one]
  rw [central_right]
  change ((d.right.inv*backward d.afterH d.A*d.horizonLower.backward d.A*backward d.firstPart d.A)*ᵥtimeUnit) 0=_
  rw [← Matrix.mulVec_mulVec,e,← Matrix.mulVec_mulVec,g,Matrix.mulVec_neg]
  simp [Data.rightPivot,toLater,← Matrix.mulVec_mulVec]

#print axioms upper_time_reading
#print axioms lower_time_reading
end
end VacuumBlackHoles.GeneralTransfer
