import VacuumBlackHoles.GeneralRodStatement
import VacuumBlackHoles.SplitRingExclusion

/-! Restricting the arbitrary-list transfer definitions to the order L,D,H,E,R.
The entries compared here are the original pre- and post-corner products. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix
open scoped Matrix

structure Order where
  rod : Rod → SameSide.Rod ℝ

def Order.atY (o : Order) : Corner → ℝ
  | .LD => 0
  | .DH => (o.rod .D).length
  | .HE => (o.rod .D).length+(o.rod .H).length
  | .ER => (o.rod .D).length+(o.rod .H).length+(o.rod .E).length

def Order.node (o : Order) (i : Corner) : GeneralTransfer.K :=
  ⟨o.atY i,o.rod i.lo,o.rod i.hi⟩

def Order.before (o : Order) : Rod → List GeneralTransfer.K
  | .L => [] | .D => [o.node .LD]
  | .H => [o.node .LD,o.node .DH]
  | .E => [o.node .LD,o.node .DH,o.node .HE]
  | .R => [o.node .LD,o.node .DH,o.node .HE,o.node .ER]

def Order.after (o : Order) : Rod → List GeneralTransfer.K
  | .L => [o.node .LD,o.node .DH,o.node .HE,o.node .ER]
  | .D => [o.node .DH,o.node .HE,o.node .ER]
  | .H => [o.node .HE,o.node .ER]
  | .E => [o.node .ER] | .R => []

def Order.spectral (o : Order) (y : ℝ) := C*SameSide.forwardProduct (o.after .L) y

def Order.other (o : Order) (i : Corner) :=
  SameSide.poleFactors (o.before i.lo++o.after i.hi) (o.atY i)

def Order.diagonal (o : Order) (r : Rod) (y : ℝ) :=
  SameSide.numerator (o.before r) (o.after r) (o.rod r) y 2 2

def Order.r (o : Order) (r : Rod) (i : Corner) := o.diagonal r (o.atY i)/(2*o.other i)

theorem Order.residues (o : Order) (i : Corner) :
    SameSide.leftResidue (o.before i.lo) (o.node i) (o.after i.hi) = o.r i.lo i ∧
    SameSide.rightResidue (o.before i.lo) (o.node i) (o.after i.hi) = o.r i.hi i := by
  cases i <;> exact ⟨rfl,rfl⟩

def Order.ofData (d : GeneralTransfer.Data) (D E : GeneralTransfer.R) : Order :=
  ⟨fun | .L => d.L | .D => D | .H => d.H | .E => E | .R => d.right⟩

theorem Order.corners (d : GeneralTransfer.Data) (D E : GeneralTransfer.R)
    (left : d.leftAxes=[D]) (right : d.rightAxes=[E]) :
    d.corners=(ofData d D E).after .L := by
  simp [GeneralTransfer.Data.corners,GeneralTransfer.Data.finite,left,right,SameSide.junctions,
    Order.after,Order.node,Order.atY,Order.ofData,Corner.lo,Corner.hi]

theorem Order.cut (o : Order) (i : Corner) : o.after .L = o.before i.lo++o.node i::o.after i.hi := by
  cases i <;> rfl

theorem Order.horizon_nodes (d : GeneralTransfer.Data) (D E : GeneralTransfer.R)
    (left : d.leftAxes=[D]) :
    d.A=(ofData d D E).atY .DH ∧ d.B=(ofData d D E).atY .HE := by
  simp [GeneralTransfer.Data.A,GeneralTransfer.Data.B,left,SameSide.Chain.lastY,atY,ofData,
    GeneralTransfer.Data.H,SameSide.Data.horizon,GeneralTransfer.Data.h]

theorem Order.horizon_readings (d : GeneralTransfer.Data) (D E : GeneralTransfer.R)
    (left : d.leftAxes=[D]) (right : d.rightAxes=[E]) :
    let o := ofData d D E
    d.Hminus = -2*o.r .H .DH ∧ d.Hplus = 2*o.r .H .HE := by
  let o := ofData d D E
  have down : d.Hminus = -2*o.r .H .DH := by
    have res := (o.residues .DH).2
    change _=o.r .H .DH at res
    rw [GeneralTransfer.Data.Hminus,← res]
    congr 2 <;> simp [GeneralTransfer.Data.firstPart,GeneralTransfer.Data.horizonLower,
      GeneralTransfer.Data.afterH,GeneralTransfer.Data.leftNeighbor,GeneralTransfer.Data.A,
      GeneralTransfer.Data.B,left,right,SameSide.Chain.lastY,SameSide.Chain.lastRod,SameSide.junctions,
      before,after,node,atY,Corner.hi,Corner.lo,o,ofData]
    rfl
  have up : d.Hplus = 2*o.r .H .HE := by
    have res := (o.residues .HE).1
    change _=o.r .H .HE at res
    rw [GeneralTransfer.Data.Hplus,← res]
    congr 2 <;> simp [GeneralTransfer.Data.firstPart,GeneralTransfer.Data.horizonLower,
      GeneralTransfer.Data.horizonUpper,GeneralTransfer.Data.leftNeighbor,GeneralTransfer.Data.rightNeighbor,
      GeneralTransfer.Data.lastPart,GeneralTransfer.Data.afterH,GeneralTransfer.Data.A,
      GeneralTransfer.Data.B,left,right,SameSide.Chain.lastY,SameSide.Chain.lastRod,SameSide.junctions,
      before,after,node,atY,Corner.hi,Corner.lo,o,ofData] <;> rfl
  exact ⟨down,up⟩

/-- The two signs at the horizon use its own distinguished residues.
Every other sign is the corresponding quantified axis endpoint sign. -/
theorem Order.raw_signs (d : GeneralTransfer.Data) (D E : GeneralTransfer.R) (h : GeneralTransfer.Signed d)
    (left : d.leftAxes=[D]) (right : d.rightAxes=[E]) :
    let o := ofData d D E
    o.r .L .LD<0 ∧ 0<o.r .D .LD ∧ o.r .D .DH<0 ∧ o.r .H .DH<0 ∧
    0<o.r .H .HE ∧ 0<o.r .E .HE ∧ o.r .E .ER<0 ∧ 0<o.r .R .ER := by
  let o := ofData d D E
  have cut (i : Corner) : d.corners=o.before i.lo++o.node i::o.after i.hi :=
    (corners d D E left right).trans (o.cut i)
  have dlo := (h.axes D (by simp [GeneralTransfer.Data.axes,left,right])).positive
  have elo := (h.axes E (by simp [GeneralTransfer.Data.axes,left,right])).positive
  have ends := horizon_nodes d D E left
  have upper (i : Corner) (ne : o.atY i≠d.B) : o.r i.lo i<0 := by
    rw [← (o.residues i).1]
    exact h.upperAxis _ _ _ (cut i) ne
  have lower (i : Corner) (ne : o.atY i≠d.A) : 0<o.r i.hi i := by
    rw [← (o.residues i).2]
    exact h.lowerAxis _ _ _ (cut i) ne
  obtain ⟨down,up⟩ := horizon_readings d D E left right
  have hlength : (o.rod .H).length=d.h := rfl
  have posH := h.horizon
  refine ⟨upper .LD ?_,lower .LD ?_,upper .DH ?_,by linarith [h.lowerH],by linarith [h.upperH],
    lower .HE ?_,upper .ER ?_,lower .ER ?_⟩
  all_goals first | rw [ends.1] | rw [ends.2]
  all_goals dsimp [atY,ofData,o] at *
  all_goals linarith

theorem Order.ordinary_balance (d : GeneralTransfer.Data) (D E : GeneralTransfer.R)
    (h : GeneralTransfer.Signed d) (balance : d.Balanced) (left : d.leftAxes=[D]) (right : d.rightAxes=[E]) :
    let o := ofData d D E
    o.r .L .LD+o.r .D .LD=0 ∧ o.r .E .ER+o.r .R .ER=0 := by
  let o := ofData d D E
  have dlo := (h.axes D (by simp [GeneralTransfer.Data.axes,left,right])).positive
  have elo := (h.axes E (by simp [GeneralTransfer.Data.axes,left,right])).positive
  have ends := horizon_nodes d D E left
  have posH := h.horizon
  have ordinary (i : Corner) (lo : o.atY i≠d.A) (hi : o.atY i≠d.B) : o.r i.lo i+o.r i.hi i=0 := by
    rw [←(o.residues i).1,←(o.residues i).2]
    exact balance _ _ _ ((corners d D E left right).trans (o.cut i)) lo hi
  refine ⟨ordinary .LD ?_ ?_,ordinary .ER ?_ ?_⟩
  all_goals first | rw [ends.1] | rw [ends.2]
  all_goals dsimp [atY,ofData,o,GeneralTransfer.Data.h,GeneralTransfer.Data.H,SameSide.Data.horizon] at *
  all_goals linarith

def Data.asRod (p : Data) (k : Rod) : GeneralTransfer.R :=
  ⟨p.frame k,(match k with | .D => p.d | .E => p.e | .H => p.h | _ => 0),p.lower k,p.upper k⟩

def Data.order (p : Data) : Order := ⟨p.asRod⟩

theorem chart_forward (p : Data) (i : Corner) (y : ℝ) :
    (p.order.node i).forward y=p.step i y false := by cases i <;> rfl

theorem chart_backward (p : Data) (i : Corner) (y : ℝ) :
    (p.order.node i).backward y=p.step i y true := by cases i <;> rfl

theorem chart_spectral (p : Data) (y : ℝ) : p.order.spectral y=p.spectral y := by
  simp [Order.spectral,Order.after,chart_forward,Data.spectral,Matrix.mul_assoc]

theorem chart_diagonal (p : Data) (k : Rod) (y : ℝ) : p.order.diagonal k y=p.num k y 2 2 := by
  cases k <;> simp only [Order.diagonal,Order.before,Order.after,SameSide.numerator,
    SameSide.forward_nil,SameSide.backward_nil,SameSide.forward_cons,SameSide.backward_cons,
    chart_forward,chart_backward,Data.num,product,Matrix.one_mul,Matrix.mul_one,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.transpose_mul,Matrix.transpose_one,Matrix.mul_assoc] <;> rfl

theorem chart_other (p : Data) (i : Corner) : p.order.other i=p.other i := by
  cases i <;> simp [Order.other,Order.node,Order.before,Order.after,Order.atY,Corner.lo,Corner.hi,
    Data.order,Data.asRod,Data.other,Data.Z,Data.Y,SameSide.poleFactors] <;> ring

theorem chart_residue (p : Data) (k : Rod) (i : Corner) : p.order.r k i = p.r k i := by
  have atY : p.order.atY i=p.atY i := by cases i <;> rfl
  rw [Order.r,chart_diagonal,chart_other,atY]
  simp [Data.r,Data.pole,div_eq_mul_inv,Matrix.smul_apply]
  ring

#print axioms chart_residue
end
end VacuumBlackHoles.Split
