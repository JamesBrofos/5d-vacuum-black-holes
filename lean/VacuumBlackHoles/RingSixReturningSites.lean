import VacuumBlackHoles.RingRepeatedAxisRow
import VacuumBlackHoles.RingShiftedHorizonNorm
import VacuumBlackHoles.RingTerminalAngularSites
import VacuumBlackHoles.RingExteriorTerminal

/-! Native residues of the oriented returning six-rod chart. Only the rod
order and directions are prescribed. The three stored complementary vectors,
the two spins, the potential jumps, and all conical defects are free. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ReturningSix
noncomputable section
open Matrix SameSide GeneralTransfer Finset
open scoped Matrix

structure Chart (d : GeneralTransfer.Data) where
  A : R
  D : R
  E : R
  left : d.leftAxes=[]
  right : d.rightAxes=[A,D,E]
  first : A.inv 2=![0,0,1]
  mid : D.inv 2=![0,1,1]
  last : E.inv 2=![0,0,1]

namespace Chart
variable {d : GeneralTransfer.Data} (c : Chart d)
def X := d.h+c.A.length
def Y := c.X+c.D.length
def Z := c.Y+c.E.length
def t := -Chain.TimeJump.column c.D 2/c.D.length
def z := -Chain.TimeJump.column c.E 1/c.E.length
def m := (c.E.length-c.D.length*(1-c.z)*c.t)/(c.D.length+c.E.length)

include c in
theorem count : d.corners.length=5 := by simp [corner_count,c.left,c.right]
theorem positions : rodAt d 2=c.A ∧ rodAt d 3=c.D ∧ rodAt d 4=c.E := by
  simp [rodAt,rods,GeneralTransfer.Data.finite,c.left,c.right,List.getD]
theorem sites : nodeAt d 0=d.horizonLower ∧ nodeAt d 1=d.horizonUpper ∧
    nodeAt d 2=⟨c.X,c.A,c.D⟩ ∧ nodeAt d 3=⟨c.Y,c.D,c.E⟩ ∧ nodeAt d 4=⟨c.Z,c.E,d.right⟩ := by
  have n : d.firstPart.length=0 := by simp [firstPart_length,c.left]
  refine ⟨by simpa [n] using node_horizon_lower d,by simpa [n] using node_horizon_upper d,?_⟩
  simp [nodeAt,GeneralTransfer.Data.corners,GeneralTransfer.Data.finite,c.left,c.right,junctions,
    GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon,X,Y,Z,List.getD, GeneralTransfer.Data.h]
theorem normals (h : Signed d) : Chain.NormalAxis c.A ∧ Chain.NormalAxis c.D ∧ Chain.NormalAxis c.E :=
  ⟨h.axes _ (by simp [GeneralTransfer.Data.axes,c.right]),h.axes _ (by simp [GeneralTransfer.Data.axes,c.right]),
   h.axes _ (by simp [GeneralTransfer.Data.axes,c.right])⟩

theorem jump_readings (h : Signed d) : Chain.TimeJump.column c.D 2= -c.D.length*c.t ∧
    Chain.TimeJump.column c.E 1= -c.E.length*c.z ∧ Chain.TimeJump.column c.E 2=c.E.length := by
  obtain ⟨_,dn,en⟩ := c.normals h
  have read := Chain.TimeJump.axial_pairing c.E en
  simp [Chain.TimeJump.generator,c.last,dotProduct,Fin.sum_univ_three] at read
  exact ⟨by unfold t;field_simp [dn.positive.ne'],by unfold z;field_simp [en.positive.ne'],read⟩

end Chart

/-- Adjacent angular readings in gauges with arbitrary complementary axes. -/
theorem adjacent_upper (d : GeneralTransfer.Data) (_h : Signed d) {k : ℕ} {a b c : R} {X : ℝ}
    (hk : k+1<d.corners.length) (n0 : nodeAt d k=⟨X,a,b⟩)
    (n1 : nodeAt d (k+1)=⟨X+b.length,b,c⟩) (an : Chain.NormalAxis a) (bn : Chain.NormalAxis b) :
    upperCol d (k+1) k 2=(a.inv 2 1*Chain.TimeJump.column b 1+a.inv 2 2*Chain.TimeJump.column b 2)/b.length := by
  have pos := (left_node_part d k (Nat.lt_of_succ_lt hk)).symm
  rw [n0] at pos
  simpa only [upperCol,ite_eq_left (Nat.le_succ k),toEarlier,between_single d (Nat.lt_of_succ_lt hk),
    n0,n1,pos] using TerminalAngular.upper_at_terminal a b an bn X

theorem adjacent_lower (d : GeneralTransfer.Data) (_h : Signed d) {k : ℕ} {a b c : R} {X : ℝ}
    (hk : k+1<d.corners.length) (n0 : nodeAt d k=⟨X,a,b⟩)
    (n1 : nodeAt d (k+1)=⟨X+b.length,b,c⟩) (bn : Chain.NormalAxis b) (cn : c.toFrame.Valid) :
    lowerCol d k (k+2) 2=(c.inv 2 ⬝ᵥ Chain.TimeJump.column b)/b.length := by
  have pos := (right_node_part d (k+1) hk).symm
  rw [n1] at pos
  have step := native_left_row (X+b.length) b [] c X cn
  have dif : X-(X+b.length)= -b.length := by ring
  have eq (j : Fin 3) : (c.inv*backward [⟨X+b.length,b,c⟩] X) 2 j=
      (-b.length)⁻¹*(c.inv*b.block b.upper (-b.length)) 2 j := by
    simpa only [List.nil_append,junctions,Chain.lastY,collectedB,Matrix.mul_one,dif] using step j
  let v := b.basis*ᵥ nativeColumn b.lower
  have read : ((c.inv*backward [⟨X+b.length,b,c⟩] X)*ᵥv) 2=
      (-b.length)⁻¹*((c.inv*b.block b.upper (-b.length))*ᵥv) 2 := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,eq];ring
  have block : b.block b.upper (-b.length)*ᵥ v= -Chain.TimeJump.column b := by
    simp only [v,Frame.block,←Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec _ b.inv b.basis,bn.frame.inv_basis,Matrix.one_mulVec]
    funext i
    simp [bn.gauge,core,nativeColumn,Chain.TimeJump.column,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    ring
  simp only [lowerCol,ite_eq_left (show k<k+2 by omega),toLater,between_single d hk,n0,n1,pos]
  rw [←Matrix.mulVec_mulVec]
  change ((c.inv*backward [⟨X+b.length,b,c⟩] X)*ᵥv) 2=_
  rw [read,←Matrix.mulVec_mulVec,block]
  simp [Matrix.mulVec,dotProduct,div_eq_mul_inv,mul_comm]

theorem ordinary_columns (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d) :
    lowerCol d 2 4 2= -c.t ∧ upperCol d 3 2 2= -c.t ∧
      upperCol d 4 3 2=1-c.z ∧ upperCol d 4 2 2=c.m := by
  obtain ⟨_,_,nx,ny,nz⟩ := c.sites
  obtain ⟨an,dn,en⟩ := c.normals h
  obtain ⟨dt,ez,ee⟩ := c.jump_readings h
  have k : 2+1<d.corners.length := by rw [c.count];decide
  have l : 3+1<d.corners.length := by rw [c.count];decide
  have a := adjacent_lower d h k nx ny dn en.frame.valid
  have b := adjacent_upper d h k nx ny an dn
  have g := adjacent_upper d h l ny nz dn en
  simp [c.last,c.first,c.mid,dotProduct,Fin.sum_univ_three,dt,ez,ee] at a b g
  have ga : upperCol d 4 3 2=1-c.z := by
    convert g using 1
    field_simp [en.positive.ne']
    ring
  have cancel : -(c.D.length*c.t)/c.D.length= -c.t := by field_simp [dn.positive.ne']
  refine ⟨a.trans cancel,b.trans cancel,ga,?_⟩
  have read := ReturningRow.later_dependence d h (k:=2) (i:=4) (by decide) l nx ny
    (c.last.trans c.first.symm) dn.gauge
  rw [nz] at read
  simp [c.first,dotProduct,Fin.sum_univ_three,dt,ga,upper_own d h 4 l] at read
  unfold Chart.m
  apply (eq_div_iff (add_pos dn.positive en.positive).ne').mpr
  dsimp only [Chart.Z,Chart.Y] at read
  linarith only [read]

#print axioms ordinary_columns
end
end VacuumBlackHoles.GeneralGram.Indexed.ReturningSix
