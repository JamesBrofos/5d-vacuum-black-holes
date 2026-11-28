import VacuumBlackHoles.RingTerminalAngularRows

/-! The local angular row dependence on the indexed native pole columns. -/
namespace VacuumBlackHoles.GeneralTransfer.TerminalAngular
noncomputable section
open Matrix SameSide SameSide.Chain GeneralGram.Indexed
open scoped Matrix

structure LastSites (d : GeneralTransfer.Data) where
  i : ℕ
  count : d.corners.length=i+2
  Y : ℝ
  D : R
  E : R
  dNode : nodeAt d i=⟨Y,D,E⟩
  eNode : nodeAt d (i+1)=⟨Y+E.length,E,d.right⟩

theorem LastSites.positions {d : GeneralTransfer.Data} (s : LastSites d) :
    rodAt d s.i=s.D ∧ rodAt d (s.i+1)=s.E ∧ rodAt d (s.i+2)=d.right := by
  have i : s.i<d.corners.length := by rw [s.count];omega
  have j : s.i+1<d.corners.length := by rw [s.count];omega
  exact ⟨(left_node_part d _ i).symm.trans (congrArg Corner.left s.dNode),
    (right_node_part d _ i).symm.trans (congrArg Corner.right s.dNode),
    (right_node_part d _ j).symm.trans (congrArg Corner.right s.eNode)⟩

private theorem left_path {d : GeneralTransfer.Data} (s : LastSites d) {a : ℕ} (h : a≤s.i) :
    between d a (s.i+1)=between d a s.i ++ [nodeAt d s.i] := by
  rw [←between_join d h (Nat.le_succ _),between_single d (by rw [s.count];omega)]

private theorem right_path {d : GeneralTransfer.Data} (s : LastSites d) {a : ℕ} (h : a≤s.i) :
    between d a (s.i+2)=between d a s.i ++ [nodeAt d s.i,nodeAt d (s.i+1)] := by
  rw [←between_join d (b:=s.i+1) (by omega) (Nat.le_succ _),between_single d (by rw [s.count];omega),
    left_path s h,List.append_assoc]
  rfl

theorem earlier_lower_columns (d : GeneralTransfer.Data) (h : Signed d) (s : LastSites d)
    (dn : NormalAxis s.D) (en : NormalAxis s.E) (ez : s.E.inv 2 1=0) {i : ℕ} (hi : i<s.i) :
    relation s.Y s.E.length (s.D.inv 2 1) (s.D.inv 2 2) (s.E.inv 2 2) (TimeJump.column s.E 1)
      (nodeAt d i).atY (lowerCol d i s.i 2) (lowerCol d i (s.i+1) 2) (lowerCol d i (s.i+2) 2)=0 := by
  let c := nodeAt d i
  let v := backward (between d (i+1) s.i) c.atY *ᵥ (c.right.basis*ᵥ nativeColumn c.right.lower)
  have first : c.atY<s.Y := by
    simpa [c,s.dNode] using ordered d h i s.i (by rw [s.count];omega) hi
  have eq := earlier_kernel s.D s.E d.right dn en (right_valid d) rfl ez s.Y c.atY
    first.ne (show c.atY ≠ s.Y+s.E.length by linarith [en.positive]) v
  simp only [lowerCol,ite_eq_left hi,ite_eq_left (show i<s.i+1 by omega),
    ite_eq_left (show i<s.i+2 by omega),toLater,s.positions.1,s.positions.2.1,s.positions.2.2,
    right_path s (show i+1≤s.i by omega),left_path s (show i+1≤s.i by omega),
    backward_join,s.dNode,s.eNode,←Matrix.mulVec_mulVec]
  simpa only [v,←Matrix.mulVec_mulVec,c] using eq

theorem local_terminal_columns (d : GeneralTransfer.Data) (_h : Signed d) (s : LastSites d)
    (dn : NormalAxis s.D) (en : NormalAxis s.E) :
    lowerCol d s.i (s.i+2) 2=TimeJump.column s.E 1/s.E.length ∧
    upperCol d (s.i+1) s.i 2 =
      (s.D.inv 2 1*TimeJump.column s.E 1+s.D.inv 2 2*TimeJump.column s.E 2)/s.E.length := by
  have i : s.i<d.corners.length := by rw [s.count];omega
  have j : s.i+1<d.corners.length := by rw [s.count];omega
  constructor
  · simpa only [lowerCol,ite_eq_left (show s.i<s.i+2 by omega),toLater,between_single d j,
      s.dNode,s.eNode,s.positions.2.2] using lower_at_penultimate s.E d.right en (right_valid d) rfl s.Y
  · simpa only [upperCol,ite_eq_left (Nat.le_succ s.i),toEarlier,between_single d i,
      s.dNode,s.eNode,s.positions.1] using upper_at_terminal s.D s.E dn en s.Y

end
end VacuumBlackHoles.GeneralTransfer.TerminalAngular
