import VacuumBlackHoles.RingSplitProjectedComparison
import VacuumBlackHoles.RingSplitShiftedCofactor
import VacuumBlackHoles.RingOneSidedAllSpins
import VacuumBlackHoles.SplitRingNativeWitness

/-! The spin along either horizon-adjacent primitive generator is strictly
smaller in magnitude than either physical exterior spin on a balanced split
ring, including the possibility of exact projected-spin cancellation. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
noncomputable section
open Matrix SameSide GeneralTransfer Spin

theorem left_comparison (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (ring : d.index=0) (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length) :
    |momentum d d.leftNeighbor| < |d.j2|:=by
  obtain ⟨lu,ru⟩:=split_lattice_units d lat l r
  obtain ⟨lb,rb⟩:=extreme_balances d h bal l r
  have p:=(split_pressure_squares d h l r lu ru lb rb).2.2.1
  apply comparison_from_value d h lat bal ring l r
  rw [first_shifted_value d h l lu,←lb]
  have pos := zero_lt_one.trans p
  apply (div_lt_iff₀ (mul_pos pos pos)).mpr
  nlinarith only [p,mul_pos pos (sub_pos.mpr p)]

theorem split_spin_cancellation (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (ring : d.index=0) (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length) :
    |momentum d d.leftNeighbor| < min |d.j1| |d.j2| ∧
    |momentum d d.rightNeighbor| < min |d.j1| |d.j2|:=by
  have L:=left_comparison d h lat bal ring l r
  let m:=Reversal.mirror d
  have M:=left_comparison m (Reversal.signed d h) (Reversal.lattice d lat) (Reversal.balanced d h bal)
    ((reversal_index d).trans ring) (by simpa [m,Reversal.mirror] using r) (by simpa [m,Reversal.mirror] using l)
  obtain ⟨a,rs,eq⟩:=List.exists_cons_of_ne_nil (List.length_pos_iff.mp r)
  have labels : direction m.leftNeighbor=Reversal.swapVector (direction d.rightNeighbor):=by
    simp only [m,Reversal.mirror,GeneralTransfer.Data.leftNeighbor,GeneralTransfer.Data.rightNeighbor,eq,List.reverse_cons,
      List.map_append,List.map_cons,List.map_nil,Chain.lastRod_append,Chain.lastRod,List.head?_cons,Option.getD_some,
      Reversal.axis_direction]
  have spin : momentum m m.leftNeighbor=momentum d d.rightNeighbor:=by
    have e1:=congrFun labels 0
    have e2:=congrFun labels 1
    change m.leftNeighbor.inv 2 1=d.rightNeighbor.inv 2 2 at e1
    change m.leftNeighbor.inv 2 2=d.rightNeighbor.inv 2 1 at e2
    rw [momentum,e1,e2]
    exact add_comm (d.rightNeighbor.inv 2 2*d.j2) (d.rightNeighbor.inv 2 1*d.j1)
  rw [spin] at M
  have same : |momentum d d.rightNeighbor| = |momentum d d.leftNeighbor|:=
    (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simp only [sq_abs];exact balanced_horizon_square d lat ring)
  change |momentum d d.rightNeighbor| < |d.j1| at M
  rw [same] at M ⊢
  exact ⟨lt_min M L,lt_min M L⟩

/-- With the balance condition dropped, the signed static split example
has both input lattices populated and its projected spin equals both exterior spins. -/
theorem unbalanced_split_control :
    let d:=Split.NativeRingWitness.data
    Signed d ∧ AdmissibleLattice d ∧ d.index=0 ∧ 0<d.leftAxes.length ∧ 0<d.rightAxes.length ∧
      ¬d.Balanced ∧ |momentum d d.leftNeighbor| = min |d.j1| |d.j2|:=by
  obtain ⟨h,lat,ls,rs,idx,b⟩:=Split.NativeRingWitness.control
  exact ⟨h,lat,idx,by omega,by omega,b,by simp [momentum,Split.NativeRingWitness.data]⟩

/-- On the doubly spinning balanced ring the shrinking generator is the
left exterior itself. The strict comparison with that spin becomes equality. -/
theorem balanced_ring_control :
    let d:=TwoSpinRing.data
    Signed d ∧ AdmissibleLattice d ∧ d.Balanced ∧ d.index=0 ∧ d.leftAxes=[] ∧
      |momentum d d.leftNeighbor| = |d.j2|:=by
  obtain ⟨h,b,idx,_,_,_,_⟩:=TwoSpinRing.control
  exact ⟨h,ring_lattice,b,idx,rfl,by norm_num [momentum,GeneralTransfer.Data.leftNeighbor,TwoSpinRing.data,
    Chain.lastRod,GeneralTransfer.Data.L,leftRod]⟩

#print axioms unbalanced_split_control
#print axioms balanced_ring_control
#print axioms split_spin_cancellation
end
end VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
