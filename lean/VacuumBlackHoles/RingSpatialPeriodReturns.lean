import VacuumBlackHoles.RingSpatialPeriodMoments
import VacuumBlackHoles.RingReturningHorizonBound
import VacuumBlackHoles.RingAdmissibleData

/-! Two occurrences of a parallel physical period have a weighted return
identity at every spectral pivot, including either endpoint of the horizon. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Matrix Finset
open scoped Matrix

/-- The first native angular row minus `c` times its parallel partner. -/
def parallel (d : GeneralTransfer.Data) (p q : ℕ) (c : ℝ)
    (hp : p ≤ d.corners.length) (hq : q ≤ d.corners.length)
    (pa : Axial (rodAt d p).toFrame) (qa : Axial (rodAt d q).toFrame)
    (a : (rodAt d p).inv 2 1=c*(rodAt d q).inv 2 1)
    (b : (rodAt d p).inv 2 2=c*(rodAt d q).inv 2 2) : Relation d where
  count := 2
  pos := ![p,q]
  coefficient := ![1,-c]
  bound := by intro i; fin_cases i <;> assumption
  axial := by intro i; fin_cases i <;> assumption
  first := by simp [Fin.sum_univ_two,a]
  second := by simp [Fin.sum_univ_two,b]

theorem parallel_read (d : GeneralTransfer.Data) (p q : ℕ) (c : ℝ)
    (hp hq pa qa a b) (f : ℕ → ℝ) :
    (parallel d p q c hp hq pa qa a b).read f = f p - c*f q := by
  change (∑ i : Fin 2, ![(1:ℝ),-c] i * f (![p,q] i)) = _
  rw [Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- The signed ordinary and horizon squares of the two rows, with their
actual native weights and all intervening axes, have vanishing first moment. -/
theorem parallel_weighted_squares (d : GeneralTransfer.Data) (h : Signed d)
    (p q : ℕ) (c : ℝ) (hp : p ≤ d.corners.length) (hq : q ≤ d.corners.length)
    (pa : Axial (rodAt d p).toFrame) (qa : Axial (rodAt d q).toFrame)
    (a : (rodAt d p).inv 2 1=c*(rodAt d q).inv 2 1)
    (b : (rodAt d p).inv 2 2=c*(rodAt d q).inv 2 2) (y : ℝ) :
    (∑ i ∈ range d.corners.length, ((nodeAt d i).atY-y)*
      (lowerWeight d i*(lowerCol d i p 2-c*lowerCol d i q 2)^2 -
       upperWeight d i*(upperCol d i p 2-c*upperCol d i q 2)^2)) = 0 := by
  let r := parallel d p q c hp hq pa qa a b
  have eq (i : ℕ) : residue d r r i =
      lowerWeight d i*(lowerCol d i p 2-c*lowerCol d i q 2)^2 -
      upperWeight d i*(upperCol d i p 2-c*upperCol d i q 2)^2 := by
    simp only [residue_eq,r,parallel_read]; ring
  simpa only [eq] using weighted_period_moment d h r r y

/-- The two-spin balanced four-rod ring has a genuine relation between
positions zero and two. Its coefficient at zero is one. The
single left exterior row carries nonzero mass in its signed angular norm. -/
theorem balanced_period_control :
    let d := TwoSpinRing.data
    Signed d ∧ AdmissibleLattice d ∧ d.Balanced ∧ d.index=0 ∧
      (∃ r : Relation d, r.read (fun p => if p=0 then 1 else 0) = 1 ∧
        ∀ y : ℝ, (∑ i ∈ range d.corners.length, ((nodeAt d i).atY-y)*residue d r r i)=0) ∧
      (∑ i ∈ range d.corners.length, HorizonRow.pair d 0 0 i) = -1 := by
  let d := TwoSpinRing.data
  obtain ⟨h,bal,index,_,_,_,_⟩ := TwoSpinRing.control
  have l : Axial (rodAt d 0).toFrame := (rodAt_left d) ▸ (exterior_axial d).1
  have site : rodAt d 2=TwoSpinRing.finiteAxis := rfl
  have f : Axial (rodAt d 2).toFrame := site ▸ (h.axes _ (by simp [TwoSpinRing.data,GeneralTransfer.Data.axes])).frame
  have top : 2≤d.corners.length := by simp [d,corner_count,TwoSpinRing.data]
  have x : (rodAt d 0).inv 2 1 = 1*(rodAt d 2).inv 2 1 := by rw [one_mul]; rfl
  have y : (rodAt d 0).inv 2 2 = 1*(rodAt d 2).inv 2 2 := by rw [one_mul]; rfl
  let r := parallel d 0 2 1 (Nat.zero_le _) top l f x y
  have single := ReturningRow.axial_pair_sum d h (a:=0) (b:=0) le_rfl (Nat.zero_le _) l l
  refine ⟨h,ring_lattice,bal,index,⟨r,?_,weighted_period_moment d h r r⟩,?_⟩
  · dsimp only [r]
    rw [parallel_read]
    norm_num
  · simpa [rodAt_left,GeneralTransfer.Data.L,leftRod] using single

#print axioms parallel_weighted_squares
#print axioms balanced_period_control
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
