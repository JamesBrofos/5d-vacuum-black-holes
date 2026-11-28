import VacuumBlackHoles.RingSpatialPeriodReturns
import VacuumBlackHoles.RingOuterPressureMeasure
import VacuumBlackHoles.RingReversalLattice
import VacuumBlackHoles.RingOneSidedAllSpins

/-! The weighted angular return of a first finite axis parallel to the
opposite exterior. It keeps every native residue at arbitrary rod count. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Matrix Finset
open scoped Matrix

/-- The magnitude with its native sign for the right exterior angular row. -/
def rightSquare (d : GeneralTransfer.Data) (i : ℕ) :=
  lowerWeight d i * (lowerCol d i d.corners.length 2)^2

/-- The magnitude with its native sign for the first finite angular row. -/
def firstSquare (d : GeneralTransfer.Data) (i : ℕ) :=
  upperWeight d i * (upperCol d i 1 2)^2

theorem first_axis_axial (d : GeneralTransfer.Data) (h : Signed d) (l : 0<d.leftAxes.length) :
    Axial (rodAt d 1).toFrame := by
  obtain ⟨a,rest,eq⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp l)
  have at1 : rodAt d 1=a := by simp [rodAt,rods,GeneralTransfer.Data.finite,eq]
  rw [at1]
  exact (h.axes a (by simp [GeneralTransfer.Data.axes,eq])).frame

/-- For either endpoint of the horizon, or any other pivot `y`, the common
zeroth node contributes exactly `y (P−1)²/P` with `P` its incoming pivot.
The interior sum contains all finite poles, with the two original horizon signs. -/
theorem first_axis_return_moment (d : GeneralTransfer.Data) (h : Signed d) (l : 0<d.leftAxes.length)
    (unit : ((rodAt d 1).inv 2 1)^2=1) (aligned : (rodAt d 1).inv 2 2=0) (y : ℝ) :
    (∑ i ∈ (range d.corners.length).erase 0, ((nodeAt d i).atY-y)*(rightSquare d i-firstSquare d i)) =
      y*(lowerWeight d 0-1)^2/lowerWeight d 0 := by
  let n := d.corners.length
  let c := (rodAt d 1).inv 2 1
  let sqr := fun i => lowerWeight d i*(lowerCol d i 1 2-c*lowerCol d i n 2)^2 -
                    upperWeight d i*(upperCol d i 1 2-c*upperCol d i n 2)^2
  have npos : 0<n := by dsimp only [n]; rw [corner_count]; omega
  have ra : Axial (rodAt d n).toFrame := by rw [show rodAt d n=d.right from rodAt_end d];exact (exterior_axial d).2
  have ab : (rodAt d 1).inv 2 1=c*(rodAt d n).inv 2 1 := by
    rw [show rodAt d n=d.right from rodAt_end d]; simp [GeneralTransfer.Data.right,c]
  have ac : (rodAt d 1).inv 2 2=c*(rodAt d n).inv 2 2 := by
    rw [show rodAt d n=d.right from rodAt_end d,aligned]; simp [GeneralTransfer.Data.right]
  have all := parallel_weighted_squares d h 1 n c (by omega) le_rfl (first_axis_axial d h l) ra ab ac y
  change (∑ i ∈ range n, ((nodeAt d i).atY-y)*sqr i)=0 at all
  have wpos : 0<lowerWeight d 0 := left_lower_pos d h (⟨0,l⟩ : Fin d.leftAxes.length)
  have product := initial_mixed_weight d h l
  have ratio : c*lowerCol d 0 n 2=1/lowerWeight d 0 := by
    apply (eq_div_iff wpos.ne').mpr
    calc _ = c*(lowerWeight d 0*lowerCol d 0 n 2) := by ring
         _ = 1 := by rw [product,←sq]; exact unit
  have head : sqr 0=(lowerWeight d 0-1)^2/lowerWeight d 0 := by
    dsimp only [sqr]
    rw [lower_own d h 0 npos,upper_outside d 0 1 2 (by decide),upper_outside d 0 n 2 npos,ratio]
    field_simp [wpos.ne']; ring
  have tail (i : ℕ) (hi : i ∈ (range n).erase 0) : sqr i=rightSquare d i-firstSquare d i := by
    have it := mem_range.mp (mem_of_mem_erase hi)
    have pos := Nat.pos_of_ne_zero (ne_of_mem_erase hi)
    dsimp only [sqr,rightSquare,firstSquare]
    rw [lower_outside d i 1 2 pos,upper_outside d i n 2 it]
    simp only [zero_sub,neg_sq,mul_pow,show c^2=1 from unit,one_mul,mul_zero,sub_zero]
    rfl
  rw [←add_sum_erase _ _ (mem_range.mpr npos),head,(Spin.outer_positions d).1,zero_sub,
    sum_congr rfl (fun i hi => by rw [tail i hi])] at all
  dsimp only [n] at all
  rw [mul_div_assoc]
  linarith only [all]

/-- After reversal the balanced two-spin four-rod ring realizes a nonzero
first period parallel to the opposite exterior. Its one ordinary corner
therefore satisfies this return law without excluding the ring. -/
theorem first_axis_return_control :
    let d := Reversal.mirror TwoSpinRing.data
    Signed d ∧ AdmissibleLattice d ∧ d.Balanced ∧ d.index=0 ∧ 0<d.leftAxes.length ∧
      ((rodAt d 1).inv 2 1)^2=1 ∧ (rodAt d 1).inv 2 2=0 := by
  let d := Reversal.mirror TwoSpinRing.data
  obtain ⟨h,b,i,_,_,_,_⟩ := TwoSpinRing.control
  have l : 0<d.leftAxes.length := by simp [d,Reversal.mirror,TwoSpinRing.data]
  have lat := Reversal.lattice _ ring_lattice
  refine ⟨Reversal.signed _ h,lat,Reversal.balanced _ h b,(reversal_index _).trans i,l,left_lattice_unit d lat l,?_⟩
  norm_num [rodAt,rods,d,Reversal.mirror,TwoSpinRing.data,GeneralTransfer.Data.finite,Reversal.axis,
    Reversal.swap,TwoSpinRing.finiteAxis,Matrix.mul_apply,Fin.sum_univ_three]

#print axioms first_axis_return_moment
#print axioms first_axis_return_control
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
