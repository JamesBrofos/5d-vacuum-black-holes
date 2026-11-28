import VacuumBlackHoles.RingRightShiftedInterpolation
import VacuumBlackHoles.RingOneSidedPressureFormula

/-! At every ordinary node to the right of the upper horizon, equate
the native square of the first finite axis to its pressure times the shifted
right exterior square. These identities include zero angular readings. -/
namespace VacuumBlackHoles.GeneralTransfer.ExteriorDual
noncomputable section
open Matrix SameSide GeneralGram.Indexed HorizonRow Filter Finset
open scoped Matrix Topology

theorem ordinary_dual_square (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1])
    {i : ℕ} (after : 1 < i) (hi : i<d.corners.length) :
    upperWeight d i*(upperCol d i 2 2)^2=
      rightPressure d ((nodeAt d i).atY-d.B)*shiftedWeight d i := by
  let x := (nodeAt d i).atY
  have n := (head_sites d left).1
  have node : nodeAt d 1=d.horizonUpper := by simpa [n] using node_horizon_upper d
  have gt := ordered d h 1 i hi after
  rw [node] at gt
  change d.B<x at gt
  have pc : ContinuousAt (rightPressure d) (x-d.B) := by
    have eq : rightPressure d=SixSpin.pressure d.h (d.j2*d.L.upper.1) := funext (right_pressure_one_sided d h left)
    rw [eq]
    unfold SixSpin.pressure
    have nz := (sub_pos.mpr gt).ne'
    have yz := (add_pos h.horizon (sub_pos.mpr gt)).ne'
    fun_prop (disch := positivity)
  have pp : Tendsto (fun y=>leftForm d y 0 0) (𝓝[≠] x) (𝓝 (rightPressure d (x-d.B))) := by
    apply ((ContinuousAt.comp (f:=fun y : ℝ=>y-d.B) (x:=x) pc (continuousAt_id.sub continuousAt_const)).continuousWithinAt.tendsto).congr'
    filter_upwards [eventually_away_poles d.nodes x,(eventually_gt_nhds gt).filter_mono nhdsWithin_le_nhds] with y hy later
    exact (right_pressure_off_nodes d h hy later).symm.trans ((time_fractions d h hy).1.trans (time_native d y).1.symm)
  have rod : rodAt d 2=a := by simp [rodAt,rods,GeneralTransfer.Data.finite,left,order,List.getD]
  have aa := entry_limit d h (a:=2) (b:=2) (le_refl _) hi 2 2
  dsimp only at aa
  rw [entry_source d h (le_refl 2) hi 2 2,lower_outside d i 2 2 after,zero_mul,mul_zero,zero_sub,rod] at aa
  have vv := shifted_pole_limit d h hi
  have z : Tendsto (fun y=>y-x) (𝓝[≠] x) (𝓝 0) := by
    simpa using (continuous_id.continuousWithinAt.tendsto (s:={x}ᶜ) (x:=x)).sub (tendsto_const_nhds (x:=x))
  have comp := (z.mul_const (d.w1^2)).sub (pp.mul vv)
  simp only [zero_mul,zero_sub] at comp
  have eq := tendsto_nhds_unique aa (comp.congr' <| (eventually_away_poles d.nodes x).mono fun y hy=>by
    have read := (native_pairings d h left a rest order dir hy).2.2
    change (y-x)*d.w1^2-leftForm d y 0 0*((y-x)*shiftedRight d y)=(y-x)*_
    rw [read]
    unfold shiftedRight
    ring)
  simpa only [neg_inj,pow_two,x] using eq

/-- With full balance this yields the lower interpolation weight directly in
terms of the native upper reading, without square roots or sign choices. -/
theorem ordinary_balanced_square (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1])
    (bal : d.Balanced) (j : ℕ) (hj : j<d.lastPart.length)
    (smooth : (axisCross (nodeAt d (j+2)).left.toFrame (nodeAt d (j+2)).right.toFrame)^2=1) :
    upperWeight d (j+2)*shiftedWeight d (j+2)=(upperCol d (j+2) 2 2)^2 := by
  have first : d.firstPart=[] := by simp [GeneralTransfer.Data.firstPart,left,junctions]
  have len : j+2<d.corners.length := by rw [corners_horizon,afterH_start,first];simp;omega
  have b := (head_sites d left).2.2.1
  have ⟨_,pos,_,sq⟩ := right_ordinary_pressure d h left bal j hj smooth
  have read := ordinary_dual_square d h left a rest order dir (i:=j+2) (by omega) len
  rw [right_pressure_one_sided d h left,b,←sq] at read
  apply (mul_left_cancel₀ pos.ne')
  linarith only [read]

#print axioms ordinary_dual_square
#print axioms ordinary_balanced_square
end
end VacuumBlackHoles.GeneralTransfer.ExteriorDual
