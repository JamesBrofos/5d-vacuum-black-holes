import VacuumBlackHoles.RingSplitShiftedTime
import VacuumBlackHoles.RingSplitLeftDeterminant

/-! The cofactor of the two exterior forms determines the finite first
value of the shifted time row, before imposing ordinary balance. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
noncomputable section
open Matrix SameSide GeneralTransfer ExteriorDual HorizonRow Spin Filter
open scoped Topology Matrix

theorem initial_angular_poles (d : GeneralTransfer.Data) (h : Signed d)
    (left : 0<d.leftAxes.length) (lu : ((rodAt d 1).inv 2 1)^2=1) :
    Tendsto (fun y=>y*leftForm d y 2 2) (𝓝[≠] 0) (𝓝 (-upperWeight d 0)) ∧
    Tendsto (fun y=>y*rightForm d y 2 2) (𝓝[≠] 0) (𝓝 (1/lowerWeight d 0)):=by
  have top : 0<d.corners.length:=by rw [corner_count];omega
  let n:=d.corners.length
  have L:=entry_limit d h (a:=0) (b:=0) (i:=0) (le_refl _) top 2 2
  have R:=entry_limit d h (a:=n) (b:=n) (i:=0) (le_refl _) top 2 2
  dsimp only at L R
  rw [entry_source d h (le_refl 0) top,lower_outside d 0 0 2 (Nat.zero_le _),(initial_shift d h).2.1] at L
  rw [entry_source d h (le_refl n) top,upper_outside d 0 n 2 top,←pow_two] at R
  simp only [n,beforeAt,List.take_length,List.drop_length,rodAt_end,(outer_positions d).1,sub_zero,
    mul_zero,initial_reciprocal d h left lu] at R
  refine ⟨?_,R⟩
  simpa only [beforeAt,List.take_zero,List.drop_zero,rodAt_left,(outer_positions d).1,sub_zero,
    zero_mul,mul_zero,one_mul,mul_one,zero_sub,leftForm] using L

theorem first_shifted_value (d : GeneralTransfer.Data) (h : Signed d)
    (left : 0<d.leftAxes.length) (lu : ((rodAt d 1).inv 2 1)^2=1) :
    firstValue d (timeSquare d) 1=1/(upperWeight d 0*lowerWeight d 0):=by
  obtain ⟨tl,ml⟩:=ProjectedSpin.shifted_limits d h
  obtain ⟨lp,rp⟩:=initial_angular_poles d h left lu
  have z : Tendsto (fun y : ℝ=>y) (𝓝[≠] 0) (𝓝 0):=continuousWithinAt_id.tendsto
  have lim:=(tl.mul lp).sub (z.mul (ml.pow 2))
  simp only [zero_mul,sub_zero,mul_neg] at lim
  have eq:=tendsto_nhds_unique lim (rp.neg.congr' (by
    filter_upwards [eventually_away_poles d.nodes 0] with y hy
    obtain ⟨sym,dt,rev,_,_⟩:=exterior_forms d h hy
    have hit:=(cofactor_readings (leftForm d y) 0 sym dt).1
    rw [rev] at hit
    change -(y*rightForm d y 2 2)=shiftedTime d y*(y*leftForm d y 2 2)-y*shiftedMixed d y^2
    unfold shiftedTime shiftedMixed
    linear_combination -y*hit))
  have p:=left_upper_pos d h (0 : Fin (d.leftAxes.length+1))
  have q : 0<lowerWeight d 0:=left_lower_pos d h (⟨0,left⟩ : Fin d.leftAxes.length)
  change 0<upperWeight d 0 at p
  field_simp [p.ne',q.ne'] at eq ⊢
  linarith only [eq]

#print axioms first_shifted_value
end
end VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
