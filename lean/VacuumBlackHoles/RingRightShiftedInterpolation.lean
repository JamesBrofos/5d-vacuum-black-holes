import VacuumBlackHoles.RingRightShiftedEndpoints
import VacuumBlackHoles.GeneralSingleHorizon

/-! The positive shifted exterior residues interpolate both native horizon
products. The resulting endpoint order holds before imposing any balance. -/
namespace VacuumBlackHoles.GeneralTransfer.ExteriorDual
noncomputable section
open Matrix SameSide GeneralGram.Indexed HorizonRow Spin Filter Finset
open scoped Matrix Topology

def interpolant (d : GeneralTransfer.Data) (x : ℝ) :=
  ∑i∈ordinary d,shiftedWeight d i/((nodeAt d i).atY-x)

theorem shifted_pole_limit (d : GeneralTransfer.Data) (h : Signed d) {i : ℕ} (hi : i<d.corners.length) :
    let z := (nodeAt d i).atY
    Tendsto (fun y=>(y-z)*shiftedRight d y) (𝓝[≠] z) (𝓝 (shiftedWeight d i)) := by
  let n := d.corners.length
  let z := (nodeAt d i).atY
  have e (u v : Fin 3) : Tendsto (fun y=>(y-z)*rightForm d y u v) (𝓝[≠] z)
      (𝓝 (lowerWeight d i*(lowerCol d i n u*lowerCol d i n v))) := by
    have l := entry_limit d h (a:=n) (b:=n) (le_refl _) hi u v
    dsimp only at l
    rw [entry_source d h (le_refl n) hi u v,upper_outside d i n u hi,zero_mul,mul_zero,sub_zero] at l
    simpa only [n,z,beforeAt,List.take_length,List.drop_length,rodAt_end,rightForm] using l
  have tri := ((e 2 2).add ((e 0 2).const_mul (2*d.w1))).add ((e 0 0).const_mul (d.w1^2))
  have val : lowerWeight d i*(lowerCol d i n 2*lowerCol d i n 2)+
      2*d.w1*(lowerWeight d i*(lowerCol d i n 0*lowerCol d i n 2))+
      d.w1^2*(lowerWeight d i*(lowerCol d i n 0*lowerCol d i n 0))=shiftedWeight d i := by
    unfold shiftedWeight;dsimp [n];ring
  rw [val] at tri
  exact tri.congr (fun y=>by unfold shiftedRight;ring)

theorem endpoint_interpolation (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1])
    (spin : d.j2≠0) :
    interpolant d 0=d.w1^2+d.Dplus*d.Hminus ∧ interpolant d d.h=d.w1^2+d.Hplus*d.Rminus := by
  obtain ⟨n,ab,bb,_⟩ := head_sites d left
  have top : 1<d.corners.length := by simpa [n] using horizon_index_lt d
  have n0 : (nodeAt d 0).atY=0 := (by simpa [n,GeneralTransfer.Data.horizonLower] using congrArg Corner.atY (node_horizon_lower d) : (nodeAt d 0).atY=d.A) |>.trans ab
  have nh : (nodeAt d 1).atY=d.h := (by simpa [n,GeneralTransfer.Data.horizonUpper] using congrArg Corner.atY (node_horizon_upper d) : (nodeAt d 1).atY=d.B) |>.trans bb
  obtain ⟨l0,lh⟩ := shifted_limits d h left a rest order dir spin
  have removable (i : ℕ) (hi : i<d.corners.length) (x v : ℝ) (eq : (nodeAt d i).atY=x)
      (lim : Tendsto (shiftedRight d) (𝓝[≠] x) (𝓝 v)) : shiftedWeight d i=0 := by
    have orig := shifted_pole_limit d h hi
    dsimp only at orig
    rw [eq] at orig
    have z : Tendsto (fun y=>y-x) (𝓝[≠] x) (𝓝 0) := by
      simpa using (continuous_id.continuousWithinAt.tendsto (s:={x}ᶜ) (x:=x)).sub (tendsto_const_nhds (x:=x))
    simpa using tendsto_nhds_unique orig (z.mul lim)
  have u0 := removable 0 (by omega) _ _ n0 l0
  have uh := removable 1 top _ _ nh lh
  have form (y : ℝ) (hy : y∉d.nodes) : shiftedRight d y=d.w1^2-interpolant d y := by
    rw [shifted_partial d h hy,partition d _ top,u0,uh,zero_div,zero_div,zero_add,zero_add]
    unfold interpolant
    rw [sub_eq_add_neg,←sum_neg_distrib]
    exact congrArg (d.w1^2+·) (sum_congr rfl (fun _ _=>by rw [←div_neg,neg_sub]))
  have ev (x v : ℝ) (range : x≤d.h) (lim : Tendsto (shiftedRight d) (𝓝[≠] x) (𝓝 v)) : interpolant d x=d.w1^2-v := by
    have cont : ContinuousAt (interpolant d) x := by
      unfold ContinuousAt interpolant
      apply tendsto_finsetSum
      intro i hi
      have gt := ordered d h 1 i (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2
      rw [nh] at gt
      exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr (range.trans_lt gt).ne')
    have both := (tendsto_const_nhds (x:=d.w1^2)).sub (cont.continuousWithinAt (s:={x}ᶜ)).tendsto
    have value := tendsto_nhds_unique lim (both.congr' ((eventually_away_poles d.nodes x).mono fun y hy=>(form y hy).symm))
    linarith only [value]
  exact ⟨by simpa only [sub_neg_eq_add] using ev 0 _ h.horizon.le l0,
    by simpa only [sub_neg_eq_add] using ev d.h _ (le_refl _) lh⟩

theorem horizon_product_order (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1])
    (spin : d.j2≠0) : d.Dplus*d.Hminus≤d.Hplus*d.Rminus := by
  obtain ⟨n,_,bb,_⟩ := head_sites d left
  have nh : (nodeAt d 1).atY=d.h := (by simpa [n,GeneralTransfer.Data.horizonUpper] using congrArg Corner.atY (node_horizon_upper d) : (nodeAt d 1).atY=d.B) |>.trans bb
  have compare : interpolant d 0 ≤ interpolant d d.h := by
    apply sum_le_sum
    intro i hi
    have top := mem_range.mp (mem_filter.mp hi).1
    have after : 1 < i := (mem_filter.mp hi).2
    have gt := ordered d h 1 i top after
    rw [nh] at gt
    have pos := ordinary_weight End.right d h i top (by change i≠d.firstPart.length;rw [n];omega)
    have non : 0≤shiftedWeight d i := mul_nonneg pos.le (sq_nonneg _)
    exact div_le_div_of_nonneg_left non (sub_pos.mpr gt) (by linarith [h.horizon])
  obtain ⟨l,r⟩ := endpoint_interpolation d h left a rest order dir spin
  linarith only [compare,l,r]

#print axioms endpoint_interpolation
#print axioms horizon_product_order
end
end VacuumBlackHoles.GeneralTransfer.ExteriorDual
