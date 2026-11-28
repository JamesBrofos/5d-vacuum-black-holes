import VacuumBlackHoles.RingRightShiftedPartial

/-! The finite limits of the right shifted spatial self-pairing at the
two horizon nodes. Positive horizon length and nonzero j₂ suffice; both
endpoints are obtained directly from the original two native residues. -/
namespace VacuumBlackHoles.GeneralTransfer.ExteriorDual
noncomputable section
open SameSide GeneralGram.Indexed HorizonRow Matrix Filter
open scoped Matrix Topology

private theorem quotient_limit (x w p b : ℝ) (P A F : ℝ→ℝ)
    (np : p≠0) (hp : Tendsto (fun y=>(y-x)*P y) (𝓝[≠] x) (𝓝 p))
    (ha : Tendsto (fun y=>(y-x)*A y) (𝓝[≠] x) (𝓝 b))
    (eq : ∀ᶠ y in 𝓝[≠] x,A y=w-P y*F y) : Tendsto F (𝓝[≠] x) (𝓝 (-b/p)) := by
  have z : Tendsto (fun y=>y-x) (𝓝[≠] x) (𝓝 0) := by
    simpa using (continuous_id.continuousWithinAt.tendsto (s:={x}ᶜ) (x:=x)).sub (tendsto_const_nhds (x:=x))
  have lim := ((z.mul_const w).sub ha).div hp np
  simp only [zero_mul,zero_sub] at lim
  apply lim.congr'
  filter_upwards [eq,hp.eventually (isOpen_ne.mem_nhds np)] with y ey ny
  change (y-x)*P y≠0 at ny
  apply (div_eq_iff ny).2
  dsimp only
  rw [ey]
  ring

theorem shifted_limits (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1])
    (spin : d.j2≠0) :
    Tendsto (shiftedRight d) (𝓝[≠] 0) (𝓝 (-(d.Dplus*d.Hminus))) ∧
    Tendsto (shiftedRight d) (𝓝[≠] d.h) (𝓝 (-(d.Hplus*d.Rminus))) := by
  let P := fun y=>leftForm d y 0 0
  let A := fun y=>mixed (beforeAt d 2) (d.corners.drop 2) a a y 2 2
  obtain ⟨n,ab,bb,_⟩ := head_sites d left
  have top : 1<d.corners.length := by simpa [n] using horizon_index_lt d
  have init : nodeAt d 0=d.horizonLower := by simpa [n] using node_horizon_lower d
  have up : nodeAt d 1=d.horizonUpper := by simpa [n] using node_horizon_upper d
  have a0 : (nodeAt d 0).atY=0 := init ▸ ab
  have a1 : (nodeAt d 1).atY=d.h := up ▸ bb
  have rod : rodAt d 2=a := by simp [rodAt,rods,GeneralTransfer.Data.finite,left,order,List.getD]
  have axis : GeneralTransfer.direction d.rightNeighbor=![0,1] := by
    simp [GeneralTransfer.Data.rightNeighbor,order,GeneralTransfer.direction,dir]
  have lo := weights_horizon_lower d
  have hi := weights_horizon_upper d
  simp only [n,Nat.zero_add] at lo hi
  obtain ⟨beta,_,pivot,_⟩ := first_two_columns d h left
  have p0 := entry_limit d h (a:=0) (b:=0) (le_refl _) (i:=0) (by omega) 0 0
  have p1 := entry_limit d h (a:=0) (b:=0) (le_refl _) (i:=1) top 0 0
  have f0 := entry_limit d h (a:=2) (b:=2) (le_refl _) (i:=0) (by omega) 2 2
  have f1 := entry_limit d h (a:=2) (b:=2) (le_refl _) (i:=1) top 2 2
  let g := upperCol d 1 0 0
  change d.Hplus*g= -1 at pivot
  dsimp only at p0 p1 f0 f1
  have lowi : 0<d.corners.length := by omega
  rw [entry_source d h (le_refl 0) lowi 0 0] at p0
  rw [entry_source d h (le_refl 0) top 0 0] at p1
  rw [entry_source d h (le_refl 2) lowi 2 2] at f0
  rw [entry_source d h (le_refl 2) top 2 2] at f1
  simp only [lower_outside d _ 0 0 (Nat.zero_le _),lo.1,hi.1,beta,mul_zero,zero_sub,neg_mul,neg_neg,
    a0,a1,beforeAt,List.take_zero,List.drop_zero,rodAt_left] at p0 p1
  simp only [upper_outside d 0 2 2 (by decide),upper_outside d 1 2 2 (by decide),lo.2,hi.2,
    ReturningRow.first_finite_lower_from_horizon d h left axis,lower_own d h 1 top,mul_zero,sub_zero,
    mul_one,a0,a1,rod] at f0 f1
  have eq (x : ℝ) : ∀ᶠ y in 𝓝[≠] x,A y=d.w1^2-P y*shiftedRight d y :=
    (eventually_away_poles d.nodes x).mono fun y hy=>(native_pairings d h left a rest order dir hy).2.2
  have dp := (adjacent_positive d h).1
  have mass := (first_time_identities d h left).2
  have beta0 : d.L.upper.1≠0 := by intro z;rw [mass,z,mul_zero] at spin;exact spin rfl
  have gn : g≠0 := by intro e;rw [e,mul_zero] at pivot;norm_num at pivot
  have bottom := quotient_limit 0 (d.w1^2) _ _ P A (shiftedRight d)
    (neg_ne_zero.mpr (mul_ne_zero dp.ne' (mul_ne_zero beta0 beta0))) (by simpa only [sub_zero,P,leftForm] using p0) (by simpa only [sub_zero,A] using f0) (eq 0)
  have upper := quotient_limit d.h (d.w1^2) _ _ P A (shiftedRight d)
    (mul_ne_zero h.upperH.ne' (mul_ne_zero gn gn)) p1 f1 (eq d.h)
  constructor
  · convert bottom using 2
    rw [mass]
    field_simp [dp.ne',beta0,h.horizon.ne']
  · convert upper using 2
    field_simp [h.upperH.ne',gn]
    nlinarith only [congrArg (fun x : ℝ=>x^2*d.Rminus) pivot]

#print axioms shifted_limits
end
end VacuumBlackHoles.GeneralTransfer.ExteriorDual
