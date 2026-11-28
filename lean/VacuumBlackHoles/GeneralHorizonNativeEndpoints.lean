import VacuumBlackHoles.GeneralHorizonNativeJunction

/-! The two end values of the original shifted horizon matrix, including
horizons incident to a semi-infinite physical axis. -/
namespace VacuumBlackHoles.GeneralHorizonNative
noncomputable section
open Matrix Filter General GeneralTransfer SameSide
open scoped Matrix Topology

private theorem last_time (a : R) (axes : List R) (ta : a.inv 2 0=0)
    (h : ∀ r∈axes,r.inv 2 0=0) : (Chain.lastRod a axes).inv 2 0=0 := by
  induction axes generalizing a with
  | nil => exact ta
  | cons b bs ih => exact ih b (h _ (.head _)) (fun r hr => h _ (.tail _ hr))

theorem left_time (d : D) (h : Signed d) : d.leftNeighbor.inv 2 0=0 :=
  last_time d.L d.leftAxes (by simp [GeneralTransfer.Data.L,leftRod])
    (fun a ha => (h.axes a (List.mem_append_left _ ha)).frame.inv_lower.2)

theorem right_time (d : D) (h : Signed d) : d.rightNeighbor.inv 2 0=0 := by
  cases e : d.rightAxes with
  | nil => simp [GeneralTransfer.Data.rightNeighbor,e,GeneralTransfer.Data.right]
  | cons a xs =>
    have mem : a∈d.rightAxes := e ▸ .head _
    simpa [GeneralTransfer.Data.rightNeighbor,e] using (h.axes a (List.mem_append_right _ mem)).frame.inv_lower.2

private theorem self_sym (d : D) (h : Signed d) (l r : List K) (a : R)
    (cut : d.corners=l++r) (y : ℝ) : (mixed l r a a y).IsSymm := by
  rw [mixed_diagonal]
  exact (numerator_symmetric l r a y (fun c hc => all_valid d h c (cut ▸ List.mem_append_left _ hc))
    (by simpa only [←cut,GeneralTransfer.Data.spectral] using h.symmetry)).smul _

theorem lower_endpoint (d : D) (h : Signed d) :
    -angularValue d h d.A=(1/(d.Dplus*d.Hminus)) • outer (perp (direction d.leftNeighbor)) := by
  let c := d.horizonLower
  let a := d.leftNeighbor
  let l := d.firstPart
  let r := d.afterH
  let cross := mixed l r a d.H
  let self := mixed l (c::r) a a
  let T := toEarlier a d.H [c]
  let U := toLater d.H a [c]
  have cut : d.corners=l++c::r := corners_horizon d
  obtain ⟨_,nl,nr⟩ := node_parts d h l c r cut
  have val := all_valid d h c (by simp [cut])
  have sh (y : ℝ) : native d y=U y*cross y := later_self l [c] r a d.H y val.1
  have sa (y : ℝ) : self y=cross y*(T y)ᵀ := earlier_self l [c] r a d.H y val.2
  have cancel : ∀ᶠ y in 𝓝[≠] d.A,T y*native d y=cross y := by
    filter_upwards [self_mem_nhdsWithin (s:={d.A}ᶜ)] with y hy
    have ne : y≠c.atY := hy
    have inv := path_inverse [c] a d.H y val.1 val.2 (by simpa) (by simp [sub_ne_zero.mpr ne])
    rw [sh,←Matrix.mul_assoc,show T y*U y=1 from mul_eq_one_comm.mp inv,Matrix.one_mul]
  obtain ⟨ax,hor⟩ := incident_limits d h l c r cut
  have pf (y : ℝ) : shifted (spins d) (parameter d y)*adjCore (0*d.j1,0*d.j2) (y-d.A)=
      (y-d.A) • constantRows (spins d) d.h := by simp [parameter,lower_shift _ h.horizon.ne']
  have identity := endpoint_from_transfer d h d.A 0 (-d.Dplus) (-d.Hminus) a a.upper
    (endpoints_outside d h).1 (mul_ne_zero (neg_ne_zero.mpr (adjacent_positive d h).1.ne')
      (neg_ne_zero.mpr h.lowerH.ne')) val.1 (left_time d h) cross self T U (mixed_cont l r a d.H _ nl nr)
    (fun y => by simpa [T,c,a,GeneralTransfer.Data.horizonLower,GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon] using transition_upper d.horizonLower y)
    (fun y => by simpa [U,c,a,GeneralTransfer.Data.horizonLower,GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon] using transition_lower d.horizonLower y) pf cancel sh sa
    (by simpa [GeneralTransfer.Data.Hminus,native,beforeH,c,l,r,GeneralTransfer.Data.horizonLower] using hor)
    (by simpa [GeneralTransfer.Data.Dplus,self,c,l,r,a,GeneralTransfer.Data.horizonLower] using ax)
  simpa [a] using identity

theorem upper_endpoint (d : D) (h : Signed d) :
    -angularValue d h d.B=(1/(d.Rminus*d.Hplus)) • outer (perp (direction d.rightNeighbor)) := by
  let c := d.horizonUpper
  let a := d.rightNeighbor
  let l := beforeH d
  let r := d.lastPart
  let M0 := mixed l r d.H a
  let cross := fun y => (M0 y)ᵀ
  let self := mixed (l++[c]) r a a
  let T := toLater a d.H [c]
  let U := toEarlier d.H a [c]
  have cut : d.corners=l++c::r := by rw [cut_horizon,afterH_start]
  have other : d.corners=(l++[c])++r := by simpa only [List.append_assoc,List.singleton_append] using cut
  obtain ⟨_,nl,nr⟩ := node_parts d h l c r cut
  have val := all_valid d h c (by simp [cut])
  have origH (y : ℝ) : native d y=M0 y*(U y)ᵀ := by
    rw [native,afterH_start];exact earlier_self l [c] r d.H a y val.2
  have origA (y : ℝ) : self y=T y*M0 y := later_self l [c] r d.H a y val.1
  have sh (y : ℝ) : native d y=U y*cross y := by
    have eq := congrArg Matrix.transpose (origH y)
    simpa only [(native_symmetric d h y).eq,Matrix.transpose_mul,Matrix.transpose_transpose] using eq
  have sa (y : ℝ) : self y=cross y*(T y)ᵀ := by
    have eq := congrArg Matrix.transpose (origA y)
    have sy : (self y)ᵀ=self y := (self_sym d h _ _ a other y).eq
    rw [sy,Matrix.transpose_mul] at eq;exact eq
  have cancel : ∀ᶠ y in 𝓝[≠] d.B,T y*native d y=cross y := by
    filter_upwards [self_mem_nhdsWithin (s:={d.B}ᶜ)] with y hy
    have ne : y≠c.atY := hy
    have inv := path_inverse [c] d.H a y val.1 val.2 (by simpa) (by simp [sub_ne_zero.mpr ne])
    rw [sh,←Matrix.mul_assoc,show T y*U y=1 from inv,Matrix.one_mul]
  obtain ⟨hor,ax⟩ := incident_limits d h l c r cut
  have pf (y : ℝ) : shifted (spins d) (parameter d y)*adjCore (1*d.j1,1*d.j2) (y-d.B)=
      (y-d.B) • constantRows (spins d) d.h := by
    simpa [parameter,GeneralTransfer.Data.B,spins] using upper_shift (spins d) h.horizon.ne' d.A y
  have mc : ContinuousAt cross d.B := continuous_id.matrix_transpose.continuousAt.comp (mixed_cont l r d.H a _ nl nr)
  exact endpoint_from_transfer d h d.B 1 d.Rminus d.Hplus a a.lower (endpoints_outside d h).2
    (mul_ne_zero (adjacent_positive d h).2.ne' h.upperH.ne') val.2 (right_time d h) cross self T U mc
    (fun y => by simpa [T,c,a,GeneralTransfer.Data.horizonUpper,GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon] using transition_lower d.horizonUpper y)
    (fun y => by simpa [U,c,a,GeneralTransfer.Data.horizonUpper,GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon] using transition_upper d.horizonUpper y) pf cancel sh sa
    (by simpa only [native,afterH_start,l,c,r,GeneralTransfer.Data.horizonUpper,GeneralTransfer.Data.Hplus,beforeH] using hor) ax

#print axioms lower_endpoint
#print axioms upper_endpoint
end
end VacuumBlackHoles.GeneralHorizonNative
