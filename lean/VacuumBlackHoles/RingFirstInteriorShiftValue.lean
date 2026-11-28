import VacuumBlackHoles.RingFirstInteriorShiftRows

/-! The first interior shifted row is regular. Its finite square times
the two independently measured axial residues is the squared lattice
determinant, even before balance. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstInteriorShift
noncomputable section
open GeneralTransfer SameSide PublishedGeometry FirstTurn SpatialPeriod ProjectedSpin Spin Matrix Filter Finset
open scoped Topology Matrix

def shift (t : ℝ) : M := !![1,-t,0;0,1,0;0,0,1]

def baseMatrix : M := base

def sourceMatrix (d : GeneralTransfer.Data) (k : ℕ) : M := source d k

def shiftedSource (d : GeneralTransfer.Data) (k : ℕ) : M :=
  shift (firstInteriorTime d)*sourceMatrix d k*(shift (firstInteriorTime d))ᵀ

def regular (d : GeneralTransfer.Data) (y : ℝ) : M :=
  baseMatrix+∑ k∈(range d.corners.length).erase 1,(y-(nodeAt d k).atY)⁻¹ • shiftedSource d k

def value (d : GeneralTransfer.Data) := regular d (nodeAt d 1).atY 0 0

theorem square_source (d : GeneralTransfer.Data) (k : ℕ) :
    shiftedSource d k 0 0 =
      lowerWeight d k*(lowerCol d k 0 0-firstInteriorTime d*lowerCol d k 1 2)^2-
      upperWeight d k*(upperCol d k 0 0-firstInteriorTime d*upperCol d k 1 2)^2 := by
  simp only [shiftedSource,Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply]
  simp [shift,sourceMatrix,source,lower,upper,component]
  ring

theorem at_shift (d : GeneralTransfer.Data) (h : Signed d) :
    shiftedSource d 1= !![0,0,0;0,-upperWeight d 1,0;0,0,lowerWeight d 1] := by
  have N : 1<d.corners.length := by rw [corner_count];omega
  have up : upper d 1= ![firstInteriorTime d,1,0] := by
    funext i;fin_cases i
    · rfl
    · exact upper_own d h 1 N
    · exact upper_outside d 1 2 2 (by decide)
  have low : lower d 1= ![0,0,1] := by
    funext i;fin_cases i
    · exact lower_outside d 1 0 0 (by decide)
    · exact lower_outside d 1 1 2 (by decide)
    · exact lower_own d h 1 N
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [shiftedSource,Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply] <;>
    simp [sourceMatrix,source,up,low,shift] <;> ring

private theorem shifted_expansion {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d) {y : ℝ}
    (hy : y∉d.nodes) :
    shift (firstInteriorTime d)*gram d y*(shift (firstInteriorTime d))ᵀ =
      regular d y+(y-(nodeAt d 1).atY)⁻¹ • shiftedSource d 1 := by
  let U := shift (firstInteriorTime d)
  have native : gram d y=baseMatrix+∑ k∈range d.corners.length,(y-(nodeAt d k).atY)⁻¹ • sourceMatrix d k := by
    ext i j
    rw [Matrix.add_apply,Matrix.sum_apply]
    simp only [Matrix.smul_apply,smul_eq_mul]
    simpa only [sourceMatrix,baseMatrix,div_eq_mul_inv,mul_comm] using
      gram_expansion p h hy i j
  have const : U*baseMatrix*Uᵀ=baseMatrix := by
    ext i j;fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply] <;>
      simp [U,shift,baseMatrix,base]
  change U*gram d y*Uᵀ=_
  rw [native,Matrix.mul_add,Matrix.add_mul,const]
  simp only [mul_sum,sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  have mem : 1∈range d.corners.length := mem_range.mpr (by rw [corner_count];omega)
  rw [←add_sum_erase _ _ mem]
  dsimp only [regular,shiftedSource,U]
  abel

private theorem regular_limit (d : GeneralTransfer.Data) (h : Signed d) :
    ContinuousAt (regular d) (nodeAt d 1).atY := by
  let s := (nodeAt d 1).atY
  have N : 1<d.corners.length := by rw [corner_count];omega
  unfold regular
  apply (continuousAt_const (y:=baseMatrix)).add
  apply tendsto_finsetSum
  intro k hk
  have nz := strictly_ordered d h (mem_range.mp (mem_of_mem_erase hk)) N (ne_of_mem_erase hk)
  exact ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr nz.symm)).smul continuousAt_const

/-- The actual shifted native pairing converges to the finite value in the
punctured neighborhood of the first finite-axis upper endpoint. -/
theorem shifted_limit {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d) :
    Tendsto (fun y => (shift (firstInteriorTime d)*gram d y*(shift (firstInteriorTime d))ᵀ) 0 0)
      (𝓝[≠] (nodeAt d 1).atY) (𝓝 (value d)) := by
  have ev : Continuous (fun A : M => A 0 0) := (continuous_apply _).comp (continuous_apply _)
  apply (ev.continuousAt.tendsto.comp ((regular_limit d h).continuousWithinAt.tendsto
    (s:={(nodeAt d 1).atY}ᶜ))).congr'
  filter_upwards [eventually_away_poles d.nodes (nodeAt d 1).atY] with y hy
  rw [shifted_expansion p h hy,at_shift d h]
  simp

/-- In the stored normal frame the transported time reading is the first
Ernst time jump minus the exterior time reading times the normalized
physical spatial jump. -/
theorem time_jump {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d) :
    firstInteriorTime d=p.A.upper.1-d.L.upper.1*p.z := by
  let t := p.s
  let V := p.A.basis*ᵥnativeColumn p.A.upper
  have n := (p.normals h).1
  have N : 0 < d.corners.length := by rw [corner_count];omega
  have wt : p.A.block p.A.lower t*ᵥ V=Chain.TimeJump.column p.A := by
    dsimp only [V,t,Sites.s,Frame.block]
    simp only [←Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec _ p.A.inv p.A.basis,n.frame.inv_basis,Matrix.one_mulVec]
    funext i
    simp [n.gauge,core,nativeColumn,Chain.TimeJump.column,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    ring
  have tr : forward [⟨0,d.L,p.A⟩] t=t⁻¹ • (d.L.adj d.L.upper t*p.A.block p.A.lower t) := by
    simp [forward,Corner.forward]
  simp only [firstInteriorTime,upperCol,ite_eq_left (show 0≤1 by decide),toEarlier,between_single d N,
    p.nodes.1,p.nodes.2,p.positions.1,←Matrix.mulVec_mulVec]
  change (d.L.inv *ᵥ (forward [⟨0,d.L,p.A⟩] t *ᵥ V)) 0=_
  rw [tr,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,wt]
  simp [GeneralTransfer.Data.L,leftRod,Frame.adj,adjCore,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    Chain.TimeJump.time_column p.A n,Sites.z,Sites.f]
  field_simp [show t≠0 from n.positive.ne',show p.s≠0 from n.positive.ne']
  dsimp only [t];ring

private def scaling (v : ℝ) : M := diagonal ![1,v,v]

/-- Full local cofactor relation for the time row taken from the left exterior. -/
theorem shifted_cofactor {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d) :
    value d*(upperWeight d 1*lowerWeight d 1)=(axisCross p.A.toFrame p.C.toFrame)^2 := by
  let z := (nodeAt d 1).atY
  let U := shift (firstInteriorTime d)
  let F := fun y => U*gram d y*Uᵀ
  let T := fun y => scaling (y-z)
  let K := fun y => T y*regular d y+shiftedSource d 1
  have sz : z=p.s := congrArg Corner.atY p.nodes.2
  have cont : ContinuousAt K z := by
    have mat : Continuous (fun v => scaling v) := by
      apply continuous_pi;intro i;apply continuous_pi;intro j
      fin_cases i <;> fin_cases j <;> simp [scaling] <;> fun_prop
    exact ((mat.continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul (regular_limit d h)).add continuousAt_const
  have same {y : ℝ} (off : y∉d.nodes) : K y=T y*F y := by
    have N : 1<d.corners.length := by rw [corner_count];omega
    have mem := (node_parts d h _ _ _ (cutAt d 1 N)).1
    have diff : y-z≠0 := sub_ne_zero.mpr (by intro e;exact off (e.symm ▸ mem))
    dsimp only [K,F,U]
    rw [shifted_expansion p h off,Matrix.mul_add]
    congr 1
    rw [at_shift d h]
    ext i j;fin_cases i <;> fin_cases j <;> simp [T,scaling,Matrix.diagonal_mul,z,diff]
  have detU : U.det=1 := by simp [U,shift,Matrix.det_fin_three]
  have detT (y : ℝ) : (T y).det=(y-z)^2 := by simp [T,scaling,Matrix.det_diagonal,Fin.prod_univ_three,sq]
  have detK {y : ℝ} (off : y∉d.nodes) : (K y).det= -(axisCross p.A.toFrame p.C.toFrame)^2 := by
    rw [same off,Matrix.det_mul,detT]
    dsimp only [F]
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,detU,one_mul,mul_one,sz,gram_determinant p h off]
  have lim := (continuous_id (X:=M)).matrix_det.continuousAt.tendsto.comp
    (cont.continuousWithinAt.tendsto (s:={z}ᶜ))
  have iden : (K z).det= -(axisCross p.A.toFrame p.C.toFrame)^2 := tendsto_nhds_unique lim
    (tendsto_const_nhds.congr' ((eventually_away_poles d.nodes z).mono fun _ off => (detK off).symm))
  dsimp only [K,T] at iden
  rw [sub_self,at_shift d h] at iden
  simp [Matrix.det_fin_three,scaling,Matrix.diagonal_mul] at iden
  change regular d z 0 0*_=_
  linarith only [iden]

/-- On a smooth balanced corner both transverse residues have common
magnitude r, and the regular squared time value there is 1/r². -/
theorem balanced_shifted_value {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d)
    (lat : AdmissibleLattice d) (bal : d.Balanced) : value d=1/(upperWeight d 1)^2 := by
  have order := (first_interior_pressure d h lat p.size).2.2.2 bal
  obtain ⟨ls,_,rows,_,chain,_⟩ := lat
  rw [p.order] at rows
  rcases ls with _|⟨u,_|⟨v,ls⟩⟩ <;> try simp at rows
  have edge := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).1
  have one : (u.determinant v).natAbs=1 := edge
  have det : axisCross p.A.toFrame p.C.toFrame=(u.determinant v:ℝ) := by
    have lhs : direction p.A=u.vector := rows.1
    have rhs : direction p.C=v.vector := rows.2.1
    change p.A.inv 2 1*p.C.inv 2 2-p.A.inv 2 2*p.C.inv 2 1=_
    rw [show p.A.inv 2 1=(u.first:ℝ) from congrFun lhs 0,show p.A.inv 2 2=(u.second:ℝ) from congrFun lhs 1,
      show p.C.inv 2 1=(v.first:ℝ) from congrFun rhs 0,show p.C.inv 2 2=(v.second:ℝ) from congrFun rhs 1]
    simp [PrimitiveAxis.determinant]
  have smooth : (axisCross p.A.toFrame p.C.toFrame)^2=1 := by
    rw [det]
    rcases Int.natAbs_eq_natAbs_iff.mp (show (u.determinant v).natAbs=(1:ℤ).natAbs from one) with eq|eq <;> norm_num [eq]
  have co := shifted_cofactor p h
  rw [smooth,←order.1,←sq] at co
  exact (eq_div_iff (pow_ne_zero _ (zero_lt_one.trans order.2).ne')).mpr co

#print axioms time_jump
#print axioms shifted_limit
#print axioms shifted_cofactor
#print axioms balanced_shifted_value
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstInteriorShift
