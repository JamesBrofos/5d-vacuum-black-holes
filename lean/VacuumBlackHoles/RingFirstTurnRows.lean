import VacuumBlackHoles.RingSixReturningSites
import VacuumBlackHoles.RingFirstInteriorPressure

/-! The affine angular relation on the first three rods of a split, in the
stored native frames and for every subsequent pole. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
noncomputable section
open SameSide GeneralTransfer Matrix Finset
open scoped Matrix

private theorem forward_read (a b : R) (xs : List R) (s x : ℝ) (u : Fin 3 → ℝ)
    (valid : a.toFrame.Valid) :
    ((a.inv*forward (junctions s a (xs++[b])) x)*ᵥu) 2 =
    (x-s)⁻¹*(a.inv 2 ⬝ᵥ ((collectedF s xs x*b.block b.lower (x-Chain.lastY s xs))*ᵥu)) := by
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,native_right_row s a xs b x valid]
  simp [Matrix.mul_apply,Fin.sum_univ_three]
  ring

private theorem block_row (a : R) (valid : a.toFrame.Valid) (x : ℝ) (j : Fin 3) :
    (a.inv*a.block a.lower x) 2 j=x*a.inv 2 j := by
  simp only [Frame.block,←Matrix.mul_assoc,valid.2,Matrix.one_mul]
  simp [core,Matrix.mul_apply,Fin.sum_univ_three]

/-- The exterior L row, the first native axis, and the second axis, with the
latter oriented to have unit L component. The quantity f here is the physical
second spatial component of the first rod's rank-one jump column. -/
def relation (s c f t x L A C : ℝ) :=
  x*L+(c*(x-s)-f)*A-(x-s)*t*C

private theorem later_kernel (L A C : R) (lv : L.toFrame.Valid) (lr : L.inv 2=![0,0,1])
    (an : Chain.NormalAxis A) (cn : Chain.NormalAxis C)
    (au : (A.inv 2 1)^2=1) (av : A.inv 2 2=0) (cu : (C.inv 2 2)^2=1)
    (x : ℝ) (x0 : x≠0) (xs : x≠A.length) (u : Fin 3 → ℝ) :
    relation A.length (C.inv 2 2 * C.inv 2 1 * A.inv 2 1)
      (Chain.TimeJump.column A 2) (C.inv 2 2) x
      (((L.inv*forward [⟨0,L,A⟩,⟨A.length,A,C⟩] x)*ᵥu) 2)
      (((A.inv*forward [⟨A.length,A,C⟩] x)*ᵥu) 2) ((C.inv*ᵥu) 2)=0 := by
  let W := C.block C.lower (x-A.length)*ᵥu
  have ce : (x-A.length)*((C.inv*ᵥu) 2)=C.inv 2 1*W 1+C.inv 2 2*W 2 := by
    have raw : ((C.inv*C.block C.lower (x-A.length))*ᵥu) 2 =
        (x-A.length)*((C.inv*ᵥu) 2) := by
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,block_row C cn.frame.valid]
      ring
    rw [←raw,←Matrix.mulVec_mulVec]
    simp [W, Matrix.mulVec,dotProduct,Fin.sum_univ_three,cn.frame.inv_lower.2]
  have ae : ((A.inv*forward [⟨A.length,A,C⟩] x)*ᵥu) 2 =
      (x-A.length)⁻¹*(A.inv 2 1*W 1) := by
    simpa [junctions,Chain.lastY,collectedF,dotProduct,Fin.sum_univ_three,
      an.frame.inv_lower.2,av,W] using forward_read A C [] A.length x u an.frame.valid
  have le : ((L.inv*forward [⟨0,L,A⟩,⟨A.length,A,C⟩] x)*ᵥu) 2 =
      x⁻¹*(W 2+(x-A.length)⁻¹*(Chain.TimeJump.column A 2*(A.inv 2 1*W 1))) := by
    have eq := forward_read L C [A] 0 x u lv
    simp only [junctions,zero_add,Chain.lastY,collectedF,Matrix.mul_one,sub_zero,
      List.cons_append,List.nil_append] at eq
    rw [←Matrix.mulVec_mulVec u (upperFactor 0 A x) (C.block C.lower (x-A.length)),upper_factor 0 A x an.frame.valid an.gauge
      (by simpa using sub_ne_zero.mpr xs),Chain.TimeJump.jump_rank,Matrix.add_mulVec,
      Matrix.one_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,lr] at eq
    simpa [W,dotProduct,Fin.sum_univ_three,Chain.TimeJump.generator,av,an.frame.inv_lower.2,
      mul_comm,mul_left_comm,mul_assoc] using eq
  unfold relation
  rw [le,ae,show (x-A.length)*C.inv 2 2*((C.inv*ᵥu) 2) =
      C.inv 2 2*((x-A.length)*((C.inv*ᵥu) 2)) by ring,ce]
  field_simp [x0,sub_ne_zero.mpr xs]
  linear_combination (C.inv 2 2 * C.inv 2 1 * W 1 * (x-A.length))*au -
    (W 2*(x-A.length))*cu


/-- The first two smaller-side axes, with any number of axes after them. -/
structure Sites (d : GeneralTransfer.Data) where
  A : R
  C : R
  tail : List R
  order : d.leftAxes=A::C::tail

namespace Sites
variable {d : GeneralTransfer.Data} (p : Sites d)
def s := p.A.length
def k := p.A.inv 2 1
def t := p.C.inv 2 2
def c := p.t*p.C.inv 2 1*p.k
def f := Chain.TimeJump.column p.A 2
def z := -p.f/p.s

theorem positions : rodAt d 0=d.L ∧ rodAt d 1=p.A ∧ rodAt d 2=p.C := by
  simp [rodAt,rods,GeneralTransfer.Data.finite,p.order,List.getD]

theorem nodes : nodeAt d 0=⟨0,d.L,p.A⟩ ∧ nodeAt d 1=⟨p.s,p.A,p.C⟩ := by
  simp [nodeAt,GeneralTransfer.Data.corners,GeneralTransfer.Data.finite,p.order,junctions,List.getD,s]

theorem normals (h : Signed d) : Chain.NormalAxis p.A ∧ Chain.NormalAxis p.C :=
  ⟨h.axes _ (by simp [GeneralTransfer.Data.axes,p.order]),h.axes _ (by simp [GeneralTransfer.Data.axes,p.order])⟩

include p in
theorem size : 2 ≤ d.leftAxes.length := by simp [p.order]

theorem local_columns (h : Signed d) (ua : p.k^2=1) (az : p.A.inv 2 2=0)
    (uc : p.t^2=1) :
    upperCol d 1 0 2 = -p.z ∧ p.t * lowerCol d 0 2 2=p.c-p.z := by
  have n := p.normals h
  have len := n.1.positive
  have bound : 0+1<d.corners.length := by rw [corner_count,p.order];simp
  have at1 : lowerCol d 0 2 2 = (p.C.inv 2 ⬝ᵥ Chain.TimeJump.column p.A)/p.s := by
    simpa only [zero_add,s] using ReturningSix.adjacent_lower d h (k:=0) bound p.nodes.1
      (by simpa only [zero_add,s] using p.nodes.2) n.1 n.2.frame.valid
  have pair := Chain.TimeJump.axial_pairing p.A n.1
  have eq : p.k*Chain.TimeJump.column p.A 1=p.s := by
    simpa [k,s,Chain.TimeJump.generator,dotProduct,Fin.sum_univ_three,az,n.1.frame.inv_lower.2] using pair
  have du : Chain.TimeJump.column p.A 1=p.k*p.s := by
    linear_combination p.k*eq - Chain.TimeJump.column p.A 1*ua
  let U := p.A.basis*ᵥ nativeColumn p.A.upper
  have read := forward_read d.L p.A [] 0 p.s U (left_valid _)
  have B : p.A.block p.A.lower p.s *ᵥ U = Chain.TimeJump.column p.A := by
    dsimp only [U,s,Frame.block]
    simp only [←Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec _ p.A.inv p.A.basis,n.1.frame.inv_basis,Matrix.one_mulVec]
    funext i
    simp [n.1.gauge,core,nativeColumn,Chain.TimeJump.column,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    ring
  constructor
  · simp only [List.nil_append,junctions,Chain.lastY,collectedF,Matrix.one_mul,sub_zero,B] at read
    simp only [upperCol,ite_eq_left (show 0≤1 by decide),toEarlier,between_single d (by omega : 0<d.corners.length),
      p.nodes.1,p.nodes.2,p.positions.1,←Matrix.mulVec_mulVec]
    simpa [U,GeneralTransfer.Data.L,leftRod,f,z,dotProduct,Fin.sum_univ_three,div_eq_mul_inv,mul_comm,←Matrix.mulVec_mulVec] using read
  · rw [at1]
    simp only [dotProduct,Fin.sum_univ_three,n.2.frame.inv_lower.2,zero_mul,zero_add,du]
    dsimp only [c,z,f,s,t,k] at *
    field_simp [len.ne']
    linear_combination Chain.TimeJump.column p.A 2*uc

theorem later_upper_columns (h : Signed d) (ua : p.k^2=1) (az : p.A.inv 2 2=0)
    (uc : p.t^2=1) {i : ℕ} (later : 1 < i) (hi : i < d.corners.length) :
    relation p.s p.c p.f p.t (nodeAt d i).atY
      (upperCol d i 0 2) (upperCol d i 1 2) (upperCol d i 2 2)=0 := by
  let cut := nodeAt d i
  let v := forward (between d 2 i) cut.atY *ᵥ (cut.left.basis *ᵥ nativeColumn cut.left.upper)
  have path1 : between d 1 i = [nodeAt d 1]++between d 2 i := by
    rw [←between_single d (later.trans hi),between_join d (by decide : 1≤2) later]
  have path0 : between d 0 i = [nodeAt d 0,nodeAt d 1]++between d 2 i := by
    rw [←between_join d (by decide : 0≤1) later.le,between_single d (by omega),path1]
    rfl
  have bounds := p.nodes
  have n := p.normals h
  have x0 : 0 < cut.atY := by simpa only [cut,bounds.1] using ordered d h 0 i hi (by omega)
  have xs : p.s < cut.atY := by simpa only [cut,bounds.2] using ordered d h 1 i hi later
  have e := later_kernel d.L p.A p.C (left_valid _) (by ext j; fin_cases j <;> rfl) n.1 n.2 ua az uc
    cut.atY x0.ne' xs.ne' v
  have mid : 2 ≤ i := by omega
  simp only [upperCol,ite_eq_left (Nat.zero_le _),ite_eq_left later.le,ite_eq_left mid,
    toEarlier,p.positions.1,p.positions.2.1,p.positions.2.2,path0,path1,forward_join,
    bounds.1,bounds.2,←Matrix.mulVec_mulVec]
  simpa only [s,c,t,k,f,v,←Matrix.mulVec_mulVec,cut] using e

end Sites
#print axioms Sites.later_upper_columns
#print axioms Sites.local_columns
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
