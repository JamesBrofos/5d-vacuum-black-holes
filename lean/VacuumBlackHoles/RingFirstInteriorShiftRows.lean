import VacuumBlackHoles.RingFirstTurnRows
import VacuumBlackHoles.RingTwoCornerBounds
import VacuumBlackHoles.RingSpatialPeriodRows
import VacuumBlackHoles.RingTerminalShiftedReading

/-! The native left exterior time and the first two finite angular rows.
Their ordered pairings and their determinant are taken from the original
transfers at every point off the rod endpoints. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstInteriorShift
noncomputable section
open GeneralTransfer SameSide FirstTurn SpatialPeriod ProjectedSpin Spin Matrix Filter Finset
open scoped Topology Matrix

def component (i : Fin 3) : Fin 3 := if i=0 then 0 else 2

def gram (d : GeneralTransfer.Data) (y : ℝ) : M :=
  fun i j => cross d i.val j.val y (component i) (component j)

def base (i j : Fin 3) : ℝ := if i=0 ∧ j=0 then 1 else 0

def upper (d : GeneralTransfer.Data) (k : ℕ) (i : Fin 3) :=
  upperCol d k i.val (component i)

def lower (d : GeneralTransfer.Data) (k : ℕ) (i : Fin 3) :=
  lowerCol d k i.val (component i)

def source (d : GeneralTransfer.Data) (k : ℕ) (i j : Fin 3) :=
  lowerWeight d k*(lower d k i*lower d k j)-upperWeight d k*(upper d k i*upper d k j)

private theorem gram_limit_ordered {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d)
    (i j : Fin 3) (ord : i≤j) :
    Tendsto (fun y => gram d y i j) atTop (𝓝 (base i j)) := by
  have norm := p.normals h
  have N : 2<d.corners.length := by rw [corner_count];have n := p.size;omega
  have ax (i : Fin 3) (h0 : i≠0) : Axial (rodAt d i.val).toFrame := by
    fin_cases i
    · exact (h0 rfl).elim
    · exact p.positions.2.1 ▸ norm.1.frame
    · exact p.positions.2.2 ▸ norm.2.frame
  by_cases i0 : i=0
  · subst i
    by_cases j0 : j=0
    · subst j
      simpa [gram,component,base,cross,beforeAt,rodAt_left,ExteriorDual.leftForm,sub_add_cancel] using
        (unscale _ _ (exterior_time_scaled d h).1).add (tendsto_const_nhds (x:=(1:ℝ)))
    · have l := axial_right_limit d h (p:=j.val) (by omega) (ax j j0)
      have m := left_time_axial_scaled d _ _ 2 _ _ l
      simpa [gram,component,base,j0,cross,beforeAt,rodAt_left] using unscale _ _ m
  · have j0 : j≠0 := fun e => i0 (le_antisymm (e ▸ ord) (Fin.zero_le _))
    have m := axial_scaled _ _ _ _ 2 2 _ _ _ _
      (axial_left_limit d h (p:=i.val) (by omega) (ax i i0))
      (axial_right_limit d h (p:=j.val) (by omega) (ax j j0))
    simpa [gram,cross,component,i0,j0,base] using
      unscale _ _ m

private theorem gram_expansion_ordered {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d)
    {y : ℝ} (hy : y∉d.nodes) (i j : Fin 3) (ord : i≤j) :
    gram d y i j = base i j+∑k∈range d.corners.length, source d k i j/(y-(nodeAt d k).atY) := by
  let f := entryNumerator d i.val j.val (component i) (component j)
  have evaluate (x : ℝ) (hx : x∉d.nodes) : fraction d.nodes f x=gram d x i j :=
    outside_mixed d h _ _ _ _ _ _ _ (full_path d (show i.val≤j.val from ord)) hx
  have limit := (gram_limit_ordered p h i j ord).congr'
    ((eventually_outside d.nodes).mono fun x hx => (evaluate x hx).symm)
  have expand := partial_of_constant d.nodes f _ limit hy
  rw [evaluate y hy,nodes_sum_to_range d h] at expand
  rw [expand]
  congr 1
  exact sum_congr rfl (fun k hk => by
    change entryResidue d i.val j.val _ _ _ / _ = _
    rw [entry_source d h (show i.val≤j.val from ord) (mem_range.mp hk)]
    rfl)

theorem gram_expansion {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d)
    {y : ℝ} (hy : y∉d.nodes) (i j : Fin 3) :
    gram d y i j = base i j+∑k∈range d.corners.length, source d k i j/(y-(nodeAt d k).atY) := by
  rcases le_total i j with direct|rev
  · exact gram_expansion_ordered p h hy i j direct
  · have sym := congrFun (congrFun (cross_symmetry d h hy i.val j.val) (component j)) (component i)
    change gram d y i j=gram d y j i at sym
    rw [sym,gram_expansion_ordered p h hy j i rev,show base j i=base i j from by simp [base,and_comm]]
    congr 1
    exact sum_congr rfl (fun k _ => by unfold source;ring)

private def leftRows (d : GeneralTransfer.Data) (y : ℝ) : M :=
  fun i => leftRow (beforeAt d i.val) (rodAt d i.val) (component i) y

private theorem from_left (d : GeneralTransfer.Data) (h : Signed d) {y : ℝ} (off : y∉d.nodes) :
    gram d y=leftRows d y*ExteriorDual.leftForm d y*(leftRows d y)ᵀ := by
  let A := fun p => (rodAt d p).inv*backward (beforeAt d p) y
  have transfer (j : ℕ) : (rodAt d j).inv*forward (d.corners.drop j) y=A j*forward d.corners y := by
    let pre := beforeAt d j
    let post := d.corners.drop j
    have full : d.corners=pre++post := (List.take_append_drop _ _).symm
    have cut : d.corners=pre++[]++post := by simpa using full
    have inv := (inverses pre y (valid_parts d h _ _ _ cut).1 (outside_parts d _ _ _ cut off).1).2
    change _=((rodAt d j).inv*backward pre y)*forward d.corners y
    conv_rhs => rw [full,forward_join]
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (backward pre _) _ _,inv,Matrix.one_mul]
  have form (i j : Fin 3) : cross d i.val j.val y=A i.val*ExteriorDual.leftForm d y*(A j.val)ᵀ := by
    unfold cross GeneralTransfer.mixed paired
    rw [transfer,Matrix.transpose_mul]
    simp [A,ExteriorDual.leftForm,GeneralTransfer.mixed,paired,backward,GeneralTransfer.Data.L,leftRod,
      Matrix.mul_assoc]
  ext i j
  rw [gram,form]
  rfl

private theorem left_rows_det {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d) {y : ℝ}
    (y0 : y≠0) (ys : y≠p.s) :
    (y-p.s)*(leftRows d y).det= -(axisCross p.A.toFrame p.C.toFrame) := by
  have n := p.normals h
  let f := fun j => (p.C.inv*(1-y⁻¹ • forwardJump p.A)) 2 j
  let k := p.C.inv 2 ⬝ᵥ Chain.TimeJump.column p.A
  have fval (j : Fin 3) : f j=p.C.inv 2 j-y⁻¹*k*p.A.inv 2 j := by
    dsimp only [f,k]
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Chain.TimeJump.jump_rank]
    simp [Matrix.mul_apply,Matrix.vecMulVec,Chain.TimeJump.generator,dotProduct,Fin.sum_univ_three]
    ring
  have za (j : Fin 3) : leftRows d y 1 j=y⁻¹*(p.A.inv*d.L.block d.L.upper y) 2 j := by
    have e := native_left_row 0 d.L [] p.A y n.1.frame.valid j
    simpa [leftRows,leftRow,beforeAt,component,GeneralTransfer.Data.corners,GeneralTransfer.Data.finite,
      p.order,junctions,Chain.lastY,collectedB,rodAt,rods,List.getD] using e
  have zc (j : Fin 3) : leftRows d y 2 j=(y-p.s)⁻¹*((p.C.inv*(1-y⁻¹ • forwardJump p.A))*
      d.L.block d.L.upper y) 2 j := by
    have e := native_left_row 0 d.L [p.A] p.C y n.2.frame.valid j
    simp only [collectedB,Matrix.one_mul,lower_factor 0 p.A y n.1.frame.valid n.1.gauge (by simpa using y0),
      junctions,Chain.lastY,zero_add,sub_zero,List.cons_append,List.nil_append] at e
    simpa [leftRows,component,leftRow,beforeAt,GeneralTransfer.Data.corners,GeneralTransfer.Data.finite,
      p.order,junctions,rodAt,rods,List.getD,Sites.s] using e
  have read (F : M) (i j : Fin 3) : (F*d.L.block d.L.upper y) i j =
      F i 0*core d.L.upper y 0 j+F i 1*core d.L.upper y 1 j+F i 2*core d.L.upper y 2 j := by
    simp [GeneralTransfer.Data.L,leftRod,Frame.block,Matrix.mul_apply,Fin.sum_univ_three]
  have t (j : Fin 3) : leftRows d y 0 j=(1:M) 0 j := by
    simp [leftRows,leftRow,component,beforeAt,backward,rodAt_left,GeneralTransfer.Data.L,leftRod]
  rw [Matrix.det_fin_three]
  simp only [t,za,zc,read,show ∀ j, (p.C.inv*(1-y⁻¹ • forwardJump p.A)) 2 j=f j from fun _ => rfl,
    fval,n.1.frame.inv_lower.2,n.2.frame.inv_lower.2]
  simp [core,axisCross]
  field_simp [y0,sub_ne_zero.mpr ys]
  ring

/-- The transverse determinant is exactly the geometric lattice determinant.
The pole factor uses the second ordinary node in the native doubled coordinate. -/
theorem gram_determinant {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d)
    {y : ℝ} (hy : y∉d.nodes) :
    (y-p.s)^2*(gram d y).det= -(axisCross p.A.toFrame p.C.toFrame)^2 := by
  have N : 1<d.corners.length := by rw [corner_count];omega
  have am := (node_parts d h _ _ _ (cutAt d 0 (by omega))).1
  have sm := (node_parts d h _ _ _ (cutAt d 1 N)).1
  rw [p.nodes.1] at am
  rw [p.nodes.2] at sm
  change 0∈d.nodes at am
  change p.s∈d.nodes at sm
  have e := left_rows_det (y:=y) p h (fun e => hy (e.symm ▸ am)) (fun e => hy (e.symm ▸ sm))
  rw [from_left d h hy,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,(ExteriorDual.exterior_forms d h hy).2.1]
  nlinarith only [congrArg (·^2) e]

#print axioms gram_expansion
#print axioms gram_determinant
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstInteriorShift
