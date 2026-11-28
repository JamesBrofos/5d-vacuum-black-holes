import VacuumBlackHoles.RingOneSidedBridge
import VacuumBlackHoles.RingPenultimateHorizon

/-! Read both smooth ordinary end corners of an admissible native chain. -/
namespace VacuumBlackHoles.GeneralTransfer.OneSided
noncomputable section
open SameSide PublishedGeometry Matrix
open scoped Matrix

private theorem last_labels (xs : List R) (a b : R) (rs : List PrimitiveAxis)
    (rows : (xs++[a,b]).map direction = rs.map PrimitiveAxis.vector)
    (ord : (rs++[rightExterior]).IsChain (fun v w => (v.determinant w).natAbs=1)) :
    ∃ u v : PrimitiveAxis, direction a=u.vector ∧ direction b=v.vector ∧
      (u.determinant v).natAbs=1 ∧ (v.determinant rightExterior).natAbs=1 := by
  induction xs generalizing rs with
  | nil =>
    cases rs with
    | nil => simp at rows
    | cons u rs =>
      cases rs with
      | nil => simp at rows
      | cons v rs =>
        cases rs with
        | cons z zs => simp at rows
        | nil =>
          simp only [List.nil_append,List.map_cons,List.map_nil,List.cons.injEq,and_true] at rows
          exact ⟨u,v,rows.1,rows.2,(List.isChain_cons_cons.mp ord).1,
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp ord).2).1⟩
  | cons c xs ih =>
    cases rs with
    | nil => simp at rows
    | cons x rs =>
      exact ih rs (List.cons.inj rows).2 ord.tail

theorem horizon_lt_one_sixteenth (d : GeneralTransfer.Data) (h : Signed d)
    (lattice : AdmissibleLattice d) (balanced : d.Balanced)
    (left : d.leftAxes=[]) (many : 2 ≤ d.rightAxes.length) : d.h < 1/16 := by
  obtain ⟨rest,b,hb⟩ := (List.eq_nil_or_concat' d.rightAxes).resolve_left
    (fun e => by simp [e] at many)
  obtain ⟨xs,a,ha⟩ := (List.eq_nil_or_concat' rest).resolve_left
    (fun e => by simp [hb,e] at many)
  let inner := xs++[a]
  have right : d.rightAxes = inner ++ [b] := by rw [hb,ha]
  obtain ⟨_,rs,_,rightRows,_,smooth⟩ := lattice
  obtain ⟨u,v,du,dv,uv,vr⟩ := last_labels xs a b rs
    (by simpa [right,inner,List.append_assoc] using rightRows) smooth
  let p := chain d inner b
  have hs : Chain.Signed p := signed d h inner b left right
  have lowerCoord : d.A = 0 := by simp [Data.A,left,Chain.lastY]
  have upperCoord : d.B = p.h := by
    simp [Data.B,lowerCoord,p,chain,Chain.Data.h,Chain.Data.charges,Data.h,Data.charges]
  have pnonempty : p.inner≠[] := by simp [p,chain,inner]
  have px : p.penultimate.left=a := by
    change Chain.lastRod p.L (p.H :: (xs++[a]))=a
    rw [Chain.lastRod,Chain.lastRod_append]; rfl
  have normal := Chain.signed_inner p hs (show a ∈ p.inner from List.mem_append_right _ (.head _))
  have lowerBefore : p.h < p.Y := by
    have pp : 0 ≤ (xs.map Rod.length).sum := by
      apply List.sum_nonneg
      intro l hl
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
      exact (Chain.signed_inner p hs (List.mem_append_left _ hr)).positive.le
    have ny : p.Y = p.h + ((xs.map Rod.length).sum + a.length) := by
      simp [p,chain,inner,Chain.Data.Y,Chain.lastY_value,Chain.Data.preRods,
        Chain.Data.h,Chain.Data.H,Chain.Data.charges,SameSide.Data.horizon]
    rw [ny]
    linarith [normal.positive]
  have nodeZ := (Chain.upper_positions p).1
  have zg : p.Y<p.Z := by linarith [(Chain.signed_last p hs).positive]
  have eq := corners d h inner b left right
  have atZ : d.corners = p.before ++ [p.terminal] := eq.symm
  have atY := eq.symm.trans (Chain.penultimate_cut p)
  have bz := balanced p.before p.terminal [] atZ
    (by change p.Z ≠ d.A; rw [lowerCoord]; linarith [hs.horizon])
    (by change p.Z ≠ d.B; rw [upperCoord]; linarith)
  have by' := balanced p.beforePenultimate p.penultimate [p.terminal] atY
    (by change p.Y ≠ d.A; rw [lowerCoord]; linarith [hs.horizon])
    (by change p.Y ≠ d.B; rw [upperCoord]; exact lowerBefore.ne')
  have comp1 : (v.first:ℝ) = b.inv 2 1 := (congrFun dv 0).symm
  have comp2 : (v.second:ℝ) = b.inv 2 2 := (congrFun dv 1).symm
  have vunit : v.second.natAbs = 1 := by
    simpa [PrimitiveAxis.determinant,rightExterior] using vr
  have vabs : |v.second|=1 := by
    simpa using (show (v.second.natAbs : ℤ)=1 by exact_mod_cast vunit)
  have vz := balanced_terminal d h balanced inner b left right ⟨v.first,v.second⟩
    comp1 comp2 (by simpa [SameSide.Direction.det,SameSide.exteriorR] using vabs)
  have nativeZero : p.m=0 := by change b.inv 2 1=0; rw [←comp1];exact_mod_cast vz
  have nativeUnit : p.t^2=1 := by
    have cast : |(v.second:ℝ)|=1 := by exact_mod_cast vabs
    change (b.inv 2 2)^2=1
    rw [←comp2,←sq_abs,cast,one_pow]
  have cross : axisCross p.penultimate.left.toFrame p.last.toFrame =
      (u.determinant v : ℝ) := by
    rw [px]
    change a.inv 2 1*b.inv 2 2-a.inv 2 2*b.inv 2 1=_
    have a1 := congrFun du 0
    have a2 := congrFun du 1
    change a.inv 2 1=(u.first:ℝ) at a1
    change a.inv 2 2=(u.second:ℝ) at a2
    rw [a1,a2,←comp1,←comp2]
    simp [PrimitiveAxis.determinant]
  have intUnit : |u.determinant v|=1 := by
    simpa using (show ((u.determinant v).natAbs : ℤ)=1 by exact_mod_cast uv)
  have realUnit : |(u.determinant v:ℝ)|=1 := by exact_mod_cast intUnit
  apply Chain.one_sided_horizon_bound p hs pnonempty nativeZero nativeUnit
  · change -2*leftResidue _ _ _ = 2*rightResidue _ _ _; linarith only [bz]
  · change -2*leftResidue _ _ _ = 2*rightResidue _ _ _; linarith only [by']
  · rw [cross,←sq_abs,realUnit,one_pow]

#print axioms horizon_lt_one_sixteenth
end
end VacuumBlackHoles.GeneralTransfer.OneSided
