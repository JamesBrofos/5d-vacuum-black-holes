import VacuumBlackHoles.RingTerminalAngularBound
import VacuumBlackHoles.RingOneSidedHorizon
import VacuumBlackHoles.RingTimeJumpNative
import VacuumBlackHoles.RingPenultimateTimeMinor
import VacuumBlackHoles.RingSingleSpinSeparation

/-! Apply the native pole estimates to the last two finite axes at any list
length, with both primitive directions read from the original lattice. -/
namespace VacuumBlackHoles.GeneralTransfer.OneSided
noncomputable section
open SameSide PublishedGeometry Matrix GeneralGram.Indexed TerminalAngular
open scoped Matrix

private theorem labels (xs : List R) (a b : R) (rs : List PrimitiveAxis)
    (rows : (xs++[a,b]).map direction = rs.map PrimitiveAxis.vector)
    (ord : (rs++[rightExterior]).IsChain (fun v w => (v.determinant w).natAbs=1)) :
    ∃ u v : PrimitiveAxis, direction a=u.vector ∧ direction b=v.vector ∧
      (u.determinant v).natAbs=1 ∧ (v.determinant rightExterior).natAbs=1 := by
  induction xs generalizing rs with
  | nil =>
    rcases rs with _|⟨u,_|⟨v,_|⟨w,rs⟩⟩⟩ <;> try simp at rows
    exact ⟨u,v,rows.1,rows.2,(List.isChain_cons_cons.mp ord).1,
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp ord).2).1⟩
  | cons c xs ih =>
    cases rs with
    | nil => simp at rows
    | cons x rs => exact ih rs (List.cons.inj rows).2 ord.tail

private theorem indexed_sites (d : GeneralTransfer.Data) (p : Chain.Data)
    (cut : d.corners=p.beforePenultimate++[p.penultimate,p.terminal])
    (exterior : p.right=d.right) :
    ∃ s : LastSites d, s.D=p.penultimate.left ∧ s.E=p.last ∧ s.Y=p.Y ∧
        upperWeight d (s.i+1)=p.q ∧ lowerWeight d (s.i+1)=p.u := by
  let i := p.beforePenultimate.length
  have n : d.corners.length=i+2 := by simp [cut,i]
  have ndi : nodeAt d i=p.penultimate := by simp [nodeAt,i,cut]
  have nz : nodeAt d (i+1)=p.terminal := by simp [nodeAt,i,cut]
  let s : LastSites d := ⟨i,n,p.Y,p.penultimate.left,p.last,ndi,by
    rw [nz,←exterior]
    have atZ := (Chain.upper_positions p).1
    change (⟨p.Z,p.last,p.right⟩ : K)=_
    rw [atZ]⟩
  have pre : beforeAt d (i+1)=p.before := by
    rw [Chain.before_penultimate]
    simp [beforeAt,i,cut,List.take_append]
  have post : afterAt d (i+1)=[] := by simp [afterAt,i,cut,List.drop_append];omega
  exact ⟨s,rfl,rfl,rfl,by change -2*leftResidue _ _ _=_; rw [pre,nz,post];rfl,
    by change 2*rightResidue _ _ _=_; rw [pre,nz,post];rfl⟩

theorem one_spin_right_unbalanced (d : GeneralTransfer.Data) (h : Signed d)
    (lattice : AdmissibleLattice d) (left : d.leftAxes=[]) (many : 2≤d.rightAxes.length)
    (spin : d.j2=0) : ¬d.Balanced := by
  intro balance
  obtain ⟨rest,b,hb⟩ := (List.eq_nil_or_concat' d.rightAxes).resolve_left
    (fun eq => by simp [eq] at many)
  obtain ⟨xs,a,ha⟩ := (List.eq_nil_or_concat' rest).resolve_left
    (fun eq => by simp [hb,eq] at many)
  let inner := xs++[a]
  have right : d.rightAxes=inner++[b] := by rw [hb,ha]
  let p := chain d inner b
  have hs := signed d h inner b left right
  change Chain.Signed p at hs
  have cc : p.corners=d.corners := corners d h inner b left right
  have cut := cc.symm.trans (Chain.penultimate_cut p)
  have last := cc.symm.trans (show p.corners=p.before++[p.terminal] from rfl)
  have bef : p.penultimate.left=a := by
    change Chain.lastRod p.L (p.H::(xs++[a]))=a
    rw [Chain.lastRod,Chain.lastRod_append];rfl
  let len := (inner.map Rod.length).sum
  have ap : 0<a.length := (h.axes a (by simp [Data.axes,right,inner])).positive
  have lp : 0<len := by
    have nonneg : 0≤(xs.map Rod.length).sum := List.sum_nonneg (fun x hx => by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      exact (h.axes _ (by simp [Data.axes,right,inner,hr])).positive.le)
    simpa [len,inner] using add_pos_of_nonneg_of_pos nonneg ap
  have ys : p.Y=p.h+len := by
    simp [p,chain,Chain.Data.Y,Chain.Data.preRods,Chain.lastY_value,Chain.Data.H,
      Chain.Data.h,Chain.Data.charges,SameSide.Data.horizon,len]
  have sz : p.S=len+b.length := by simp [p,chain,Chain.Data.S,Chain.Data.axes,len]
  have zp := Chain.upper_positions p
  have hz : d.A=0 := by simp [Data.A,left,Chain.lastY]
  have hb' : d.B=p.h := by rw [Data.B,hz,zero_add];rfl
  have bpos : 0<b.length := (Chain.signed_last p hs).positive
  have bz := balance p.before p.terminal [] last
    (by change p.Z≠d.A;rw [hz];exact (Chain.canonical_positive p hs).2.1.ne')
    (by change p.Z≠d.B;rw [hb',zp.2];linarith [lp,sz,bpos])
  have by' := balance p.beforePenultimate p.penultimate [p.terminal] cut
    (by change p.Y≠d.A;rw [hz];exact (Chain.canonical_positive p hs).2.2.ne')
    (by change p.Y≠d.B;rw [hb',ys];linarith only [lp])
  have endBalance : p.q=p.u := by
    change -2*leftResidue _ _ _=2*rightResidue _ _ _;linarith only [bz]
  have penBalance : -2*leftResidue p.beforePenultimate p.penultimate [p.terminal]=p.penultimateLower := by
    change _=2*rightResidue _ _ _;linarith only [by']
  have lat := lattice
  obtain ⟨_,rs,_,rows,_,smooth⟩ := lat
  obtain ⟨v,w,dv,dw,vw,wr⟩ := labels xs a b rs (by simpa [right,inner,List.append_assoc] using rows) smooth
  have av : a.inv 2 1=(v.first:ℝ) := congrFun dv 0
  have av' : a.inv 2 2=(v.second:ℝ) := congrFun dv 1
  have bw : b.inv 2 1=(w.first:ℝ) := congrFun dw 0
  have bw' : b.inv 2 2=(w.second:ℝ) := congrFun dw 1
  have wunit : w.second.natAbs=1 := by simpa [PrimitiveAxis.determinant,rightExterior] using wr
  have wabs : |w.second|=1 := by simpa using (show (w.second.natAbs:ℤ)=1 by exact_mod_cast wunit)
  have wm := balanced_terminal d h balance inner b left right ⟨w.first,w.second⟩ bw.symm bw'.symm
    (by simpa [Direction.det,exteriorR] using wabs)
  have zero : b.inv 2 1=0 := by rw [bw];exact_mod_cast wm
  have unit : (b.inv 2 2)^2=1 := by
    have cast : |(w.second:ℝ)|=1 := by exact_mod_cast wabs
    rw [bw',←sq_abs,cast,one_pow]
  have ic : |v.determinant w|=1 := by
    simpa using (show ((v.determinant w).natAbs:ℤ)=1 by exact_mod_cast vw)
  have absCross : |axisCross a.toFrame b.toFrame|=1 := by
    change |a.inv 2 1*b.inv 2 2-a.inv 2 2*b.inv 2 1|=1
    rw [av,av',bw,bw'];exact_mod_cast ic
  have nonzero : a.inv 2 1≠0 := by intro z; simp [axisCross,z,zero] at absCross
  have regular : (axisCross p.penultimate.left.toFrame p.last.toFrame)^2=1 := by
    rw [bef,←sq_abs];change |axisCross a.toFrame b.toFrame|^2=1;rw [absCross,one_pow]
  have qprod := Chain.terminal_product p hs
  rw [show p.t^2=1 from unit,one_mul,←endBalance,←sq] at qprod
  have qbig : 1<p.q := by nlinarith only [qprod,(Chain.pressure_lower p hs).2,hs.terminal]
  have rp := Chain.penultimate_product p hs (show p.inner≠[] by simp [p,chain,inner])
  rw [regular,one_mul,penBalance,←sq,ys,add_sub_cancel_left] at rp
  have pspin : p.charges.j2=0 := spin
  have rq : p.q^2=1+1/(len+b.length) := by
    change p.q^2=pressure p.charges p.Beta p.S at qprod
    simpa [pressure,pspin,sz] using qprod
  have rr : p.penultimateLower^2=1+1/len := by simpa [pressure,pspin] using rp
  obtain ⟨s,sd,se,sy,sq,su⟩ := indexed_sites d p cut (by
    have eq : p.terminal.right=d.right := by
      have terminalRod := right_node_part d (p.before.length) (by simp [last])
      rw [show nodeAt d p.before.length=p.terminal by simp [nodeAt,last]] at terminalRod
      rw [show p.before.length+1=d.leftAxes.length+d.rightAxes.length+2 by
        have e := corner_count d;rw [last,List.length_append] at e;simpa using e,rodAt_right] at terminalRod
      exact terminalRod
    exact eq)
  have normal := Chain.signed_inner p hs (show a∈p.inner from List.mem_append_right _ (.head _))
  have bound := terminal_angular_bound d h s left many (by rw [sd,bef];exact normal)
    (by rw [se];exact Chain.signed_last p hs) (by rw [se];exact zero) (by rw [se];exact unit)
    (by rw [sd,bef];exact nonzero) (by rw [sq,su,endBalance]) (by rw [su,←endBalance];exact qbig)
  have src := primitive_chain_last_jump d h lattice
    inner b left right spin
  change (1+p.Y-p.h)*b.upper.1=p.alpha*Chain.TimeJump.column b 1 ∧ _ at src
  have jm : (1+len)*b.upper.1=p.alpha*Chain.TimeJump.column b 1 := by
    rw [ys,show 1+(p.h+len)-p.h=1+len by ring] at src
    exact src.1
  have pos : 0<p.penultimateLower := by
    apply mul_pos (by norm_num : (0:ℝ)<2)
    exact hs.axialLower _ _ [] (Chain.before_penultimate p) (Chain.canonical_positive p hs).2.2.ne'
  have tv := Chain.time_length_bound p hs
  rw [sz] at tv
  rw [se] at bound
  exact Chain.single_spin_terminal_impossible p.h len b.length p.q p.penultimateLower b.upper.1
    (Chain.TimeJump.column b 1) p.alpha hs.horizon lp bpos hs.terminal pos rq rr
    (by simpa [add_assoc] using tv) (Chain.penultimate_time_minor p hs zero unit) bound jm

#print axioms one_spin_right_unbalanced
end
end VacuumBlackHoles.GeneralTransfer.OneSided
