import VacuumBlackHoles.RingOneSpinChart
import VacuumBlackHoles.RingFirstTerminalBudget
import VacuumBlackHoles.RingTerminalLengthEnvelope
import VacuumBlackHoles.RingTerminalAngularMinor

/-! Turn the last two actual signed one-sided chain cuts into indexed
angular sites. The incoming and outgoing magnitudes at both cuts are read
with their original orientations. -/
namespace VacuumBlackHoles.GeneralTransfer.OneSided
noncomputable section
open SameSide GeneralGram.Indexed TerminalAngular PublishedGeometry Matrix

structure NativeTail (d : GeneralTransfer.Data) extends LastSites d where
  dNormal : Chain.NormalAxis D
  eNormal : Chain.NormalAxis E
  zero : E.inv 2 1=0
  unit : (E.inv 2 2)^2=1
  transverse : D.inv 2 1≠0
  smooth : smoothAt d i
  lastBalance : upperWeight d (i+1)=lowerWeight d (i+1)
  yPos : 0<Y
  qLarge : 1<lowerWeight d (i+1)
  rPos : 0<upperWeight d i
  pressure : lowerWeight d (i+1)/upperWeight d i<1-1/lowerWeight d (i+1)
  coordinate : Y/(Y+E.length)<(lowerWeight d (i+1)-1)/upperWeight d i
  outerSize : 2*(1-1/lowerWeight d (i+1))*((Y+E.length)*lowerWeight d (i+1))<1-Y/(Y+E.length)
  innerSize : 2*(Y*upperWeight d i)<1-Y/(Y+E.length)
  angular : 1-(Chain.TimeJump.column E 1/E.length)^2≤(lowerWeight d (i+1)-1)/upperWeight d i

private theorem tail_labels (xs : List R) (a b : R) (rs : List PrimitiveAxis)
    (rows : (xs++[a,b]).map direction=rs.map PrimitiveAxis.vector)
    (ord : (rs++[rightExterior]).IsChain (fun v w=>(v.determinant w).natAbs=1)) :
    ∃ u v : PrimitiveAxis,direction a=u.vector ∧ direction b=v.vector ∧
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

theorem native_tail_exists (d : Data) (h : Signed d) (lattice : AdmissibleLattice d) (bal : d.Balanced)
    (left : d.leftAxes=[]) (many : 2≤d.rightAxes.length) : Nonempty (NativeTail d) := by
  obtain ⟨rest,b,hb⟩ := (List.eq_nil_or_concat' d.rightAxes).resolve_left (fun eq=>by simp [eq] at many)
  obtain ⟨xs,a,ha⟩ := (List.eq_nil_or_concat' rest).resolve_left (fun eq=>by simp [hb,eq] at many)
  let inner:=xs++[a]
  have right : d.rightAxes=inner++[b]:=by rw [hb,ha]
  let p:=chain d inner b
  have hs : Chain.Signed p:=signed d h _ _ left right
  have cc : p.corners=d.corners:=corners d h _ _ left right
  have cut:=cc.symm.trans (Chain.penultimate_cut p)
  let i:=p.beforePenultimate.length
  have count : d.corners.length=i+2:=by simp [cut,i]
  have ty : nodeAt d i=p.penultimate:=by simp [nodeAt,i,cut]
  have tz : nodeAt d (i+1)=p.terminal:=by simp [nodeAt,i,cut]
  have py : p.penultimate.left=a:=by
    change Chain.lastRod p.L (p.H::(xs++[a]))=a;rw [Chain.lastRod,Chain.lastRod_append];rfl
  have exterior : p.right=d.right:=by
    have eq:=right_node_part d (i+1) (by omega)
    rw [tz,show i+1+1=d.corners.length by omega,rodAt_end] at eq
    exact eq
  let sites : LastSites d:=⟨i,count,p.Y,a,b,by rw [ty];change (⟨p.Y,p.penultimate.left,b⟩:K)=_;rw [py],by
    rw [tz];change (⟨p.Z,b,p.right⟩:K)=_;rw [exterior,(Chain.upper_positions p).1];rfl⟩
  have dN : Chain.NormalAxis a:=Chain.signed_inner p hs (List.mem_append_right _ (.head _))
  have eN : Chain.NormalAxis b:=Chain.signed_last p hs
  have n:=(HorizonRow.head_sites d left).1
  have origin:=(HorizonRow.head_sites d left).2.1
  have top:=(HorizonRow.head_sites d left).2.2.1
  have ccoord : (nodeAt d 1).atY=d.h:=by rw [show nodeAt d 1=d.horizonUpper by simpa [n] using node_horizon_upper d];exact top
  have order:=count.symm.trans (corner_count d)
  have yp : d.h<p.Y:=by simpa [ccoord,ty,Chain.Data.penultimate] using ordered d h 1 i (by omega) (by omega)
  have zp : d.h<p.Z:=by rw [(Chain.upper_positions p).1];change d.h<p.Y+b.length;linarith only [yp,eN.positive]
  have lastCut : d.corners=p.before++[p.terminal]:=cc.symm
  have by' := bal _ _ _ cut (by change p.Y≠d.A;rw [origin];linarith only [h.horizon,yp])
    (by change p.Y≠d.B;rw [top];exact yp.ne')
  have bz:=bal _ _ [] lastCut (by change p.Z≠d.A;rw [origin];linarith only [h.horizon,zp])
    (by change p.Z≠d.B;rw [top];exact zp.ne')
  have penBalance : -2*leftResidue p.beforePenultimate p.penultimate [p.terminal]=p.penultimateLower:=by
    change _=2*rightResidue _ _ _;linarith only [by']
  have endBalance : p.q=p.u:=by change -2*leftResidue _ _ _=2*rightResidue _ _ _;linarith only [bz]
  obtain ⟨_,rs,_,labels,_,smooth⟩:=lattice
  obtain ⟨u,v,du,dv,uv,vr⟩:=tail_labels xs a b rs (by simpa [right,inner,List.append_assoc] using labels) smooth
  have ax : a.inv 2 1=(u.first:ℝ):=congrFun du 0
  have ay : a.inv 2 2=(u.second:ℝ):=congrFun du 1
  have bx : b.inv 2 1=(v.first:ℝ):=congrFun dv 0
  have by' : b.inv 2 2=(v.second:ℝ):=congrFun dv 1
  have abs (x : ℤ) (hn : x.natAbs=1) : |x|=1:=by simpa using (show (x.natAbs:ℤ)=1 by exact_mod_cast hn)
  have vy:=abs v.second (by simpa [PrimitiveAxis.determinant,rightExterior] using vr)
  have vx:=balanced_terminal d h bal inner b left right ⟨v.first,v.second⟩ bx.symm by'.symm
    (by simpa [Direction.det,exteriorR] using vy)
  have ez : p.m=0:=by change b.inv 2 1=0;rw [bx];exact_mod_cast vx
  have et : p.t^2=1:=by
    change (b.inv 2 2)^2=1;rw [by',←sq_abs,show |(v.second:ℝ)|=1 by exact_mod_cast vy,one_pow]
  have axc : |axisCross a.toFrame b.toFrame|=1:=by
    change |a.inv 2 1*b.inv 2 2-a.inv 2 2*b.inv 2 1|=1
    rw [ax,ay,bx,by'];exact_mod_cast abs (u.determinant v) uv
  have sm : (axisCross p.penultimate.left.toFrame p.last.toFrame)^2=1:=by
    rw [py,←sq_abs];change |axisCross a.toFrame b.toFrame|^2=1;rw [axc,one_pow]
  have xy : a.inv 2 1≠0:=by
    intro za
    change b.inv 2 1=0 at ez
    simp [axisCross,za,ez] at axc
  have eqs:=Chain.native_length_envelope p hs (show p.inner≠[] by simp [p,chain,inner]) ez et endBalance penBalance sm
  obtain ⟨qb,rp,sep,coord,outer,inside⟩:=eqs
  have near : p.q-1<p.penultimateLower:=by
    have s:= (div_lt_iff₀ rp).mp sep
    linarith only [s,mul_pos (one_div_pos.mpr hs.terminal) rp]
  have minor:=Chain.terminal_spatial_minor p hs ez et endBalance qb near
  have preY : beforeAt d i=p.beforePenultimate:=by simp [beforeAt,i,cut]
  have postY : afterAt d i=[p.terminal]:=by simp [afterAt,i,cut,List.drop_append]
  have preZ : beforeAt d (i+1)=p.before:=by rw [Chain.before_penultimate];simp [beforeAt,i,cut,List.take_append]
  have postZ : afterAt d (i+1)=[]:=by simp [afterAt,i,cut,List.drop_append];omega
  have eqr : upperWeight d i=p.penultimateLower:=by unfold upperWeight;rw [preY,postY,ty];exact penBalance
  have eql : lowerWeight d (i+1)=p.q:=by unfold lowerWeight;rw [preZ,postZ,tz, endBalance];rfl
  have equ : upperWeight d (i+1)=p.q:=by unfold upperWeight;rw [preZ,postZ,tz];rfl
  have eqZ : p.Z=p.Y+b.length:=(Chain.upper_positions p).1
  rw [eqZ] at coord outer inside
  refine ⟨⟨sites,dN,eN,ez,et,xy,?_,equ.trans eql.symm,h.horizon.trans yp,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · change (axisCross (nodeAt d i).left.toFrame (nodeAt d i).right.toFrame)^2=1;rw [ty];exact sm
  all_goals simp only [sites,eqr,eql];assumption

#print axioms native_tail_exists
end
end VacuumBlackHoles.GeneralTransfer.OneSided
