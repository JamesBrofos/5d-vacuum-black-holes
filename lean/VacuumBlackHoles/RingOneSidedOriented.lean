import VacuumBlackHoles.RingNativeTerminalSites
import VacuumBlackHoles.RingTerminalMassReduction

/-! The arbitrary-count right-sided exclusion in a chart whose first
finite generator is oriented along the left exterior. -/
namespace VacuumBlackHoles.GeneralTransfer.OneSided
noncomputable section
open Matrix SameSide GeneralGram.Indexed TerminalAngular ExteriorDual HorizonRow PublishedGeometry

theorem first_two_labels (d : Data) (lattice : AdmissibleLattice d) (a b : R) (rest : List R)
    (right : d.rightAxes=a::b::rest) :
    ∃ u v : PrimitiveAxis,direction a=u.vector ∧ direction b=v.vector ∧ (u.determinant v).natAbs=1 := by
  obtain ⟨_,rs,_,rows,_,chain⟩:=lattice
  rw [right] at rows
  rcases rs with _|⟨u,_|⟨v,rs⟩⟩ <;> try simp at rows
  exact ⟨u,v,rows.1,rows.2.1,(List.isChain_cons_cons.mp chain).1⟩

theorem first_node_smooth (d : Data) (lattice : AdmissibleLattice d) (left : d.leftAxes=[])
    (many : 2≤d.rightAxes.length) : smoothAt d 2 := by
  obtain ⟨a,b,rest,right⟩ : ∃ a b rest,d.rightAxes=a::b::rest := by
    rcases eq:d.rightAxes with _|⟨a,_|⟨b,rs⟩⟩ <;> simp [eq] at many
    exact ⟨a,b,rs,rfl⟩
  obtain ⟨u,v,ax,bx,unit⟩:=first_two_labels d lattice a b rest right
  have n : nodeAt d 2=⟨d.h+a.length,a,b⟩:=by
    simp [nodeAt,Data.corners,Data.finite,left,right,junctions,Data.H,Data.h,Data.charges,SameSide.Data.horizon,List.getD]
  have cast : |(u.determinant v:ℝ)|=1 := by
    have h : |u.determinant v|=1:=by simpa using (show ((u.determinant v).natAbs:ℤ)=1 by exact_mod_cast unit)
    exact_mod_cast h
  unfold smoothAt
  rw [n,←sq_abs]
  have comp : axisCross a.toFrame b.toFrame=(u.determinant v:ℝ) := by
    change a.inv 2 1*b.inv 2 2-a.inv 2 2*b.inv 2 1=_
    rw [show a.inv 2 1=(u.first:ℝ) from congrFun ax 0,show a.inv 2 2=(u.second:ℝ) from congrFun ax 1,
      show b.inv 2 1=(v.first:ℝ) from congrFun bx 0,show b.inv 2 2=(v.second:ℝ) from congrFun bx 1]
    simp [PrimitiveAxis.determinant]
  rw [comp,cast,one_pow]

theorem oriented_ring_unbalanced (d : Data) (h : Signed d) (lattice : AdmissibleLattice d)
    (left : d.leftAxes=[]) (many : 2≤d.rightAxes.length) (a : R) (rest : List R)
    (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1]) : ¬d.Balanced := by
  intro bal
  have spin : d.j2≠0:=fun z=>(one_spin_right_unbalanced d h lattice left many z) bal
  obtain ⟨s⟩:=native_tail_exists d h lattice bal left many
  let sites:=s.toLastSites
  let Z:=s.Y+s.E.length
  let q:=lowerWeight d (s.i+1)
  let r:=upperWeight d s.i
  let m:=lastMass d sites
  let w:=d.w1^2
  let M:=d.Dplus*d.Hminus
  have ord : s.Y<Z:=lt_add_of_pos_right _ s.eNormal.positive
  have zp := s.yPos.trans ord
  have sz := s.innerSize
  have frac:=div_pos s.yPos zp
  have short : s.Y*r<1:=by change 2*(s.Y*r)<1-s.Y/Z at sz;linarith only [sz,frac]
  obtain ⟨mSize,hor,norm⟩:=first_terminal_budget d h sites left a rest order dir spin many bal
    (first_node_smooth d lattice left many) s.smooth short
  have weighted:=weighted_terminal_cauchy d h sites left a rest order dir spin many
    s.dNormal s.eNormal s.zero s.unit s.transverse s.lastBalance
  have factor:=shifted_factor_identity d h sites left a rest order dir spin many s.eNormal
  have non : 0≤∑i∈interiorOrdinary sites,shiftedFactor d sites i:=by
    apply Finset.sum_nonneg
    intro i hi
    have ⟨xp,xy,wt⟩:=interior_positions d h sites left hi
    exact mul_nonneg (div_nonneg (sub_pos.mpr xy).le xp.le) (mul_nonneg wt.le (sq_nonneg _))
  rw [factor] at non
  have wb : w≤1:=by
    change m^2/q≤1-w at norm
    linarith only [norm,div_nonneg (sq_nonneg m) (zero_lt_one.trans s.qLarge).le]
  exact Ring.TerminalMassComparison.terminal_mass_contradiction s.yPos ord
    (show s.E.length=Z-s.Y by unfold Z;ring) s.qLarge s.rPos s.pressure s.coordinate
    s.outerSize s.innerSize mSize hor norm wb s.angular non weighted

#print axioms oriented_ring_unbalanced
end
end VacuumBlackHoles.GeneralTransfer.OneSided
