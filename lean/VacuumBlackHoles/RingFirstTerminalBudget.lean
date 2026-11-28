import VacuumBlackHoles.RingWeightedTerminalCauchy
import VacuumBlackHoles.RingOrdinaryDualSquares

/-! The first and last ordinary poles occupy different terms of both
positive exterior interpolants. -/
namespace VacuumBlackHoles.GeneralTransfer.TerminalAngular
noncomputable section
open Matrix SameSide General GeneralGram GeneralGram.Indexed HorizonRow ExteriorDual Spin Finset

def smoothAt (d : GeneralTransfer.Data) (i : ℕ) :=
  (axisCross (nodeAt d i).left.toFrame (nodeAt d i).right.toFrame)^2=1

theorem indexed_pressure (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[]) (bal : d.Balanced)
    {i : ℕ} (after : 1 < i) (hi : i<d.corners.length) (smooth : smoothAt d i) :
    0<(nodeAt d i).atY-d.h ∧ 0<upperWeight d i ∧ lowerWeight d i=upperWeight d i ∧
    (upperWeight d i)^2=SixSpin.pressure d.h (d.j2*d.L.upper.1) ((nodeAt d i).atY-d.h) := by
  have first : d.firstPart=[]:=by simp [Data.firstPart,left,junctions]
  have cut : d.corners=d.horizonLower::d.horizonUpper::d.lastPart:=by rw [corners_horizon,afterH_start,first];rfl
  obtain ⟨j,eq⟩ : ∃ j:ℕ,i=j+2:=⟨i-2,by omega⟩
  subst i
  have lim : j<d.lastPart.length:=by simp only [cut,List.length_cons] at hi;omega
  exact right_ordinary_pressure d h left bal j lim smooth

private theorem pair_le (F : ℕ→ℝ) (s : Finset ℕ) (non : ∀ i∈s,0≤F i) {a b : ℕ}
    (ha : a∈s) (hb : b∈s) (ne : a≠b) : F a+F b≤∑i∈s,F i := by
  have sub : ({a,b}:Finset ℕ)⊆s := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hz
    · exact ha
    · simpa only [mem_singleton.mp hz] using hb
  simpa [ne] using sum_le_sum_of_subset_of_nonneg (f:=F) sub (fun i hi _=>non i hi)

theorem native_horizon_product_cap (d : GeneralTransfer.Data) (h : Signed d) (bal : d.Balanced) :
    (d.Dplus*d.Hminus)*(d.Hplus*d.Rminus)≤1 := by
  have cap:=endpoint_product_le d h
  obtain ⟨lb,rb⟩:=ordinary_balance d h bal
  simpa [show leftRatios d=1 from sideRatio_of_balance _ lb,show rightRatios d=1 from sideRatio_of_balance _ rb,
    mul_comm d.Hplus d.Rminus] using cap

theorem first_terminal_budget (d : GeneralTransfer.Data) (h : Signed d) (s : LastSites d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1]) (spin : d.j2≠0)
    (many : 2≤d.rightAxes.length) (bal : d.Balanced) (smooth : smoothAt d 2) (pen : smoothAt d s.i)
    (short : s.Y*upperWeight d s.i<1) :
    let Z:=s.Y+s.E.length
    let q:=lowerWeight d (s.i+1)
    let r:=upperWeight d s.i
    let m:=lastMass d s
    m^2<Z*q/(1+Z) ∧ d.Dplus*d.Hminus≤4*(s.Y*r)^2 ∧ m^2/q≤1-d.w1^2 := by
  let X:=(nodeAt d 2).atY
  let Z:=s.Y+s.E.length
  let p:=upperWeight d 2
  let r:=upperWeight d s.i
  let q:=lowerWeight d (s.i+1)
  let U:=shiftedWeight d 2
  let V:=shiftedWeight d (s.i+1)
  let M:=d.Dplus*d.Hminus
  let B:=d.Hplus*d.Rminus
  let w:=d.w1^2
  let m:=lastMass d s
  have idx:=s.count.symm.trans (corner_count d)
  have before : s.i<d.corners.length:=by rw [s.count];omega
  have last : s.i+1<d.corners.length:=by rw [s.count];omega
  have n2 : 2≤s.i:=by omega
  have h2 : 2<d.corners.length:=by omega
  have f2:=indexed_pressure d h left bal (i:=2) (by decide) h2 smooth
  have fy:=indexed_pressure d h left bal (i:=s.i) (by omega) before pen
  rw [s.dNode] at fy
  change 0<X-d.h ∧ 0<p ∧ _ ∧ p^2=_ at f2
  have first : d.firstPart=[] :=by simp [Data.firstPart,left,junctions]
  have cut : d.corners=d.horizonLower::d.horizonUpper::d.lastPart:=by rw [corners_horizon,afterH_start,first];rfl
  have lc : 0<d.lastPart.length :=by simp only [cut,List.length_cons] at h2;omega
  have own:=ordinary_balanced_square d h left a rest order dir bal 0 lc smooth
  simp only [Nat.zero_add,upper_own d h 2 h2,one_pow] at own
  change p*U=1 at own
  have up : 0<U:=pos_of_mul_pos_right (show 0<p*U by rw [own];norm_num) f2.2.1.le
  have n:=(head_sites d left).1
  have ab:=(head_sites d left).2.1
  have b:=(head_sites d left).2.2.1
  have ah : (nodeAt d 1).atY=d.h:=by rw [show nodeAt d 1=d.horizonUpper by simpa [n] using node_horizon_upper d];exact b
  have qp : 0<q:=ordinary_weight End.right d h (s.i+1) last (by change s.i+1≠d.firstPart.length;rw [n];omega)
  have zp : d.h<Z:=by simpa [s.eNode,Z,ah] using ordered d h 1 (s.i+1) last (by omega)
  have Zp:=h.horizon.trans zp
  have xp : 0<X:=by linarith only [f2.1,h.horizon]
  have xy : X≤s.Y:=by
    rcases eq_or_lt_of_le n2 with eq|lt
    · change (nodeAt d 2).atY≤s.Y;rw [eq,s.dNode]
    · simpa [X,s.dNode] using (ordered d h 2 s.i before lt).le
  have yp : 0<s.Y:=xp.trans_le xy
  have ms : M*B≤1:=native_horizon_product_cap d h bal
  have mpos : 0<M:=mul_pos (adjacent_positive d h).1 h.lowerH
  have bpos : 0<B:=mul_pos h.upperH (adjacent_positive d h).2
  have ord : M≤B:=horizon_product_order d h left a rest order dir spin
  have M1 : M≤1:=by
    by_contra! bad
    nlinarith only [ms,mul_lt_mul_of_pos_left (bad.trans_le ord) mpos,bad]
  have eqZ : V=m^2/q:=terminal_square_mass d h s qp
  have ia : 2∈ordinary d:=mem_filter.mpr ⟨mem_range.mpr h2,by decide⟩
  have iz : (s.i+1)∈ordinary d:=mem_filter.mpr ⟨mem_range.mpr last,by omega⟩
  have pos (i : ℕ) (hi : i∈ordinary d) : 0≤shiftedWeight d i ∧ d.h<(nodeAt d i).atY:=by
    obtain ⟨lim,later⟩:=mem_filter.mp hi
    have wt:=ordinary_weight End.right d h i (mem_range.mp lim) (by change i≠d.firstPart.length;rw [n];omega)
    exact ⟨mul_nonneg wt.le (sq_nonneg _),ah ▸ ordered d h 1 i (mem_range.mp lim) later⟩
  have ⟨c0,c1⟩:=horizon_columns_zero d h left a rest order dir spin
  have norm:=shifted_total d h
  rw [partition d _ (by omega),show shiftedWeight d 0=0 by change _*(shiftedColumn d 0)^2=0;simp [c0],
    show shiftedWeight d 1=0 by change _*(shiftedColumn d 1)^2=0;simp [c1],zero_add,zero_add] at norm
  have vcap : V≤1-w:=le_trans (single_le_sum (fun i hi=>(pos i hi).1) iz) norm.le
  have vp : 0≤V:=(pos _ iz).1
  have w1 : w≤1:=by linarith only [vcap,vp]
  have vols (a0 : ℝ) (time : a0≤d.h) :
      U/(X-a0)+V/(Z-a0) ≤ interpolant d a0 := by
    have sl:=pair_le (fun i=>shiftedWeight d i/((nodeAt d i).atY-a0)) (ordinary d)
      (fun i hi=>div_nonneg (pos i hi).1 (sub_pos.mpr (time.trans_lt (pos i hi).2)).le) ia iz (by omega)
    simpa only [U,V,X,Z,interpolant,s.eNode] using sl
  have low:=vols 0 h.horizon.le
  have high:=vols d.h (le_refl _)
  have interp:=endpoint_interpolation d h left a rest order dir spin
  rw [interp.1,sub_zero,sub_zero] at low
  rw [interp.2] at high
  change U/X+V/Z≤w+M at low
  change U/(X-d.h)+V/(Z-d.h)≤w+B at high
  have ownProduct : (U/X)*(U/(X-d.h))*(p^2*X*(X-d.h))=1 := by
    have sq:=congrArg (fun t:ℝ=>t^2) own
    field_simp [xp.ne',f2.1.ne'];nlinarith only [sq]
  have pressure (l k : ℝ) (post : 0<l-d.h) (k2 : k^2=SixSpin.pressure d.h (d.j2*d.L.upper.1) (l-d.h)) :
      k^2*l*(l-d.h)=(1+(l-d.h))*l+d.j2*d.L.upper.1 := by
    have lp : 0<l:=by linarith only [post,h.horizon]
    rw [k2,SixSpin.pressure,show d.h+(l-d.h)=l by ring]
    field_simp [post.ne',lp.ne'];ring
  have xD:=pressure X p f2.1 f2.2.2.2
  have yD:=pressure s.Y r fy.1 fy.2.2.2
  have pc : p^2*X*(X-d.h)<(s.Y*r)^2 := by
    have lo:=mul_le_mul (show 1+(X-d.h)≤1+(s.Y-d.h) by linarith only [xy]) xy xp.le (by linarith only [fy.1])
    nlinarith only [lo,xD,yD,mul_pos (mul_pos yp h.horizon) (sq_pos_of_pos fy.2.1)]
  have dp : 0<p^2*X*(X-d.h):=mul_pos (mul_pos (sq_pos_of_pos f2.2.1) xp) f2.1
  have K : 1<(U/X)*(U/(X-d.h)) :=by
    apply (mul_lt_mul_iff_left₀ dp).mp
    rw [one_mul,ownProduct]
    nlinarith only [pc,mul_pos (sub_pos.mpr short) (add_pos (mul_pos yp fy.2.1) (by norm_num : (0:ℝ)<1))]
  have vw : V/Z<w :=by
    by_contra! bad
    have lo : U/X≤M:=by linarith only [low,bad]
    have hi : U/(X-d.h)≤B:=by linarith only [high,bad,div_le_div_of_nonneg_left vp (sub_pos.mpr zp) (by linarith only [h.horizon] : Z-d.h≤Z)]
    exact (lt_of_lt_of_le K ((mul_le_mul lo hi (div_pos up f2.1).le mpos.le).trans ms)).false
  have lastSize : m^2<Z*q/(1+Z) :=by
    have m2 : V*q=m^2:=(eq_div_iff qp.ne').mp eqZ
    have tail : V<(1-V)*Z:=by linarith only [(div_lt_iff₀ Zp).mp vw,mul_le_mul_of_nonneg_right (show w≤1-V by linarith only [vcap]) Zp.le]
    apply (lt_div_iff₀ (by linarith only [Zp])).mpr
    nlinarith only [mul_lt_mul_of_pos_right tail qp,m2,congrArg (fun t:ℝ=>t*Z) m2]
  have mSmall : M≤4*(s.Y*r)^2 :=by
    have U1 : U/X≤2:=by linarith only [low,div_nonneg vp Zp.le,w1,M1]
    have U2 : M*(U/(X-d.h))≤2:=by
      have ppos:=div_nonneg vp (sub_pos.mpr zp).le
      nlinarith only [mul_le_mul_of_nonneg_left high mpos.le,mul_nonneg mpos.le ppos,ms,
        mul_le_mul_of_nonneg_left w1 mpos.le,M1]
    have e:=mul_le_mul U1 U2 (mul_pos mpos (div_pos up f2.1)).le (by norm_num : (0:ℝ)≤2)
    have prod : M*((U/X)*(U/(X-d.h))*(p^2*X*(X-d.h)))≤4*(p^2*X*(X-d.h)) :=by
      nlinarith only [mul_le_mul_of_nonneg_right e dp.le]
    rw [ownProduct,mul_one] at prod
    linarith only [prod,pc]
  exact ⟨lastSize,mSmall,eqZ ▸ vcap⟩

#print axioms first_terminal_budget
end
end VacuumBlackHoles.GeneralTransfer.TerminalAngular
