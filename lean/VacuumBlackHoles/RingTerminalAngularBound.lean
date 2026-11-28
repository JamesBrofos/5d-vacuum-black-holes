import VacuumBlackHoles.RingTerminalAngularMoment

/-! The weak spatial jump bound on the last axis from the original spatial
moment, with arbitrary positive lengths and both angular momenta. -/
namespace VacuumBlackHoles.GeneralTransfer.TerminalAngular
noncomputable section
open Matrix SameSide SameSide.Chain GeneralGram GeneralGram.Indexed Finset
open scoped Matrix BigOperators

private def slots (d : GeneralTransfer.Data) (n : 2≤d.rightAxes.length) : Fin 3 → RawSlot d :=
  ![endSlot d ⟨2,by omega⟩,endSlot d ⟨1,by omega⟩,endSlot d ⟨0,by omega⟩]

private theorem positions (d : GeneralTransfer.Data) (s : LastSites d) (n : 2≤d.rightAxes.length) :
    position d ∘ slots d n=![s.i,s.i+1,s.i+2] := by
  have eq := s.count.symm.trans (corner_count d)
  funext j
  fin_cases j
  · change d.leftAxes.length+d.rightAxes.length+1-2+1=s.i
    omega
  · change d.leftAxes.length+d.rightAxes.length+1-1+1=s.i+1
    omega
  · change d.leftAxes.length+d.rightAxes.length+1-0+1=s.i+2
    omega

private theorem projections (d : GeneralTransfer.Data) (s : LastSites d) (n : 2≤d.rightAxes.length) (j : ℕ) :
    allLower d j ∘ slots d n=![lowerCol d j s.i 2,lowerCol d j (s.i+1) 2,lowerCol d j (s.i+2) 2] ∧
    allUpper d j ∘ slots d n=![upperCol d j s.i 2,upperCol d j (s.i+1) 2,upperCol d j (s.i+2) 2] := by
  have pos := positions d s n
  have pos' (a : Fin 3) : position d (slots d n a)=![s.i,s.i+1,s.i+2] a := congrFun pos a
  have row (a : Fin 3) : nativeRow d (slots d n a)=2 := by fin_cases a <;> rfl
  constructor <;> funext a <;> simp only [Function.comp_apply,allLower,allUpper,pos',row] <;>
    fin_cases a <;> rfl

theorem terminal_angular_bound (d : GeneralTransfer.Data) (h : Signed d) (s : LastSites d)
    (left : d.leftAxes=[]) (many : 2≤d.rightAxes.length)
    (dn : NormalAxis s.D) (en : NormalAxis s.E) (ez : s.E.inv 2 1=0)
    (tu : (s.E.inv 2 2)^2=1) (nz : s.D.inv 2 1≠0)
    (bal : upperWeight d (s.i+1)=lowerWeight d (s.i+1)) (mag : 1<lowerWeight d (s.i+1)) :
    (TimeJump.column s.E 1)^2 ≤ s.E.length^2 := by
  let e := s.E.length
  let Y := s.Y
  let k := s.D.inv 2 1
  let l := s.D.inv 2 2
  let t := s.E.inv 2 2
  let c := TimeJump.column s.E 1
  let q := lowerWeight d (s.i+1)
  let u := coefficients Y e k l t c 0
  let v := coefficients Y e k l t c Y
  let g := slots d many
  let term (j : ℕ) := bilinear ((rawPole d j).submatrix g g) u v
  have before : s.i<d.corners.length := by rw [s.count]; omega
  have last : s.i+1<d.corners.length := by rw [s.count]; omega
  have i2 : 2≤s.i := by have a := s.count.symm.trans (corner_count d); omega
  have start : d.firstPart.length=0 := by rw [firstPart_length,left];rfl
  have origin : nodeAt d 0=d.horizonLower := start ▸ node_horizon_lower d
  have dh0 : d.A=0 := by simp [Data.A,left,Chain.lastY]
  have y0 : (nodeAt d 0).atY=0 := by rw [origin];exact dh0
  have Yp : 0<Y := by simpa [y0,s.dNode,Y] using ordered d h 0 s.i before (by omega)
  have ep : 0<e := en.positive
  have sp (i : Fin 3) : Spatial d (g i) := by fin_cases i <;> exact Spatial.right _
  have pos := positions d s many
  have coord (j : Fin 3) : (fun i => (rodAt d (position d (g i))).inv 2 j)=
      ![s.D.inv 2 j,s.E.inv 2 j,d.right.inv 2 j] := by
    change (fun i => (rodAt d ((position d ∘ slots d many) i)).inv 2 j)=_
    rw [pos]
    funext i;fin_cases i <;> simp [s.positions.1,s.positions.2.1,s.positions.2.2]
  have total : ∑ j∈range d.corners.length,term j=k^2*(e^2-c^2) := by
    have sum := raw_contraction d h g sp u v
    rw [coord 1,coord 2,ez] at sum
    exact sum.trans (limit_form Y e k l t c tu)
  have triple (j : ℕ) := projections d s many j
  have value (j : ℕ) := square_contraction g (allLower d j) (allUpper d j) u v
      (lowerWeight d j) (upperWeight d j)
  have early (j : ℕ) (hj : j<s.i) : term j≤0 := by
    let x := (nodeAt d j).atY
    have xy : x<Y := by simpa [s.dNode,x,Y] using ordered d h j s.i before hj
    have xp : 0≤x := by
      rcases Nat.eq_zero_or_pos j with rfl|jp
      · exact y0.ge
      · exact (y0 ▸ ordered d h 0 j (hj.trans before) jp).le
    have wt (nn : x≠0) : 0≤lowerWeight d j :=
      (mul_pos (by norm_num : (0:ℝ)<2) (h.lowerAxis _ _ _ (cutAt d j (hj.trans before))
        (by simpa [dh0] using nn))).le
    have mid := earlier_lower_columns d h s dn en ez hj
    have vj := value j
    rw [(triple j).1,(triple j).2,upper_outside d j _ _ hj,
      upper_outside d j (s.i+1) 2 (by omega),upper_outside d j (s.i+2) 2 (by omega)] at vj
    have bound := at_open Y e k l t c x (lowerWeight d j)
      ![lowerCol d j s.i 2,lowerCol d j (s.i+1) 2,lowerCol d j (s.i+2) 2] xp xy wt mid
    change bilinear ((rawPole d j).submatrix g g) u v≤0
    rw [rawPole,vj];simpa [u,v,dotProduct,Fin.sum_univ_three] using bound
  have loc :=  local_terminal_columns d h s dn en
  have pen : term s.i=0 := by
    have vj := value s.i
    rw [(triple _).1,(triple _).2,lower_outside d s.i _ _ (le_refl _),
      lower_own d h _ before,loc.1,upper_own d h _ before,
      upper_outside d s.i (s.i+1) 2 (by omega),upper_outside d s.i (s.i+2) 2 (by omega)] at vj
    change bilinear ((rawPole d s.i).submatrix g g) u v=0
    rw [rawPole,vj]
    simp [v,coefficients,dotProduct,Fin.sum_univ_three,c,e]
    field_simp [en.positive.ne']
    ring_nf; simp
  have termZ : term (s.i+1)=k^2*(Y+e)*q*(e^2-c^2)/e := by
    have vj := value (s.i+1)
    rw [(triple _).1,(triple _).2,lower_outside d (s.i+1) s.i _ (by omega),
      lower_outside d (s.i+1) _ _ (le_refl _),lower_own d h _ last,loc.2,upper_own d h _ last,
      upper_outside d (s.i+1) (s.i+2) 2 (by omega),bal] at vj
    have pair := TimeJump.axial_pairing s.E en
    have tc : t*TimeJump.column s.E 2=e := by
      simpa [TimeJump.generator,dotProduct,Fin.sum_univ_three,en.frame.inv_lower.2,ez,t,e] using pair
    change bilinear ((rawPole d (s.i+1)).submatrix g g) u v=_
    rw [rawPole,bal,vj]
    exact at_last Y e k l t c _ q ep tu tc
  have eSum : ∑ j∈range s.i,term j≤0 := sum_nonpos (fun j hj => early j (mem_range.mp hj))
  rw [s.count,sum_range_succ,sum_range_succ,pen,add_zero,termZ] at total
  have qpos : 0<q := lt_trans zero_lt_one mag
  have zpos : 0<(Y+e)*q-e := by
    nlinarith only [mul_pos Yp qpos,mul_pos ep (sub_pos.mpr (show 1<q from mag))]
  by_contra! bad
  have neg : e^2-c^2<0 := sub_neg.mpr bad
  have greater := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero nz) neg) zpos
  have eq := (eq_div_iff ep.ne').mp (show k^2*(e^2-c^2)-(∑ j∈range s.i,term j)=
    k^2*(Y+e)*q*(e^2-c^2)/e by linarith only [total])
  nlinarith only [eq,greater,mul_nonpos_of_nonpos_of_nonneg eSum ep.le]

#print axioms terminal_angular_bound
end
end VacuumBlackHoles.GeneralTransfer.TerminalAngular
