import VacuumBlackHoles.RingTerminalAngularBound

/-! The exact positive angular factor for the weighted terminal Cauchy inequality.
The factor retains the upper horizon and allows arbitrary penultimate winding and frame orientation. -/
namespace VacuumBlackHoles.GeneralTransfer.TerminalAngular
noncomputable section
open Matrix SameSide SameSide.Chain GeneralGram GeneralGram.Indexed Finset
open scoped Matrix BigOperators

def weightedSlots (d : GeneralTransfer.Data) (n : 2≤d.rightAxes.length) : Fin 3 → RawSlot d :=
  ![endSlot d ⟨2,by omega⟩,endSlot d ⟨1,by omega⟩,endSlot d ⟨0,by omega⟩]

theorem weighted_positions (d : GeneralTransfer.Data) (s : LastSites d) (n : 2≤d.rightAxes.length) :
    position d ∘ weightedSlots d n=![s.i,s.i+1,s.i+2] := by
  have eq := s.count.symm.trans (corner_count d)
  funext j
  fin_cases j
  · change d.leftAxes.length+d.rightAxes.length+1-2+1=s.i
    omega
  · change d.leftAxes.length+d.rightAxes.length+1-1+1=s.i+1
    omega
  · change d.leftAxes.length+d.rightAxes.length+1-0+1=s.i+2
    omega

theorem weighted_projections (d : GeneralTransfer.Data) (s : LastSites d) (n : 2≤d.rightAxes.length) (j : ℕ) :
    allLower d j ∘ weightedSlots d n=![lowerCol d j s.i 2,lowerCol d j (s.i+1) 2,lowerCol d j (s.i+2) 2] ∧
    allUpper d j ∘ weightedSlots d n=![upperCol d j s.i 2,upperCol d j (s.i+1) 2,upperCol d j (s.i+2) 2] := by
  have pos := weighted_positions d s n
  have pos' (a : Fin 3) : position d (weightedSlots d n a)=![s.i,s.i+1,s.i+2] a := congrFun pos a
  have row (a : Fin 3) : nativeRow d (weightedSlots d n a)=2 := by fin_cases a <;> rfl
  constructor <;> funext a <;> simp only [Function.comp_apply,allLower,allUpper,pos',row] <;>
    fin_cases a <;> rfl


def tailReading (d : GeneralTransfer.Data) (s : LastSites d) (j : ℕ) :=
  -TimeJump.column s.E 1*lowerCol d j (s.i+1) 2+s.E.length*lowerCol d j (s.i+2) 2

private theorem at_open_exact (Y e k l t c x w : ℝ) (vals : Vec) (xy : x<Y) (unit : t^2=1)
    (rel : relation Y e k l t c x (vals 0) (vals 1) (vals 2)=0) :
    w*(coefficients Y e k l t c 0 ⬝ᵥ vals)*(coefficients Y e k l t c Y ⬝ᵥ vals)=
      -k^2*(x/(Y-x)*w*(-c*vals 1+e*vals 2)^2) := by
  let v:=t*vals 0-l*vals 1-k*t*vals 2
  have read (y : ℝ) : coefficients Y e k l t c y ⬝ᵥ vals=(y-x)*v := by
    simp [coefficients,dotProduct,Fin.sum_univ_three]
    unfold v relation at *
    linarith only [rel]
  have side : (Y-x)*v=k*t*(-c*vals 1+e*vals 2) := by
    rw [←read];simp [coefficients,dotProduct,Fin.sum_univ_three];ring
  rw [read,read]
  field_simp [(sub_pos.mpr xy).ne']
  have sq:=congrArg (fun b:ℝ=>b^2) side
  simp only [mul_pow,unit,mul_one] at sq
  linear_combination -x*w*sq

theorem weighted_angular_identity (d : GeneralTransfer.Data) (h : Signed d) (s : LastSites d)
    (many : 2≤d.rightAxes.length) (dn : NormalAxis s.D) (en : NormalAxis s.E)
    (ez : s.E.inv 2 1=0) (tu : (s.E.inv 2 2)^2=1) (nz : s.D.inv 2 1≠0)
    (bal : upperWeight d (s.i+1)=lowerWeight d (s.i+1)) :
    let e:=s.E.length
    let c:=TimeJump.column s.E 1
    let q:=lowerWeight d (s.i+1)
    (∑j∈range s.i,(nodeAt d j).atY/(s.Y-(nodeAt d j).atY)*lowerWeight d j*(tailReading d s j)^2)=
      ((s.Y+e)*q-e)*(e^2-c^2)/e := by
  let e := s.E.length
  let Y := s.Y
  let k := s.D.inv 2 1
  let l := s.D.inv 2 2
  let t := s.E.inv 2 2
  let c := TimeJump.column s.E 1
  let q := lowerWeight d (s.i+1)
  let u := coefficients Y e k l t c 0
  let v := coefficients Y e k l t c Y
  let g := weightedSlots d many
  let term (j : ℕ) := bilinear ((rawPole d j).submatrix g g) u v
  have before : s.i<d.corners.length := by rw [s.count]; omega
  have last : s.i+1<d.corners.length := by rw [s.count]; omega
  have ep : 0<e := en.positive
  have sp (i : Fin 3) : Spatial d (g i) := by fin_cases i <;> exact Spatial.right _
  have pos := weighted_positions d s many
  have coord (j : Fin 3) : (fun i => (rodAt d (position d (g i))).inv 2 j)=
      ![s.D.inv 2 j,s.E.inv 2 j,d.right.inv 2 j] := by
    change (fun i => (rodAt d ((position d ∘ weightedSlots d many) i)).inv 2 j)=_
    rw [pos]
    funext i;fin_cases i <;> simp [s.positions.1,s.positions.2.1,s.positions.2.2]
  have total : ∑ j∈range d.corners.length,term j=k^2*(e^2-c^2) := by
    have sum := raw_contraction d h g sp u v
    rw [coord 1,coord 2,ez] at sum
    exact sum.trans (limit_form Y e k l t c tu)
  have triple (j : ℕ) := weighted_projections d s many j
  have value (j : ℕ) := square_contraction g (allLower d j) (allUpper d j) u v
      (lowerWeight d j) (upperWeight d j)
  let energy (j : ℕ) := (nodeAt d j).atY/(Y-(nodeAt d j).atY)*lowerWeight d j*(tailReading d s j)^2
  have early (j : ℕ) (hj : j<s.i) : term j= -k^2*energy j := by
    let x := (nodeAt d j).atY
    have xy : x<Y := by simpa [s.dNode,x,Y] using ordered d h j s.i before hj
    have ker := earlier_lower_columns d h s dn en ez hj
    have vj := value j
    rw [(triple j).1,(triple j).2,upper_outside d j _ _ hj,
      upper_outside d j (s.i+1) 2 (by omega),upper_outside d j (s.i+2) 2 (by omega)] at vj
    have eq := at_open_exact Y e k l t c x (lowerWeight d j)
      ![lowerCol d j s.i 2,lowerCol d j (s.i+1) 2,lowerCol d j (s.i+2) 2] xy tu ker
    change bilinear ((rawPole d j).submatrix g g) u v=_
    rw [rawPole,vj]
    simpa [u,v,energy,tailReading,c,e,x,dotProduct,Fin.sum_univ_three] using eq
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
  have esum : (∑j∈range s.i,term j)= -k^2*(∑j∈range s.i,energy j) := by
    rw [mul_sum];exact sum_congr rfl (fun j hj=>early j (mem_range.mp hj))
  rw [s.count,sum_range_succ,sum_range_succ,esum,pen,add_zero,termZ] at total
  change (∑j∈range s.i,energy j)=((Y+e)*q-e)*(e^2-c^2)/e
  apply (eq_div_iff ep.ne').mpr
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  field_simp [ep.ne'] at total
  linarith only [total]

#print axioms weighted_angular_identity
end
end VacuumBlackHoles.GeneralTransfer.TerminalAngular
