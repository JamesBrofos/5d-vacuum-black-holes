import BlackLens.RingTerminalAngularBound
import BlackLens.RingOneSidedHorizonMass

/-! The three terminal angular rows have a nonnegative mixed contraction at
the two horizon endpoints. This sign holds for arbitrary earlier rods. -/
namespace BlackLens.GeneralTransfer.TerminalAngular
noncomputable section
open Matrix SameSide SameSide.Chain GeneralGram GeneralGram.Indexed HorizonRow Finset
open scoped Matrix

private def tailSlots (d : GeneralTransfer.Data) (n : 2≤d.rightAxes.length) : Fin 3→RawSlot d :=
  ![endSlot d ⟨2,by omega⟩,endSlot d ⟨1,by omega⟩,endSlot d ⟨0,by omega⟩]

private theorem tail_positions (d : GeneralTransfer.Data) (s : LastSites d) (n : 2≤d.rightAxes.length) :
    position d ∘ tailSlots d n=![s.i,s.i+1,s.i+2] := by
  have eq := s.count.symm.trans (corner_count d)
  funext j
  fin_cases j
  · change d.leftAxes.length+d.rightAxes.length+1-2+1=s.i;omega
  · change d.leftAxes.length+d.rightAxes.length+1-1+1=s.i+1;omega
  · change d.leftAxes.length+d.rightAxes.length+1-0+1=s.i+2;omega

private theorem early_pair (Y e a z h x w : ℝ) (vals : Vec) (zero : x=0 ∨ h≤x)
    (hh : 0<h) (wp : x≠0→0≤w) (rel : relation Y e 1 a 1 (-e*z) x (vals 0) (vals 1) (vals 2)=0) :
    w*(coefficients Y e 1 a 1 (-e*z) 0 ⬝ᵥ vals)*(coefficients Y e 1 a 1 (-e*z) h ⬝ᵥ vals)≥0 := by
  let v:=vals 0-a*vals 1-vals 2
  have both (y : ℝ) : coefficients Y e 1 a 1 (-e*z) y ⬝ᵥ vals=(y-x)*v := by
    simp [coefficients,dotProduct,Fin.sum_univ_three]
    unfold v relation at *
    linarith only [rel]
  rw [both,both]
  rcases zero with z0|xh
  · simp [z0]
  · have x0:=hh.trans_le xh
    have pos:=mul_nonneg (mul_nonneg (wp x0.ne') (mul_nonneg x0.le (sub_nonneg.mpr xh))) (sq_nonneg v)
    nlinarith only [pos]

theorem terminal_horizon_contraction (d : GeneralTransfer.Data) (h : Signed d) (s : LastSites d)
    (left : d.leftAxes=[]) (many : 2≤d.rightAxes.length) (a z : ℝ)
    (dn : NormalAxis s.D) (en : NormalAxis s.E)
    (D : s.D.inv 2=![0,1,a]) (E : s.E.inv 2=![0,0,1]) (jump : TimeJump.column s.E 1= -s.E.length*z)
    (pen : lowerWeight d s.i=upperWeight d s.i)
    (term : lowerWeight d (s.i+1)=upperWeight d (s.i+1)) :
    0≤s.Y*(s.Y-d.h)*upperWeight d s.i*(1-(a-z)^2)+
      (s.E.length^2-(s.Y+s.E.length)*(s.Y+s.E.length-d.h)*upperWeight d (s.i+1))*(1-z^2) := by
  let e:=s.E.length
  let Y:=s.Y
  let g:=tailSlots d many
  let u:=coefficients Y e 1 a 1 (-e*z) 0
  let v:=coefficients Y e 1 a 1 (-e*z) d.h
  let f (j : ℕ):=bilinear ((rawPole d j).submatrix g g) u v
  have sp (i : Fin 3) : Spatial d (g i) := by fin_cases i <;> exact Spatial.right _
  have pos := tail_positions d s many
  have coord (j : Fin 3) : (fun i => (rodAt d (position d (g i))).inv 2 j)=
      ![s.D.inv 2 j,s.E.inv 2 j,d.right.inv 2 j] := by
    change (fun i => (rodAt d ((position d ∘ tailSlots d many) i)).inv 2 j)=_
    rw [pos]
    funext i;fin_cases i <;> simp [s.positions.1,s.positions.2.1,s.positions.2.2]
  have total : ∑ j∈range d.corners.length,f j=e^2*(1-z^2) := by
    have eq:=raw_contraction d h g sp u v
    rw [coord 1,coord 2,D,E] at eq
    apply eq.trans
    simp [u,v,coefficients,Data.right,dotProduct,Fin.sum_univ_three];ring
  have rows (j : ℕ) :
      allLower d j ∘ g=![lowerCol d j s.i 2,lowerCol d j (s.i+1) 2,lowerCol d j (s.i+2) 2] ∧
      allUpper d j ∘ g=![upperCol d j s.i 2,upperCol d j (s.i+1) 2,upperCol d j (s.i+2) 2] := by
    have indices (i : Fin 3) : position d (g i)=![s.i,s.i+1,s.i+2] i := congrFun pos i
    have axial (i : Fin 3) : nativeRow d (g i)=2 := by fin_cases i <;> rfl
    constructor <;> funext i <;> simp only [Function.comp_apply,allLower,allUpper,indices,axial] <;> fin_cases i <;> rfl
  have value (j : ℕ) := square_contraction g (allLower d j) (allUpper d j) u v (lowerWeight d j) (upperWeight d j)
  have before : s.i<d.corners.length := by rw [s.count];omega
  have last : s.i+1<d.corners.length := by rw [s.count];omega
  obtain ⟨origin,A,B,_⟩:=head_sites d left
  have at0 : (nodeAt d 0).atY=0 := by rw [show nodeAt d 0=d.horizonLower by simpa [origin] using node_horizon_lower d];exact A
  have atH : (nodeAt d 1).atY=d.h := by rw [show nodeAt d 1=d.horizonUpper by simpa [origin] using node_horizon_upper d];exact B
  have early (j : ℕ) (hj : j<s.i) : 0≤f j := by
    let x:=(nodeAt d j).atY
    have half : x=0 ∨ d.h≤x := by
      rcases Nat.eq_zero_or_pos j with rfl|jp
      · exact Or.inl at0
      · apply Or.inr
        rcases eq_or_lt_of_le (show 1≤j by omega) with eq|gt
        · subst j;exact atH.ge
        · exact (atH ▸ ordered d h 1 j (hj.trans before) gt).le
    have wt (nn : x≠0) : 0≤lowerWeight d j :=
      (mul_pos (by norm_num : (0:ℝ)<2) (h.lowerAxis _ _ _ (cutAt d j (hj.trans before))
        (by simpa [A] using nn))).le
    have ker:=earlier_lower_columns d h s dn en (by rw [E];rfl) hj
    rw [D,E,jump] at ker
    let vals : Vec:=![lowerCol d j s.i 2,lowerCol d j (s.i+1) 2,lowerCol d j (s.i+2) 2]
    have good:=early_pair Y e a z d.h x (lowerWeight d j) vals half h.horizon wt ker
    have eq:=value j
    rw [(rows _).1,(rows _).2,upper_outside d j _ _ hj,upper_outside d j (s.i+1) 2 (by omega),
      upper_outside d j (s.i+2) 2 (by omega)] at eq
    change 0≤bilinear ((rawPole d j).submatrix g g) u v
    rw [rawPole,eq]
    simpa [u,v,vals,dotProduct,Fin.sum_univ_three] using good
  have loc:=local_terminal_columns d h s dn en
  have tc:=TimeJump.axial_pairing s.E en
  have es : TimeJump.column s.E 2=e := by simpa [TimeJump.generator,E,dotProduct,Fin.sum_univ_three,e] using tc
  have ep : 0<e:=en.positive
  have read1 : lowerCol d s.i (s.i+2) 2= -z := by rw [loc.1,jump];field_simp [en.positive.ne']
  have read2 : upperCol d (s.i+1) s.i 2=a-z := by rw [loc.2,D,jump,es];change (1*(-e*z)+a*e)/e=a-z;field_simp [ep.ne'];ring
  have fy : f s.i = -upperWeight d s.i*Y*(Y-d.h)*(1-(a-z)^2) := by
    have eq:=value s.i
    rw [(rows _).1,(rows _).2,lower_outside d s.i _ _ (le_refl _),lower_own d h _ before,read1,
      upper_own d h _ before,upper_outside d s.i (s.i+1) 2 (by omega),
      upper_outside d s.i (s.i+2) 2 (by omega),pen] at eq
    change bilinear ((rawPole d s.i).submatrix g g) u v=_
    rw [rawPole,pen,eq]
    simp [u,v,coefficients,dotProduct,Fin.sum_univ_three];ring
  have fz : f (s.i+1)=upperWeight d (s.i+1)*(Y+e)*(Y+e-d.h)*(1-z^2) := by
    have eq:=value (s.i+1)
    rw [(rows _).1,(rows _).2,lower_outside d (s.i+1) s.i _ (by omega),lower_outside d (s.i+1) _ _ (le_refl _),
      lower_own d h _ last,read2,upper_own d h _ last,upper_outside d (s.i+1) (s.i+2) 2 (by omega),term] at eq
    change bilinear ((rawPole d (s.i+1)).submatrix g g) u v=_
    rw [rawPole,term,eq]
    simp [u,v,coefficients,dotProduct,Fin.sum_univ_three];ring
  have non:=sum_nonneg (s:=range s.i) (fun j hj=>early j (mem_range.mp hj))
  rw [s.count,sum_range_succ,sum_range_succ,fy,fz] at total
  change 0≤Y*(Y-d.h)*_*(1-(a-z)^2)+(e^2-(Y+e)*(Y+e-d.h)*_)*(1-z^2)
  linarith only [non,total]

#print axioms terminal_horizon_contraction
end
end BlackLens.GeneralTransfer.TerminalAngular
