import VacuumBlackHoles.RingTerminalTimeBudget

/-! The signed angular minor after retaining the penultimate pole. All other
ordinary poles may be present and both angular momenta are arbitrary. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix Finset

private theorem normalized_square (w : ℝ) (v : Fin 3→ℝ) (hw : 0≤w) :
    w • poleSquare v=poleSquare (fun i=>Real.sqrt w*v i) := by
  ext i j
  simp only [poleSquare,Matrix.smul_apply,smul_eq_mul]
  linear_combination -(v i*v j)*Real.sq_sqrt hw

private theorem square_list (s : Finset ℝ) (F : ℝ→M) (hs : ∀ x∈s,∃ v,F x=poleSquare v) :
    ∃ vs : List (Fin 3→ℝ),(∑ x∈s,F x)=(vs.map poleSquare).sum := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | insert x s hx ih =>
    obtain ⟨v,ev⟩:=hs x (mem_insert_self _ _)
    obtain ⟨vs,es⟩:=ih (fun y hy=>hs y (mem_insert_of_mem hy))
    exact ⟨v::vs,by simp [sum_insert hx,ev,es]⟩

theorem post_removal_moment (p : Data) (h : Signed p) {x : ℝ} (mem : x∈p.earlier) (nz : x≠0) :
    ∃ H : Fin 3→ℝ,∃ vs : List (Fin 3→ℝ),
      outerMoment p.alpha p.m p.t p.u p.q-p.gramPole x= -poleSquare H+(vs.map poleSquare).sum := by
  let s:=p.earlier.erase x
  have origin : (0:ℝ)∈s := mem_erase.mpr ⟨Ne.symm nz,earlier_zero p⟩
  obtain ⟨l,c,r,cut,loc⟩ := earlier_decomposition p (earlier_zero p)
  obtain ⟨v,eq⟩ := gram_lower_square p h l c r cut
  let W:= -(2*rightResidue l c (r++[p.terminal]))
  have Wp : 0≤W := by dsimp [W];linarith only [h.horizonLower l c r cut loc]
  have neg : p.gramPole 0= -poleSquare (fun i=>Real.sqrt W*v i) := by
    rw [←normalized_square W v Wp,←loc,eq];simp [W]
  have pos (a : ℝ) (ha : a∈s.erase 0) : ∃ v,p.gramPole a=poleSquare v := by
    obtain ⟨l,c,r,cut,loc⟩:=earlier_decomposition p (mem_of_mem_erase (mem_of_mem_erase ha))
    obtain ⟨v,ev⟩:=gram_lower_square p h l c r cut
    have sg := h.axialLower l c r cut (loc ▸ (ne_of_mem_erase ha))
    rw [loc] at ev
    exact ⟨_,ev.trans (normalized_square _ v (by linarith only [sg]))⟩
  obtain ⟨vs,ev⟩:=square_list (s.erase 0) p.gramPole pos
  refine ⟨fun i=>Real.sqrt W*v i,vs,?_⟩
  rw [←finite_moment p h,←add_sum_erase _ p.gramPole mem,add_sub_cancel_left]
  change (∑ a∈s,p.gramPole a)=_
  rw [←add_sum_erase _ p.gramPole origin,neg,ev]

/-- The last angular jump obeys a quantitative lower bound on its absolute
value whenever the upper terminal magnitude lies between 1 and 1+r. -/
theorem terminal_spatial_minor (p : Data) (h : Signed p) (zero : p.m=0) (unit : p.t^2=1)
    (balanced : p.q=p.u) (qbig : 1<p.q) (near : p.q-1<p.penultimateLower) :
    1-(TimeJump.column p.last 1/p.last.length)^2≤(p.q-1)/p.penultimateLower := by
  let z:=TimeJump.column p.last 1/p.last.length
  let r:=p.penultimateLower
  let G:=outerMoment p.alpha p.m p.t p.u p.q-p.gramPole p.Y
  have mem : p.Y∈p.earlier := by simp [Data.earlier,before_penultimate,Data.penultimate]
  obtain ⟨H,vs,mom⟩:=post_removal_moment p h mem (canonical_positive p h).2.2.ne'
  have g2 : G 2 2=p.q-1-r := by simp [G,penultimate_gram_pole p h,poleSquare,outerMoment,Data.penultimateColumn,zero,unit,r];ring
  have g1 : G 1 1=1-p.q-r*z^2 := by
    simp [G,penultimate_gram_pole p h,poleSquare,outerMoment,Data.penultimateColumn,←balanced,z,r,pow_two]
  have g21 : G 2 1= -r*z := by
    simp [G,penultimate_gram_pole p h,poleSquare,outerMoment,Data.penultimateColumn,zero,z,r]
  have neg : G 2 2<0 := by rw [g2];change p.q-1<r at near;linarith only [near]
  have bound := signed_two_row_minor G 2 1 neg H vs mom
  rw [g2,g1,g21] at bound
  have rp : 0<r := lt_trans (sub_pos.mpr qbig) near
  change 1-z^2≤(p.q-1)/r
  apply (le_div_iff₀ rp).mpr
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr qbig)).mp
  nlinarith only [bound]

#print axioms terminal_spatial_minor
end
end VacuumBlackHoles.SameSide.Chain
