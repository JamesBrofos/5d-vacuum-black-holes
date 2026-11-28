import VacuumBlackHoles.SameSideChainTime
import VacuumBlackHoles.SameSideLattice

/-! Terminal cone ratio for arbitrary normalized raw finite-axis lists.
The terminal vector can have either orientation and any lattice index. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix Finset
open scoped Matrix

private theorem normalize (w : ℝ) (v : Fin 3 → ℝ) (hw : 0≤w) :
    w • poleSquare v = poleSquare (fun i => Real.sqrt w*v i) := by
  ext i j
  simp only [poleSquare,Matrix.smul_apply,smul_eq_mul]
  linear_combination -(v i*v j)*Real.sq_sqrt hw

private theorem sum_squares (s : Finset ℝ) (F : ℝ → M)
    (hs : ∀ z∈s,∃ v,F z=poleSquare v) :
    ∃ vs : List (Fin 3 → ℝ), (∑z∈s,F z)=(vs.map poleSquare).sum := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | insert z s hz ih =>
    obtain ⟨v,hv⟩ := hs z (mem_insert_self _ _)
    obtain ⟨vs,e⟩ := ih (fun k hk => hs k (mem_insert_of_mem hk))
    exact ⟨v::vs,by simp [Finset.sum_insert hz,hv,e]⟩

theorem signed_moment (p : Data) (h : Signed p) :
    ∃ H : Fin 3 → ℝ, ∃ vs : List (Fin 3 → ℝ),
      outerMoment p.alpha p.m p.t p.u p.q= -poleSquare H+(vs.map poleSquare).sum := by
  have positive (z : ℝ) (hz : z∈p.earlier.erase 0) : ∃ v,p.gramPole z=poleSquare v := by
    obtain ⟨l,c,r,eq,loc⟩ := earlier_decomposition p (mem_of_mem_erase hz)
    obtain ⟨v,hv⟩ := gram_lower_square p h l c r eq
    have pos := h.axialLower l c r eq (loc ▸ (ne_of_mem_erase hz))
    rw [loc] at hv
    exact ⟨_,hv.trans (normalize _ v (by linarith only [pos]))⟩
  obtain ⟨vs,sv⟩ := sum_squares (p.earlier.erase 0) p.gramPole positive
  obtain ⟨l,c,r,eq,loc⟩ := earlier_decomposition p (earlier_zero p)
  obtain ⟨v,hv⟩ := gram_lower_square p h l c r eq
  let w := -(2*rightResidue l c (r++[p.terminal]))
  have hw : 0≤w := by dsimp [w];linarith [h.horizonLower l c r eq loc]
  have first : p.gramPole 0= -poleSquare (fun i => Real.sqrt w*v i) := by
    rw [←normalize w v hw,←loc,hv]
    simp [w]
  refine ⟨fun i => Real.sqrt w*v i,vs,?_⟩
  rw [←finite_moment p h,←Finset.add_sum_erase _ p.gramPole (earlier_zero p),first,sv]

/-- The actual original terminal residues obey the quantitative primitive-vector
bound at all axis counts and without any restriction on either rotation. -/
theorem terminal_ratio (p : Data) (h : Signed p) (hm : p.m≠0) :
    (|p.m| + |p.t| * Real.sqrt ((p.h+p.S)/(1+p.S)))^2≤p.q/p.u := by
  have lower := time_length_bound p h
  have pos := canonical_positive p h
  have frac : 0<(p.h+p.S)/(1+p.S) := div_pos (add_pos h.horizon pos.1) (by linarith [pos.1])
  obtain ⟨H,vs,eq⟩ := signed_moment p h
  have bound := arbitrary_outer_ratio p.alpha p.m p.t p.u p.q H vs (lt_of_lt_of_le frac lower)
    h.right hm eq
  exact le_trans (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _)
    (Real.sqrt_nonneg _))) (add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt lower) (abs_nonneg _)) _) 2) bound

theorem balanced_final_direction (p : Data) (h : Signed p) (v : Direction)
    (hx : (v.x:ℝ)=p.m) (hy : (v.y:ℝ)=p.t) (smooth : |v.det exteriorR|=1)
    (balance : p.q=p.u) : v.x=0 := by
  have pos := canonical_positive p h
  have frac : 0<(p.h+p.S)/(1+p.S) := div_pos (add_pos h.horizon pos.1) (by linarith [pos.1])
  obtain ⟨H,vs,eq⟩ := signed_moment p h
  apply balanced_terminal_zero v p.alpha p.u p.q H vs smooth
    (lt_of_lt_of_le frac (time_length_bound p h)) h.right balance
  simpa only [hx,hy] using eq

#print axioms signed_moment
#print axioms terminal_ratio
#print axioms balanced_final_direction
end
end VacuumBlackHoles.SameSide.Chain
