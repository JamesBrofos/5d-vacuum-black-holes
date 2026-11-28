import VacuumBlackHoles.SameSideChainTerminal

/-! Retain an arbitrary positive nonterminal pole in the original one-sided
time and angular moments. In particular it may be the penultimate node. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix Finset
open scoped Matrix

theorem time_distance_sum (p : Data) (h : Signed p) :
    1-p.alpha^2 = p.Z*(1-1/p.P) + ∑ z ∈ p.earlier, z/(p.Z-z)*p.gramPole z 0 0 := by
  have atZ := time_partial p h
  rw [terminal_time p h] at atZ
  have inf := congrArg (fun m : M => m 0 0) (finite_moment p h)
  change (∑ z ∈ p.earlier, p.gramPole z) 0 0 = p.alpha^2-1 at inf
  rw [Matrix.sum_apply] at inf
  have term : p.Z*(1/p.P-1) = ∑ z ∈ p.earlier, (1+z/(p.Z-z))*p.gramPole z 0 0 := by
    rw [atZ,add_sub_cancel_left,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    field_simp [(sub_pos.mpr (before_lt_terminal p h hz)).ne']
    ring
  simp only [add_mul,one_mul,Finset.sum_add_distrib,inf] at term
  linarith

theorem retained_time_bound (p : Data) (h : Signed p) {z : ℝ} (hz : z ∈ p.earlier) :
    z/(p.Z-z)*p.gramPole z 0 0 < 1-p.alpha^2 := by
  have good (x : ℝ) (hx : x ∈ p.earlier) : 0 ≤ x/(p.Z-x)*p.gramPole x 0 0 := by
    by_cases eq : x = 0
    · simp [eq]
    · exact mul_nonneg (div_nonneg (earlier_nonneg p h hx) (sub_pos.mpr (before_lt_terminal p h hx)).le)
        (positive_time_pole p h hx eq)
  have le := Finset.single_le_sum good hz
  have pos : 0 < p.Z*(1-1/p.P) := by
    have hp := (pressure_lower p h).2
    exact mul_pos (canonical_positive p h).2.1 (sub_pos.mpr ((div_lt_one (by linarith)).2 hp))
  rw [time_distance_sum p h]
  linarith only [le,pos]

private def pair (m : M) (x y : ℝ) := m 0 0*x^2+2*m 0 2*x*y+m 2 2*y^2

private theorem pair_square (w : ℝ) (v : Fin 3 → ℝ) (x y : ℝ) :
    pair (w • poleSquare v) x y = w*(v 0*x+v 2*y)^2 := by
  simp only [pair,poleSquare,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem pair_sum (s : Finset ℝ) (G : ℝ → M) (x y : ℝ) :
    pair (∑ z ∈ s, G z) x y = ∑ z ∈ s, pair (G z) x y := by
  simp only [pair,Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]

private theorem earlier_square (p : Data) (h : Signed p) {z : ℝ} (hz : z ∈ p.earlier) :
    ∃ (w : ℝ) (v : Fin 3 → ℝ), p.gramPole z = w • poleSquare v ∧ (z ≠ 0 → 0 < w) := by
  obtain ⟨l,c,r,cut,loc⟩ := earlier_decomposition p hz
  obtain ⟨v,eq⟩ := gram_lower_square p h l c r cut
  exact ⟨_,v,loc ▸ eq,fun ne => mul_pos (by norm_num) (h.axialLower l c r cut (loc ▸ ne))⟩

theorem retained_minor (p : Data) (h : Signed p) {z : ℝ} (hz : z ∈ p.earlier)
    (m : M) (eq : m = outerMoment p.alpha p.m p.t p.u p.q-p.gramPole z) (neg : m 0 0 < 0) :
    m 0 0 * m 2 2 - (m 0 2)^2 ≤ 0 := by
  obtain ⟨w,v,origin,_⟩ := earlier_square p h (earlier_zero p)
  have sum : m = ∑ x ∈ p.earlier.erase z, p.gramPole x := by
    rw [eq,←finite_moment p h,←Finset.add_sum_erase _ p.gramPole hz]
    abel
  have kernel (x y : ℝ) (zero : v 0*x+v 2*y = 0) : 0 ≤ pair m x y := by
    rw [sum,pair_sum]
    apply Finset.sum_nonneg
    intro b hb
    by_cases bz : b=0
    · rw [bz,origin,pair_square,zero]; simp
    · obtain ⟨u,t,et,pu⟩ := earlier_square p h (Finset.mem_of_mem_erase hb)
      rw [et,pair_square]
      exact mul_nonneg (pu bz).le (sq_nonneg _)
  have nv : v 0 ≠ 0 := by
    intro vz
    have := kernel 1 0 (by simp [vz])
    simp [pair] at this
    linarith
  have k := kernel (v 2) (-(v 0)) (by ring)
  have id : (m 0 0*m 2 2-(m 0 2)^2)*(v 0)^2 =
      m 0 0 * pair m (v 2) (-(v 0)) - (m 0 0*v 2-m 0 2*v 0)^2 := by unfold pair; ring
  apply nonpos_of_mul_nonpos_left _ (sq_pos_of_ne_zero nv)
  rw [id]
  exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg neg.le k) (sq_nonneg _))

/-- A zero-slope unit terminal generator gives a strict comparison at any
earlier positive pole with a positive component along the last finite axis. -/
theorem retained_angular_bound (p : Data) (h : Signed p) {z : ℝ} (hz : z ∈ p.earlier)
    (zp : 0 < z) (m0 : p.m=0) (tunit : p.t^2=1) (rpos : 0 < p.gramPole z 2 2) :
    1+z/p.Z*p.gramPole z 2 2 < p.q := by
  let a := p.gramPole z 0 0
  let b := p.gramPole z 0 2
  let r := p.gramPole z 2 2
  let V := 1-p.alpha^2
  have ap : 0 ≤ a := positive_time_pole p h hz zp.ne'
  have Zp := (canonical_positive p h).2.1
  have zpZ := sub_pos.mpr (before_lt_terminal p h hz)
  have vb : z/(p.Z-z)*a < V := retained_time_bound p h hz
  have vp : 0 < V := lt_of_le_of_lt (mul_nonneg (div_nonneg zp.le zpZ.le) ap) vb
  have square : b^2 = a*r := by
    obtain ⟨w,v,eq,_⟩ := earlier_square p h hz
    simp only [a,b,r,eq,poleSquare,Matrix.smul_apply,smul_eq_mul]
    ring
  let G := outerMoment p.alpha p.m p.t p.u p.q-p.gramPole z
  have g0 : G 0 0 = -V-a := by simp [G,outerMoment,V,a]
  have g2 : G 2 2 = p.q-1-r := by simp [G,outerMoment,m0,tunit,r];ring
  have g02 : G 0 2 = -b := by simp [G,outerMoment,m0,b]
  have minor := retained_minor p h hz G rfl (by rw [g0]; linarith)
  rw [g0,g2,g02,neg_sq,square] at minor
  have bound : V*(r-(p.q-1)) ≤ (p.q-1)*a := by linarith only [minor]
  have qr : 0 < p.q-1 := by
    by_contra! bad
    have pos : 0 < V*(r-(p.q-1)) := mul_pos vp (by change 0 < r at rpos; linarith)
    linarith only [bound,pos,mul_nonpos_of_nonpos_of_nonneg bad ap]
  have strict : z*a < V*(p.Z-z) := by
    apply (div_lt_iff₀ zpZ).mp
    convert vb using 1
    ring
  have both := lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound zp.le)
    (by simpa only [mul_left_comm] using mul_lt_mul_of_pos_left strict qr)
  have final : z*r < p.Z*(p.q-1) := by
    apply lt_of_mul_lt_mul_left (a := V)
    linarith only [both]
    all_goals positivity
  have : z / p.Z * r < p.q-1 := by
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ Zp).2 (by linarith only [final])
  linarith

#print axioms time_distance_sum
#print axioms retained_angular_bound
end
end VacuumBlackHoles.SameSide.Chain
