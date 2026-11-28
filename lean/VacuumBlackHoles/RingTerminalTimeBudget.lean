import VacuumBlackHoles.RingPenultimateTimeMinor

/-! Retain the penultimate time pole and the terminal time value together.
The unbalanced result holds for an arbitrary preceding list and either spin. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix Finset

private def pairAt (M : M) (i j : Fin 3) (x y : ℝ) :=
  M i i*x^2+2*M i j*x*y+M j j*y^2

private theorem positive_pairs (vs : List (Fin 3→ℝ)) (i j : Fin 3) (x y : ℝ) :
    0≤pairAt ((vs.map poleSquare).sum) i j x y := by
  induction vs with
  | nil => simp [pairAt]
  | cons v vs ih =>
    have eq : pairAt (((v::vs).map poleSquare).sum) i j x y =
        (v i*x+v j*y)^2+pairAt ((vs.map poleSquare).sum) i j x y := by
      simp [pairAt,poleSquare];ring
    rw [eq];exact add_nonneg (sq_nonneg _) ih

/-- Every two-coordinate restriction of a signed moment with a negative
diagonal entry has nonpositive determinant. -/
theorem signed_two_row_minor (G : M) (i j : Fin 3) (neg : G i i<0)
    (H : Fin 3→ℝ) (vs : List (Fin 3→ℝ)) (mom : G= -poleSquare H+(vs.map poleSquare).sum) :
    G i i*G j j-(G i j)^2≤0 := by
  have kernel (x y : ℝ) (cancel : H i*x+H j*y=0) : 0≤pairAt G i j x y := by
    have eq : pairAt G i j x y= -(H i*x+H j*y)^2+pairAt ((vs.map poleSquare).sum) i j x y := by
      rw [mom];simp [pairAt,poleSquare];ring
    rw [eq,cancel];simpa using positive_pairs vs i j x y
  have nz : H i≠0 := by
    intro z
    have k := kernel 1 0 (by simp [z])
    simp [pairAt] at k
    exact neg.not_ge k
  have k := kernel (H j) (-H i) (by ring)
  have eq : (G i i*G j j-(G i j)^2)*(H i)^2 =
      G i i*pairAt G i j (H j) (-H i)-(G i i*H j-G i j*H i)^2 := by unfold pairAt;ring
  apply nonpos_of_mul_nonpos_left _ (sq_pos_of_ne_zero nz)
  rw [eq]
  exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg neg.le k) (sq_nonneg _))

theorem terminal_velocity_cap (p : Data) (h : Signed p) : p.u*(1-p.alpha^2)≤1 := by
  obtain ⟨H,vs,mom⟩ := signed_moment p h
  have pos := canonical_positive p h
  have vp := lt_of_lt_of_le (div_pos (add_pos h.horizon pos.1) (by linarith only [pos.1])) (time_length_bound p h)
  have minor := signed_two_row_minor (outerMoment p.alpha p.m p.t p.u p.q) 0 1 (by change p.alpha^2-1<0;linarith only [vp]) H vs mom
  change (p.alpha^2-1)*(1-p.u)-p.alpha^2≤0 at minor
  linarith only [minor]

theorem penultimate_time_value (p : Data) (h : Signed p) :
    p.Z*(1-1/p.P)+p.Y/(p.Z-p.Y)*(p.penultimateLower*p.last.upper.1^2)≤1-p.alpha^2 := by
  have mem : p.Y∈p.earlier := by simp [Data.earlier,before_penultimate,Data.penultimate]
  have non (x : ℝ) (hx : x∈p.earlier) : 0≤x/(p.Z-x)*p.gramPole x 0 0 := by
    by_cases zero : x=0
    · simp [zero]
    · exact mul_nonneg (div_nonneg (earlier_nonneg p h hx) (sub_pos.mpr (before_lt_terminal p h hx)).le)
        (positive_time_pole p h hx zero)
  have bound := single_le_sum non mem
  have sq : p.gramPole p.Y 0 0=p.penultimateLower*p.last.upper.1^2 := by
    rw [penultimate_gram_pole p h]
    simp [Data.penultimateColumn,poleSquare,pow_two]
  rw [sq] at bound
  rw [time_distance_sum p h]
  linarith only [bound]

theorem retained_time_pressure (p : Data) (h : Signed p) (zero : p.m=0) (unit : p.t^2=1) :
    (p.Z-p.Y)*(1-1/p.P)≤(1-p.alpha^2)*(1-p.Y/p.Z*p.penultimateLower/(p.q-1)) := by
  let r := p.penultimateLower
  let V := 1-p.alpha^2
  have pos := canonical_positive p h
  have rp : 0<r := mul_pos (by norm_num : (0:ℝ)<2) (h.axialLower _ _ [] (before_penultimate p) pos.2.2.ne')
  have yp := pos.2.2
  have zp := pos.2.1
  have diff : 0<p.Z-p.Y := by rw [(upper_positions p).1];linarith [(signed_last p h).positive]
  have qr := penultimate_comparison p h zero unit
  have q1 : 0<p.q-1 := by linarith only [qr,mul_pos (div_pos yp zp) rp]
  have val := penultimate_time_value p h
  have capt := penultimate_time_minor p h zero unit
  change V*(1/(p.q-1)-1/r)≤p.last.upper.1^2 at capt
  change p.Z*(1-1/p.P)+p.Y/(p.Z-p.Y)*(r*p.last.upper.1^2)≤V at val
  have min : V*(r/(p.q-1)-1)≤r*p.last.upper.1^2 := by
    convert mul_le_mul_of_nonneg_left capt rp.le using 1
    field_simp [rp.ne',q1.ne']
  have use := le_trans (add_le_add_right (mul_le_mul_of_nonneg_left min (div_pos yp diff).le) (p.Z*(1-1/p.P))) val
  change (p.Z-p.Y)*(1-1/p.P)≤V*(1-p.Y/p.Z*r/(p.q-1))
  apply (mul_le_mul_iff_right₀ zp).mp
  have a := mul_le_mul_of_nonneg_left use diff.le
  field_simp [diff.ne',q1.ne',zp.ne'] at a ⊢
  nlinarith only [a]

#print axioms terminal_velocity_cap
#print axioms retained_time_pressure
end
end VacuumBlackHoles.SameSide.Chain
