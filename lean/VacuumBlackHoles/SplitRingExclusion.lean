import VacuumBlackHoles.SplitLatticeMatrices
import VacuumBlackHoles.SplitCornerProducts
import VacuumBlackHoles.SplitWitness

/-! The two ordinary corners of L,D,H,E,R cannot both balance if the two
outer slopes have magnitude at least one. All scalar identities used here
follow from the signed spectral matrices. -/
namespace VacuumBlackHoles.Split
noncomputable section

private theorem shift_excess (p : Data) (h : Signed p) (left : p.ell = p.s)
    (slope : 1 ≤ p.a^2) : 1 < p.ell^2 * (p.beta^2-1) := by
  have nz : p.a ≠ 0 := by intro z; rw [z] at slope; norm_num at slope
  have P := nonzero_balanced_residue p h left nz
  have ppos : 0 < p.ell := by linarith
  have det := left_corner_determinant p h
  change p.ell*p.a^2 ≤ (p.s-1)*(1-p.ell*(1-p.beta^2)) at det
  rw [← left] at det
  have gap : 1 ≤ p.ell*(p.ell-1)*(p.beta^2-1) := by
    nlinarith [mul_le_mul_of_nonneg_left slope ppos.le]
  have pos : 0 < p.beta^2-1 := by
    by_contra! bad
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos ppos (sub_pos.mpr P)).le bad]
  nlinarith [mul_pos ppos pos]

private theorem one_end_bounds (p : Data) (h : Signed p)
    (left : p.ell = p.s) (right : p.q = p.u) (slope : 1 ≤ p.a^2)
    (small : 2*p.Y < 1) :
    p.Y*(p.Z*p.q) < p.e ∧ p.Y*p.ell < p.e*p.q^2*p.Z := by
  have el : 0 < p.ell := by dsimp [Data.ell]; linarith [h.l]
  have qq : 0 < p.q := by dsimp [Data.q]; linarith [h.ep]
  have hd : 0 < p.upperD := by dsimp [Data.upperD]; linarith [h.dp]
  have yy : 0 < p.Y := by dsimp [Data.Y]; linarith [h.d,h.horizon]
  have ww : 0 < p.W := by dsimp [Data.W]; linarith [h.e,h.horizon]
  have zz : 0 < p.Z := by dsimp [Data.Z]; linarith [h.e]
  have ell2 := sq_pos_of_pos el
  have excess : 1/p.ell^2 < p.beta^2-1 :=
    (div_lt_iff₀ ell2).2 (by simpa [mul_comm] using shift_excess p h left slope)
  have beta : 1 < p.beta^2 := by linarith [div_pos one_pos ell2]
  have id := shifted_time_identity p h
  rw [← left, ← sq] at id
  have positive : 0 < (p.e/(p.Z*p.q)-p.Y)*p.beta^2 := by
    have part := mul_lt_mul_of_pos_left excess (show 0 < 1-p.Y by linarith)
    have surplus := div_pos (show 0 < 1-2*p.Y by linarith) ell2
    have nonneg := div_nonneg (mul_nonneg (mul_pos h.horizon hd).le (sq_nonneg p.f)) h.d.le
    linear_combination (norm := ring_nf) -id + part + surplus + nonneg
    norm_num
  have ub : p.Y < p.e/(p.Z*p.q) := by
    by_contra! le
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) (sq_nonneg _))) positive
  have pressure := outer_corner_product p h
  rw [← right] at pressure
  have eq : (p.q*p.q-1)*p.e =
      1+p.Y*p.ell*p.beta^2/p.Z+p.J^2/(p.h*p.upperD*p.W) :=
    (eq_div_iff h.e.ne').mp (by linarith)
  have x := div_nonneg (sq_nonneg p.J) (mul_pos (mul_pos h.horizon hd) ww).le
  have gain := mul_lt_mul_of_pos_left beta (mul_pos yy el)
  constructor
  · exact (lt_div_iff₀ (mul_pos zz qq)).mp ub
  · have lt : p.Y*p.ell/p.Z < (p.q*p.q-1)*p.e :=
      calc p.Y*p.ell/p.Z < p.Y*p.ell*p.beta^2/p.Z :=
             div_lt_div_of_pos_right (by simpa using gain) zz
           _ < _ := by rw [eq]; linarith
    have l := (div_lt_iff₀ zz).mp lt
    nlinarith [mul_pos h.e zz]

/-- Native matrix exclusion with positive finite lengths and both spins unrestricted. -/
theorem no_two_balanced_outer_slopes (p : Data) (h : Signed p)
    (ha : 1 ≤ |p.a|) (hb : 1 ≤ |p.b|) :
    ¬ (p.ell = p.s ∧ p.q = p.u) := by
  rintro ⟨left,right⟩
  have aa : 1 ≤ p.a^2 := by nlinarith [sq_abs p.a, mul_self_le_mul_self zero_le_one ha]
  have bb : 1 ≤ p.b^2 := by nlinarith [sq_abs p.b, mul_self_le_mul_self zero_le_one hb]
  have a0 : p.a ≠ 0 := by intro z; rw [z] at aa; norm_num at aa
  have b0 : p.b ≠ 0 := by intro z; rw [z] at bb; norm_num at bb
  have yy : 0 < p.Y := by dsimp [Data.Y]; linarith [h.d,h.horizon]
  have ww : 0 < p.W := by dsimp [Data.W]; linarith [h.e,h.horizon]
  have zz : 0 < p.Z := by dsimp [Data.Z]; linarith [h.e]
  have el : 0 < p.ell := by dsimp [Data.ell]; linarith [h.l]
  have qq : 0 < p.q := by dsimp [Data.q]; linarith [h.ep]
  have en := split_horizon_energy_bound p h left right a0 b0
  have yfloor := mul_le_mul_of_nonneg_left (show 3 ≤ p.a^2+2*|p.a| by linarith) yy.le
  have wfloor := mul_le_mul_of_nonneg_left (show 3 ≤ p.b^2+2*|p.b| by linarith) ww.le
  obtain ⟨upper,lower⟩ := one_end_bounds p h left right aa (by linarith [h.horizon])
  obtain ⟨_,reY,_,_,reP,reS,_,reQ,reU,_⟩ := reflect_data p
  have reZ : p.reflect.Z = p.Z := by simp [Data.reflect,Data.Z,Data.Y,Data.h]; ring
  obtain ⟨upper',lower'⟩ := one_end_bounds p.reflect (reflected_signed p h)
    (by rw [reP,reS,right]) (by rw [reQ,reU,left]) bb (by rw [reY]; linarith [h.horizon])
  rw [reY,reZ,reQ,←left] at upper'
  rw [reY,reZ,reP,←right,reQ,←left] at lower'
  change p.W*(p.Z*p.ell) < p.d at upper'
  change p.W*p.q < p.d*p.ell^2*p.Z at lower'
  have de : p.d*p.e < p.Y*p.W := by
    have eq : p.Y*p.W - p.d*p.e = p.h*p.Z := by unfold Data.Z Data.Y Data.W; ring
    linarith [mul_pos h.horizon zz]
  have U : p.Y*p.W*(p.ell*p.q*p.Z^2) < p.d*p.e :=
    calc _ = (p.Y*(p.Z*p.q))*(p.W*(p.Z*p.ell)) := by ring
         _ < p.e*p.d := (mul_lt_mul_of_pos_right upper (by positivity)).trans (mul_lt_mul_of_pos_left upper' h.e)
         _ = _ := mul_comm _ _
  have L : p.Y*p.W < p.d*p.e*(p.ell*p.q*p.Z^2) := by
    apply lt_of_mul_lt_mul_right (a := p.ell*p.q)
    calc _ = (p.Y*p.ell)*(p.W*p.q) := by ring
         _ < (p.e*p.q^2*p.Z)*(p.d*p.ell^2*p.Z) :=
           (mul_lt_mul_of_pos_right lower (by positivity)).trans (mul_lt_mul_of_pos_left lower' (mul_pos (mul_pos h.e (sq_pos_of_pos qq)) zz))
         _ = _ := by ring
    positivity
  have cross := mul_lt_mul_of_pos_right de (show 0 < p.ell*p.q*p.Z^2 by positivity)
  linarith

/-- Integral primitive ring direction in the canonical split chart. -/
theorem five_rod_ring_unbalanced (p : Data) (h : Signed p) (a b : ℤ)
    (ha : p.a = a) (hb : p.b = b) (ringIndex : 1-a*b=0) :
    ¬ (p.r .L .LD+p.r .D .LD=0 ∧ p.r .E .ER+p.r .R .ER=0) := by
  have a0 : a ≠ 0 := by intro z; simp [z] at ringIndex
  have b0 : b ≠ 0 := by intro z; simp [z] at ringIndex
  have aunit : (1 : ℤ) ≤ |a| := by have := abs_pos.mpr a0; omega
  have bunit : (1 : ℤ) ≤ |b| := by have := abs_pos.mpr b0; omega
  rintro ⟨le,ri⟩
  apply no_two_balanced_outer_slopes p h (by rw [ha]; exact_mod_cast aunit)
    (by rw [hb]; exact_mod_cast bunit)
  constructor
  · dsimp [Data.ell,Data.s]; linarith
  · dsimp [Data.q,Data.u]; linarith

#print axioms no_two_balanced_outer_slopes
#print axioms five_rod_ring_unbalanced
end
end VacuumBlackHoles.Split
