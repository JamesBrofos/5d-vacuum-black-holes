import VacuumBlackHoles.RingSplitBudgetArithmetic

/-! The scalar comparison of a balanced exterior spin with the horizon projection. -/
namespace VacuumBlackHoles.RingSplitBudget
noncomputable section

theorem projected_spin_lt_exterior {d h Y P T β J j U G N : ℝ}
    (hd : 0 < d) (hh : 0 < h) (reach : Y = d+h) (pivot : 1 < P)
    (detpos : 0 < T) (detbound : T+1/P < 1) (pressure : 1 ≤ d*(P^2-1))
    (exterior : Y^2*(P-1) ≤ j^2) (angular : P-1 ≤ P*β^2)
    (mass : 0 ≤ U) (shift : 0 ≤ G) (shiftbound : G < 1-β^2*T)
    (cauchy : (Y*(P*β^2)+U-β*j)^2 ≤ d*U*G)
    (radical : N^2*T = J^2) (rootpos : 0 ≤ N) (half : 2*N ≤ 1)
    (horizon : N ≤ U+h*(1+P*β^2)/2) : |J| < |j| := by
  by_contra! compete
  let K := P*β^2
  let C := |β| * Real.sqrt T
  have hp : 0 < P := by linarith
  have hY : 0 < Y := by linarith
  have kg : P-1 ≤ K := angular
  have kp : 0 < K := by linarith
  have cp : 0 ≤ C := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have csq : C^2 = β^2*T := by
    dsimp [C]
    rw [mul_pow, sq_abs, Real.sq_sqrt detpos.le]
  have clt : C < 1 := by nlinarith [sq_nonneg (C-1)]
  have tf : T*P < P-1 := by
    have x := mul_lt_mul_of_pos_right detbound hp
    field_simp at x
    linarith
  have jle : j^2 ≤ J^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg j) compete 2
  have fourth : 4*J^2 ≤ T := by
    have hn : (2*N)^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (by positivity) half 2
    nlinarith only [radical, mul_nonneg (by nlinarith only [hn] : 0 ≤ 1-4*N^2) detpos.le]
  have sharp : 4*Y^2*P < 1 := by
    have lhs : 4*Y^2*P*(P-1) < 1*(P-1) := by
      have jbound : 4*(Y^2*(P-1)) ≤ T := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right jbound hp.le,tf]
    exact (mul_lt_mul_iff_left₀ (by linarith : 0 < P-1)).mp lhs
  have large : 3/2 < P := by
    by_contra! bad
    have low : 4/5 ≤ d := by
      have upper : P^2 ≤ (3/2:ℝ)^2 := pow_le_pow_left₀ hp.le bad 2
      nlinarith only [pressure,mul_nonneg hd.le (sub_nonneg.mpr upper)]
    have ylo : (4/5:ℝ)^2 ≤ Y^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith only [sharp,ylo,mul_nonneg (sq_nonneg Y) (sub_nonneg.mpr pivot.le)]
  have kt : T < K := by nlinarith only [tf,kg,mul_pos detpos (sub_pos.mpr pivot)]
  have beta_nonzero : β ≠ 0 := by intro e; simp [K,e] at kp
  have bk : β^2 < K := by
    dsimp [K]
    nlinarith only [mul_pos (sub_pos.mpr pivot) (sq_pos_of_ne_zero beta_nonzero)]
  have ck : C < K := by
    have prod := mul_lt_mul_of_pos_right bk detpos
    have prod' := mul_lt_mul_of_pos_left kt kp
    nlinarith only [csq,prod,prod',cp,kp,sq_nonneg (C-K)]
  have htwo : C*(1+K) < 2*K := by
    nlinarith only [ck,mul_pos kp (sub_pos.mpr clt)]
  have eqJ : |J| = Real.sqrt T*N := by
    have e : (Real.sqrt T*N)^2 = J^2 := by rw [mul_pow, Real.sq_sqrt detpos.le, mul_comm]; exact radical
    exact (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) rootpos)).mp (by rw [sq_abs]; exact e.symm)
  have cost : β*j ≤ C*N := by
    calc β*j ≤ |β*j| := le_abs_self _
         _ = |β| * |j| := abs_mul _ _
         _ ≤ |β| * |J| := mul_le_mul_of_nonneg_left compete (abs_nonneg _)
         _ = C*N := by rw [eqJ];dsimp [C]; ring
  have strict : d*K+(1-C)*U < Y*K+U-β*j := by
    nlinarith only [reach, cost, mul_le_mul_of_nonneg_left horizon cp,
      mul_pos hh (sub_pos.mpr htwo),show Y*K=(d+h)*K by rw [reach]]
  have positive : 0 < d*K+(1-C)*U :=
    add_pos_of_pos_of_nonneg (mul_pos hd kp) (mul_nonneg (sub_nonneg.mpr clt.le) mass)
  have lower := pow_lt_pow_left₀ strict positive.le (by decide : 2 ≠ 0)
  have coeff : G < 4*K*(1-C) := by
    have : 1+C < 4*K := by linarith
    nlinarith only [csq,shiftbound,mul_pos (sub_pos.mpr clt) (sub_pos.mpr this)]
  have mult := mul_le_mul_of_nonneg_left coeff.le (mul_nonneg hd.le mass)
  change (Y*K+U-β*j)^2 ≤ d*U*G at cauchy
  nlinarith only [lower,cauchy,mult,sq_nonneg (d*K-(1-C)*U)]

#print axioms projected_spin_lt_exterior
end
end VacuumBlackHoles.RingSplitBudget
