import BlackLens.Nonexistence

namespace BlackLens

/-- Exact endpoint-admissible data on the exceptional chart, in the order of (24). -/
private noncomputable def exceptionalWitness : Params :=
  ⟨1940253/40000000, -13/380, -646751/40000000, 949943/1000000,
    -57/500000, 19/20, -213/380⟩

theorem exceptionalWitness_spec : ∃ p : Params, Admissible 3 p ∧
    1 - p.w1 * (p.w1 - 3 * p.f0) = 0 ∧
    balance 3 p / (p.lamD * (lamH p + p.lamD)) = 11693834 / 5839863 := by
  refine ⟨exceptionalWitness, ?_⟩
  norm_num [exceptionalWitness, Admissible, ResidueSigns, ModuliEquations,
    AngularMomentumEquations, ErnstPotentialEquations, denominator, rodFactor, balance,
    rLPlus, rHMinus, rHPlus, rDMinus, rDPlus, rRMinus, horizonNumerator,
    finiteAxisNumerator, rightAxisNumerator, lamH]

theorem balancedRing_ratio_control :
    Admissible 0 balancedRing ∧
    balance 0 balancedRing / (balancedRing.lamD * (lamH balancedRing + balancedRing.lamD)) = 0 := by
  exact ⟨balancedRing_spec.1, by rw [balancedRing_spec.2, zero_div]⟩

#print axioms exceptionalWitness_spec
#print axioms balancedRing_ratio_control


open NOneCoordinates

private theorem exceptional_gap (c : NOneCoordinates) (s : ℝ) (hs : 2 ≤ s)
    (hc : c.ScaledValid s) (hL : c.L = 0) : 2 * (c.H + c.q) < c.scaledC s := by
  have hH : c.H = 1 - c.w ^ 2 := by simp [H, hL]
  have hW : c.W = c.w := by simp [W, hL]
  have hI : c.I = 1 := by simp [I, hL]
  have hwa : c.w * c.a = 1 := by unfold L at hL; linarith only [hL]
  have hlen := add_pos hc.H_pos hc.q_pos
  have hK : c.K = -(c.r * (c.H + c.q)) * c.a := by
    rw [hH]
    unfold K
    linear_combination -c.r * c.w * hwa
  have hwK : c.w * c.K = -(c.r * (c.H + c.q)) := by
    rw [hK]
    linear_combination -c.r * (c.H + c.q) * hwa
  have ha : c.a ≠ 0 := by intro hz; simp [hz] at hwa
  let Z := c.a * c.K
  let Y := c.x - c.w * c.W + Z
  have hZ : Z < 0 := by
    dsimp only [Z]
    rw [hK]
    nlinarith only [mul_pos (mul_pos hc.r_pos hlen) (sq_pos_of_ne_zero ha)]
  have hF : 0 < c.F := by
    have hid : (1 - c.w ^ 2) * c.F = c.H + c.r * (c.w - c.a) ^ 2 := by
      unfold H L F
      ring
    apply pos_of_mul_pos_right _ (hH ▸ hc.H_pos).le
    rw [hid]
    exact add_pos_of_pos_of_nonneg hc.H_pos (mul_nonneg hc.r_pos.le (sq_nonneg _))
  have hPL : c.PL = (c.F * (c.H + c.q)) * (c.x - c.w ^ 2) := by
    have hid : c.PL = c.F * ((1 - c.w ^ 2 + c.q) * c.x - c.w ^ 2 * (c.H + c.q)) := by
      dsimp only [PL, F, H, A, W, K, I, L]
      ring
    rw [hid, hH]
    ring
  have hu : 0 < Y - Z := by
    have hu := pos_of_mul_pos_right (hPL ▸ hc.PL_pos) (mul_pos hF hlen).le
    dsimp only [Y]
    rw [hW]
    linarith only [hu]
  have hquad : c.r * Y * (Y - c.H) = (c.F + s * c.r) * c.K ^ 2 := by
    have hJ := hc.rod
    have hE := hc.angular
    dsimp only [Y, Z, F, H, W, K, I, L] at *
    linear_combination c.r * (c.r * (c.w - c.a - c.q * c.a)) * hE +
      c.r * (c.w * (c.w - c.r * (1-c.w*c.a) * c.a) - c.x) * hJ
  have hprod : (Y-Z)*(Y+Z-c.H) = (s-1)*c.K^2-c.q*Z := by
    apply mul_left_cancel₀ hc.r_pos.ne'
    dsimp only [Z, F] at hquad ⊢
    linear_combination hquad + c.K * hK
  have hsum : 0 < Y + Z - c.H := by
    apply pos_of_mul_pos_right _ hu.le
    rw [hprod]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg hc.q_pos hZ).trans_le
      (mul_nonneg (by linarith only [hs]) (sq_nonneg _)))
  have hx : 1 < c.x := by
    dsimp only [Y] at hsum
    rw [hW, hH] at hsum
    linarith only [hsum, hZ]
  have hgap : c.scaledC s - 2*(c.H+c.q) = c.x-1+(s-2)*c.r*(c.H+c.q) := by
    dsimp only [scaledC, C, A]
    rw [hL, hH, hW, hI]
    rw [hH] at hwK
    linear_combination hwK
  linarith only [hgap, hx, mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) hc.r_pos.le) hlen.le]

/-- Every endpoint-admissible solution of winding at least three in absolute value
has normalized balance strictly greater than two, including the exceptional chart. -/
theorem balance_ratio_gt_two_of_three_le_abs (n : ℤ) (hn : 3 ≤ |n|) (p : Params)
    (hp : Admissible n p) : 2 < balance n p / (p.lamD * (lamH p + p.lamD)) := by
  have hn0 : n ≠ 0 := by intro hz; simp [hz] at hn
  obtain ⟨c, hc, hlen, hbal⟩ := scaledCoordinates_of_admissible n hn0 p hp
  have hm : (3 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn
  have hs : (2 : ℝ) < (n : ℝ)^2 := by nlinarith only [hm, sq_abs (n : ℝ), sq_nonneg (|(n : ℝ)|-3)]
  have hgap : 2*(c.H+c.q) < c.scaledC ((n : ℝ)^2) := by
    by_cases hL : c.L = 0
    · exact exceptional_gap c _ hs.le hc hL
    · have hh := scaledC_generic_sharp_bound c |(n : ℝ)| (by linarith only [hm])
          (by rwa [sq_abs]) hL
      rw [sq_abs] at hh
      apply lt_of_mul_lt_mul_left (a := |(n : ℝ)|+1) _ (by positivity)
      calc
        _ < |(n : ℝ)| * (|(n : ℝ)| + 2) * (c.H + c.q) := by
          nlinarith only [mul_pos (sub_pos.mpr hs) (add_pos hc.H_pos hc.q_pos), sq_abs (n : ℝ),
            mul_pos (by nlinarith only [hs, sq_abs (n : ℝ)] : 0 < |(n : ℝ)|^2-2)
              (add_pos hc.H_pos hc.q_pos)]
        _ < _ := hh
  have hd := hp.2.2.1
  apply (lt_div_iff₀ (mul_pos hd (add_pos hp.2.1 hd))).mpr
  apply lt_of_mul_lt_mul_left (a := c.x) _ hc.x_pos.le
  rw [hbal]
  calc
    _ = p.lamD * (2*(c.H+c.q)) := by rw [hlen]; ring
    _ < _ := mul_lt_mul_of_pos_left hgap hd

#print axioms balance_ratio_gt_two_of_three_le_abs

end BlackLens
