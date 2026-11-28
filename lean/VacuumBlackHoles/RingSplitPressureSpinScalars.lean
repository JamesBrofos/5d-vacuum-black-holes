import Mathlib.Tactic

/-! The two physical spin comparisons in the all-count split-ring pressure proof. -/

namespace VacuumBlackHoles.SplitPressure

/-- The reflected exterior time row measures the complete spin even if its
whole mass lies at the terminal node. The middle conclusion is undivided. -/
theorem reflected_shift_spin {q α k M j e : ℝ}
    (qLarge : 7 < q) (alphaLarge : 1 < α) (alphaGap : 2 < q^2*(α^2-1))
    (kPos : 0 < k) (spinNonneg : 0 ≤ j) (terminal : k*α^2 ≤ M) (width : e*q ≤ k)
    (shift : (1+q*α^2)*(M-α*j)^2 ≤ e*(M-k*α^2)) :
    k < j ∧ (q^2-1)*k*M ≤ q^2*j^2 ∧ j < (15/14)*M := by
  have qp : 0 < q := by linarith
  have ap : 0 < α := by linarith
  have a2 : 1 < α^2 := one_lt_pow₀ alphaLarge (by decide)
  have qq : 1 < q^2 := one_lt_pow₀ (by linarith : (1:ℝ) < q) (by decide)
  have km : k < M := (by nlinarith only [mul_pos kPos (sub_pos.mpr a2)] : k < k*α^2).trans_le terminal
  have mp := kPos.trans km
  have rem := sub_nonneg.mpr terminal
  have scaled : (q*α)^2*(M-α*j)^2 ≤ k*(M-k*α^2) := by
    calc
      _ ≤ q*((1+q*α^2)*(M-α*j)^2) := by nlinarith only [mul_nonneg qp.le (sq_nonneg (M-α*j))]
      _ ≤ q*(e*(M-k*α^2)) := mul_le_mul_of_nonneg_left shift qp.le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right width rem]
  have unscaled : q^2*(M-α*j)^2 ≤ k*(M-k*α^2) := by
    have factor := mul_nonneg (mul_nonneg (sq_nonneg q) (sub_nonneg.mpr a2.le)) (sq_nonneg (M-α*j))
    nlinarith only [factor,scaled]
  have first : k < j := by
    by_contra! small
    let c := α*k*(α-1)
    have cp : 0 < c := mul_pos (mul_pos ap kPos) (sub_pos.mpr alphaLarge)
    have err : (M-k*α^2)+c ≤ M-α*j := by
      dsimp only [c]
      nlinarith only [mul_le_mul_of_nonneg_left small ap.le]
    have squares := pow_le_pow_left₀ (add_nonneg rem cp.le) err 2
    have aq : 1 < 4*q^2*α^3*(α-1) := by
      have ah : α^2-1 ≤ 2*(α*(α-1)) := by nlinarith only [sq_nonneg (α-1)]
      have ah' := mul_le_mul_of_nonneg_left ah (sq_nonneg q)
      have extra := mul_nonneg (show 0 ≤ 2*q^2*α*(α-1) by positivity) (sub_nonneg.mpr a2.le)
      nlinarith only [alphaGap,ah',extra]
    have big : k < 4*(q*α)^2*c := by
      dsimp only [c]
      nlinarith only [mul_lt_mul_of_pos_right aq kPos]
    rcases rem.eq_or_lt with zero|pos
    · have ez : 0 < (M-α*j)^2 := sq_pos_of_pos (by linarith only [err,cp,zero])
      have impossible := mul_pos (sq_pos_of_pos (mul_pos qp ap)) ez
      rw [←zero,mul_zero] at scaled
      exact (not_lt_of_ge scaled) impossible
    · have am : 4*c*(M-k*α^2) ≤ (M-α*j)^2 := by
        nlinarith only [squares,sq_nonneg ((M-k*α^2)-c)]
      have left := mul_le_mul_of_nonneg_left am (sq_nonneg (q*α))
      have right := mul_lt_mul_of_pos_right big pos
      nlinarith only [left,right,scaled]
  have slack : 0 ≤ M*(M-k*α^2)-q^2*(M-α*j)^2 := by
    linarith only [unscaled,mul_le_mul_of_nonneg_right km.le rem]
  have raw :
      (q^2-1)*M*(k*α^2) ≤ q^2*(α*j)^2 := by
    nlinarith only [sq_nonneg (q^2*(α*j)-(q^2-1)*M),
      mul_nonneg (sub_nonneg.mpr qq.le) slack]
  have middle : (q^2-1)*k*M ≤ q^2*j^2 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ap)).mp
    linarith only [show (α^2)*((q^2-1)*k*M) ≤ (α^2)*(q^2*j^2) by
      convert raw using 1 <;> ring]
  have last : j < (15/14)*M := by
    have unit : k ≤ k*α^2 := by nlinarith only [mul_nonneg kPos.le (sub_nonneg.mpr a2.le)]
    have cap := unscaled.trans (mul_le_mul_of_nonneg_right unit rem)
    have shape : (2*q*(α*j-M))^2 ≤ M^2 := by
      nlinarith only [cap,sq_nonneg (M-2*(k*α^2))]
    have upper : 2*q*(α*j-M) ≤ M := by
      by_contra! bad
      exact (not_lt_of_ge shape) (pow_lt_pow_left₀ bad mp.le (by decide))
    by_contra! bad
    have mulspin := mul_nonneg (sub_nonneg.mpr alphaLarge.le) spinNonneg
    have lower : M/14 ≤ α*j-M := by linarith only [bad,mulspin]
    have strict := mul_lt_mul_of_pos_right qLarge (show 0 < M/14 by positivity)
    have greater := mul_le_mul_of_nonneg_left lower qp.le
    linarith only [upper,strict,greater]
  exact ⟨first,middle,last⟩

#print axioms reflected_shift_spin

/-- The native spin bound on the second, diagonal generator, the affine
three-row contraction and its pressure comparison force a definite charge
against the left exterior spin. All spin arguments denote absolute values. -/
theorem second_axis_spin_deficit {d s Y P r v T D U E E₀ j n J : ℝ}
    (ds : 0 < d-s) (horizon : d ≤ Y) (pLarge : 2 < P) (rPos : 0 < r)
    (zLow : 1/2 < v) (zHigh : v < 1) (turn : v^2 ≤ T^2)
    (angular : r*(1-v^2) ≤ P-1)
    (kernel : (P*d*Y-s^2)*(1-v^2) ≤ r*(d-s)*(Y-s)*(1-(1-v)^2))
    (pressure : r^2*(d-s)*(Y-s) < P*(P*d*Y-s^2))
    (den : P+r*T^2 ≤ D) (nonneg : 0 ≤ U) (partition : U+E₀+(Y-s)*r*T^2 ≤ E)
    (early : Y*(P-1) ≤ E₀) (stepPos : 0 ≤ s) (spin : n-j ≤ J) (spinPos : 0 ≤ J)
    (finite : J^2 ≤ (r+P*(1-v)^2)*U*(U/D+Y-s)) :
    d*(13*P/24-2/3) ≤ E-n+j := by
  have pp : 0 < P := by linarith
  have ys : 0 < Y-s := by linarith
  have vp : 0 < v := by linarith
  have wp : 0 < 1-(1-v)^2 := by
    nlinarith only [mul_pos vp (show 0 < 2-v by linarith)]
  have hp : 0 < P*d*Y-s^2 := by
    have lpos := mul_pos (mul_pos (sq_pos_of_pos rPos) ds) ys
    exact (pos_of_mul_pos_right (lpos.trans pressure) pp.le)
  have compare : r*(1-v^2) < P*(1-(1-v)^2) := by
    apply (mul_lt_mul_iff_left₀ hp).mp
    nlinarith only [mul_le_mul_of_nonneg_left kernel rPos.le,mul_lt_mul_of_pos_right pressure wp]
  have smaller : r+P*(1-v)^2 ≤ D := by
    nlinarith only [compare,den,mul_le_mul_of_nonneg_left turn rPos.le]
  let C := r+P*(1-v)^2
  have cp : 0 < C := add_pos_of_pos_of_nonneg rPos (mul_nonneg pp.le (sq_nonneg _))
  have dp := cp.trans_le smaller
  have gram : J^2 ≤ U^2+(Y-s)*C*U := by
    change J^2 ≤ C*U*(U/D+Y-s) at finite
    have paid : C*U^2/D ≤ U^2 := (div_le_iff₀ dp).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right smaller (sq_nonneg U)])
    calc
      _ ≤ _ := finite
      _ = C*U^2/D+(Y-s)*C*U := by ring
      _ ≤ _ := add_le_add_left paid _
  have spinCap : J ≤ U+(Y-s)*C/2 := by
    apply (sq_le_sq₀ spinPos (by positivity)).mp
    nlinarith only [gram,sq_nonneg ((Y-s)*C)]
  have v2 : (1/2:ℝ)^2 ≤ v^2 := pow_le_pow_left₀ (by norm_num) zLow.le 2
  have timeTurn : 1/2-T^2 ≤ (1-v^2)/3 := by linarith only [turn,v2]
  have turnCharge : r*(1/2-T^2) ≤ (P-1)/3 := by
    nlinarith only [mul_le_mul_of_nonneg_left timeTurn rPos.le,angular]
  have w2 : (1-v)^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (by linarith only [zHigh]) (by linarith only [zLow]) 2
  have charge : r*(1/2-T^2)+P*(1-v)^2/2 ≤ (P-1)/3+P/8 := by
    nlinarith only [mul_le_mul_of_nonneg_left w2 pp.le,turnCharge]
  have c0 : 0 ≤ (P-1)/3+P/8 := by linarith only [pLarge]
  have c1 : 0 ≤ 13*P/24-2/3 := by linarith only [pLarge]
  dsimp only [C] at spinCap
  nlinarith only [spin,spinCap,partition,early,mul_le_mul_of_nonneg_left charge ys.le,
    mul_nonneg stepPos c0,mul_le_mul_of_nonneg_right horizon c1]

#print axioms second_axis_spin_deficit

end VacuumBlackHoles.SplitPressure
