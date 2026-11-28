import VacuumBlackHoles.RingPenultimateHorizon

/-! The scalar incompatibility between the terminal time minor and the spatial
jump bound. The number of preceding primitive axes does not enter. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section

theorem single_spin_strict_separation {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    (y^2-x^2)^2/(1-y^2) < y^2*(y/(1-y)-x) := by
  have yp := hx.trans hxy
  let b := x/y
  have bp : 0 < b := div_pos hx yp
  have bl : b < 1 := (div_lt_one yp).2 hxy
  have byx : b*y=x := div_mul_cancel₀ _ yp.ne'
  have b2 : (1-b)*(1+b)^2 < 2 := by
    calc
      (1-b)*(1+b)^2 = (1-b^2)*(1+b) := by ring
      _ ≤ 1*(1+b) := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg b]) (by linarith)
      _ < 2 := by linarith
  have sub : y*((1-b)*(1+b)^2)<1+y := by linarith only [mul_lt_mul_of_pos_left b2 yp,hy]
  have sep : y*(1-b^2)^2 < (1+y)*(1-b+y*b) := by
    calc
      y*(1-b^2)^2 = y*((1-b)*(1+b)^2)*(1-b) := by ring
      _ < (1+y)*(1-b) := mul_lt_mul_of_pos_right sub (sub_pos.mpr bl)
      _ ≤ (1+y)*(1-b+y*b) := mul_le_mul_of_nonneg_left (by linarith [mul_pos yp bp]) (by linarith)
  have denom : 0 < 1-y^2 := by nlinarith only [mul_pos (sub_pos.mpr hy) (show 0<1+y by linarith)]
  apply (div_lt_iff₀ denom).2
  rw [←byx]
  have diff : y^2*(y/(1-y)-b*y)*(1-y^2)-(y^2-(b*y)^2)^2 =
      y^3*((1+y)*(1-b+y*b)-y*(1-b^2)^2) := by field_simp [(sub_pos.mpr hy).ne']; ring
  linarith only [diff,mul_pos (pow_pos yp 3) (sub_pos.mpr sep)]

/-- The upper and lower estimates for the squared time jump contradict each
other at two balanced corners for all positive lengths. The unnormalized
angular jump may have either sign. -/
theorem single_spin_terminal_impossible (h s e q r f c α : ℝ)
    (hp : 0<h) (sp : 0<s) (ep : 0<e) (qp : 0<q) (rp : 0<r)
    (qr : q^2=1+1/(s+e)) (rr : r^2=1+1/s)
    (time : (h+s+e)/(1+(s+e)) ≤ 1-α^2)
    (minor : (1-α^2)*(1/(q-1)-1/r) ≤ f^2)
    (space : c^2≤e^2) (jump : (1+s)*f=α*c) : False := by
  let S := s+e
  let x := 1/r
  let y := 1/q
  have Sp : 0<S := add_pos sp ep
  have os : 0<1+s := by linarith
  have oS : 0<1+S := by linarith
  have xp : 0<x := one_div_pos.mpr rp
  have yp : 0<y := one_div_pos.mpr qp
  have q1 : 1<q := by nlinarith only [qr,one_div_pos.mpr Sp,qp]
  have qrlt : q<r := by
    have reciprocal := one_div_lt_one_div_of_lt sp (show s<S by dsimp [S];linarith)
    nlinarith only [rr,qr,reciprocal,qp,rp]
  have xy : x<y := one_div_lt_one_div_of_lt qp qrlt
  have yl : y<1 := (div_lt_one qp).2 q1
  have xs : x^2=s/(1+s) := by
    dsimp [x]; rw [div_pow,rr]; field_simp [sp.ne',os.ne'];ring
  have ys : y^2=S/(1+S) := by
    change (1/q)^2=S/(1+S)
    rw [div_pow,qr]; change _ = (s+e)/(1+(s+e)); field_simp [Sp.ne',oS.ne']; ring
  have part : 1-y^2=1/(1+S) := by rw [ys];field_simp [oS.ne'];ring
  have diff : y^2-x^2=e/((1+S)*(1+s)) := by
    rw [ys,xs];field_simp [os.ne',oS.ne'];dsimp [S];ring
  have inv : y/(1-y)=1/(q-1) := by dsimp [y];field_simp [qp.ne',(sub_pos.mpr q1).ne']
  have pos : 0<y/(1-y)-x := by
    have grow : y<y/(1-y) := (lt_div_iff₀ (sub_pos.mpr yl)).2 (by nlinarith only [sq_pos_of_pos yp])
    exact sub_pos.mpr (xy.trans grow)
  have v : y^2 ≤ 1-α^2 := by
    rw [ys]
    exact (div_le_div_of_nonneg_right (show S≤h+s+e by dsimp [S]; linarith) oS.le).trans time
  have lo := mul_le_mul_of_nonneg_right v pos.le
  rw [inv] at lo
  have low : y^2*(y/(1-y)-x)≤f^2 := by rw [inv];exact lo.trans minor
  have up : α^2≤1/(1+S) := by linarith only [v,part]
  have square : (1+s)^2*f^2=α^2*c^2 := by
    rw [← mul_pow, ← mul_pow, jump]
  have high : f^2≤(y^2-x^2)^2/(1-y^2) := by
    rw [diff,part]
    have al := mul_le_mul up space (sq_nonneg c) (one_div_pos.mpr oS).le
    rw [←square] at al
    field_simp [os.ne',oS.ne'] at al ⊢
    nlinarith only [al]
  exact (not_lt_of_ge (low.trans high)) (single_spin_strict_separation xp xy yl)

#print axioms single_spin_terminal_impossible
end
end VacuumBlackHoles.SameSide.Chain
