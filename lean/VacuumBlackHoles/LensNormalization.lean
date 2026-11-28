import VacuumBlackHoles.LensCoordinates

/-! Passage from the original equations and signed residues to the rescaled chart.
The derivation of the scaling by n and n² is in notes/all-rods.md. -/

namespace VacuumBlackHoles

open NOneCoordinates

/-- The rescaling preserves enough endpoint signs for the balance certificate.
The last two equalities recover the physical length product and balance. -/
theorem scaledCoordinates_of_three_residues (z : ℤ) (hz : z ≠ 0) (p : Params)
    (heqs : ModuliEquations z p) (hh : 0 < lamH p) (hd : 0 < p.lamD)
    (hleft : rLPlus z p < 0) (hfinite : 0 < rDMinus z p) (hright : 0 < rRMinus z p) :
    ∃ c : NOneCoordinates, c.ScaledValid ((z : ℝ)^2) ∧
      c.H + c.q = c.x * (lamH p + p.lamD) ∧
      c.x * balance z p = p.lamD * c.scaledC ((z : ℝ)^2) := by
  obtain ⟨⟨ha₁,ha₂⟩,he₀,he₁⟩ := heqs
  let n : ℝ := z
  have hn : n ≠ 0 := by dsimp only [n]; exact_mod_cast hz
  let k := p.j2 / n
  have hk : p.j2 = n*k := by dsimp only [k]; field_simp
  let u : Params := ⟨p.lamD,n*p.f0,n*p.f1,p.j1,k,p.w1,n*p.w2⟩
  let R := 1 + u.j2*(u.w1-u.w2)
  let s := n^2
  have hR : rodFactor n p = n * R := by dsimp [rodFactor,R,u]; rw [hk]; ring
  have hh' : lamH p = lamH u := by dsimp [lamH,u]; rw [hk]; ring
  have hD : 0 < denominator n p := by
    rw [denominator_eq_residue n p hh hd]
    positivity
  let x := s*p.lamD / denominator n p
  have hx : 0 < x := div_pos (mul_pos (sq_pos_of_ne_zero hn) hd) hD
  have hxD : x * denominator n p = s*p.lamD := div_mul_cancel₀ _ hD.ne'
  let c : NOneCoordinates := ⟨u.w1,u.w1-u.f0,u.w2-u.f0,2*rRMinus n p,u.lamD*x,x⟩
  let I₀ := x*R
  let W₀ := x*(u.j1+u.j2)
  let K₀ := x*u.j2
  let H₀ := x*lamH u
  let U := 1-I₀
  have hH₀ : 0 < H₀ := mul_pos hx (hh' ▸ hh)
  have hq : 0 < c.q := mul_pos hd hx
  have e₀ : u.f0 = x*(u.j1+u.j2 - R*c.a) := by
    apply mul_right_cancel₀ hD.ne'
    rw [mul_right_comm x _ (denominator n p), hxD]
    change p.f0 * denominator n p = _ at he₀
    rw [hR,hk] at he₀
    dsimp only [u,c,s]
    linear_combination n * he₀
  have e₁ : u.f1 = -u.lamD*I₀ := by
    apply mul_right_cancel₀ hD.ne'
    dsimp only [I₀]
    rw [show -u.lamD*(x*R)*denominator n p = -u.lamD*(x*denominator n p)*R by ring, hxD]
    change p.f1 * denominator n p = _ at he₁
    rw [hR] at he₁
    dsimp only [u,s]
    linear_combination n * he₁
  have angular₁ : u.j1 = u.w1-u.w1*u.j2*c.b+(u.lamD+u.f1)*c.a := by
    rw [hk] at ha₁
    dsimp only [c,u]
    linear_combination ha₁
  have angular₂ : s*u.j2 = -u.f0+(1-u.w1*u.j1)*c.b-u.f1*c.a := by
    rw [hk] at ha₂
    dsimp only [c,u,s]
    linear_combination n * ha₂
  have hW₀ : W₀ = c.w-U*c.a := by
    dsimp only [W₀,U,I₀,c] at e₀ ⊢
    linear_combination -e₀
  have hH₁ : H₀ = 1-c.w^2-U*c.L := by
    have h : H₀ = I₀-c.w*W₀ := by dsimp only [H₀,I₀,W₀,R,c,lamH]; ring
    rw [h,hW₀]
    dsimp only [U,L]
    ring
  have hFirst : W₀-K₀ = c.w*(I₀-K₀*c.a)+c.q*(1-I₀)*c.a := by
    rw [e₁] at angular₁
    dsimp only [W₀,K₀,I₀,R,c] at angular₁ ⊢
    linear_combination x * angular₁
  have hkL : K₀*c.L = U*(c.w-(1+c.q)*c.a) := by
    dsimp only [U,L] at hW₀ ⊢
    linear_combination hW₀ - hFirst
  have hAr : rightAxisNumerator n p =
      u.lamD*((1-I₀)*(R+u.lamD)-u.w1*u.j2) := by
    have ident : rightAxisNumerator n p =
        (u.lamD+u.f1)*(1-u.w2*u.j2+u.lamD)+u.f1*u.w1*u.j2 := by
      dsimp only [rightAxisNumerator,u]; rw [hk]; ring
    rw [ident,e₁]
    dsimp only [R]
    ring
  have hRight : c.r*(H₀+c.q) = U*(I₀+c.q)-c.w*K₀ := by
    dsimp only [c,H₀,U,K₀,rRMinus]
    rw [hAr,hh']
    field_simp [show p.lamD ≠ 0 from hd.ne', ne_of_gt (add_pos (hh' ▸ hh) hd)]
    dsimp only [I₀,u]
    ring
  have hU : U = c.r*c.L := by
    apply mul_right_cancel₀ (add_pos hH₀ hq).ne'
    dsimp only [L,U] at hkL hRight hH₁ ⊢
    linear_combination -(1-c.w*c.a)*hRight + c.w*hkL + (1-I₀)*hH₁
  have hK : c.K = K₀ := by
    have heq : K₀ = U*(c.w-U*c.a) - c.a*c.r*(H₀+c.q) := by
      dsimp only [U,L] at hkL hRight ⊢
      linear_combination hkL + c.a*hRight
    rw [heq,hH₁,hU]
    dsimp only [K,L]; ring
  have hI : c.I = I₀ := by rw [I, ← hU]; dsimp only [U]; ring
  have hW : c.W = W₀ := by rw [hW₀,hU,W]
  have hH : c.H = H₀ := by rw [hH₁,hU,H]; ring
  have hA : c.A = x*u.j1 := by rw [A,hW,hK]; dsimp only [W₀,K₀]; ring
  let left := lamH u*(1-u.w1*u.j1)+u.j2*u.f0+u.f1*(u.w1*(u.j1+u.j2)-1)
  have hleftPos : 0 < left := by
    unfold rLPlus at hleft
    rw [neg_div, neg_neg_iff_pos] at hleft
    have hp' := (div_pos_iff_of_pos_right (show 0 < 2*lamH p*(lamH p+p.lamD) by positivity)).mp hleft
    rw [hh',hk] at hp'
    dsimp only [left,u]
    convert hp' using 1
    dsimp only [u]
    ring
  have hPL : c.PL = x^2*left := by
    rw [PL,hH,hA,hI,hW,hK]
    dsimp only [left]
    rw [e₁]
    dsimp only [H₀,K₀,W₀,c]
    ring
  have hden : denominator n p =
      (1-u.w1*u.j1)*(1-u.j1*(u.w1-u.w2))-(u.j1+u.j2)*u.f0+
      (2*s*u.lamD-s*u.w1*u.j2+(s-1)*u.f1)*R := by
    rw [denominator,hR,hk]
    dsimp only [u,s]; ring
  have hc : c.ScaledValid s := by
    refine ⟨mul_pos (by norm_num) hright,hq,hx,hH ▸ hH₀,?_,?_,?_,?_⟩
    · rw [hPL]; exact mul_pos (sq_pos_of_pos hx) hleftPos
    · rw [hI,hK]; dsimp only [I₀,K₀,c,R]; ring
    · rw [hW,hK]; dsimp only [W₀,K₀,c] at angular₁ angular₂ ⊢
      linear_combination -x*angular₁ -x*angular₂
    · rw [hA,hI,hW,hK]
      rw [hden,e₁] at hxD
      dsimp only [I₀,W₀,K₀,c] at hxD ⊢
      change _ = s*u.lamD at hxD
      linear_combination x*hxD
  have hdiff : balance n p - denominator n p =
      u.lamD*(2*(1-u.w1*u.j1) + (I₀-2*s)*R -
        (s-2)*u.lamD*I₀+s*(1-u.w2*u.j2+u.lamD)-1) := by
    have h : balance n p - denominator n p =
        2*u.lamD*(1-u.w1*u.j1) + (-u.f1-2*s*u.lamD)*R+
        ((s-2)*u.f1+s*(1-u.w2*u.j2+u.lamD)-1)*u.lamD := by
      rw [balance,denominator,hR,hk]; dsimp only [s,u]; ring
    rw [h,e₁]; ring
  have hraw : x * balance n p = u.lamD *
      (s+c.x-2*c.w*c.A+(c.I-s)*c.I-(s-2)*c.q*c.I+s*(c.q-c.w*c.K)) := by
    rw [hA,hI,hK]
    dsimp only [I₀,c,K₀] at hdiff ⊢
    change _ = s*u.lamD at hxD
    dsimp only [R] at hdiff ⊢
    linear_combination x*hdiff + hxD
  refine ⟨c,hc,?_,?_⟩
  · rw [hH,hh']; dsimp only [H₀,c,u]; ring
  · rw [hraw]
    change u.lamD * _ = u.lamD * c.scaledC s
    congr 1
    dsimp only [scaledC,C,H,I,A,W,K,L]; ring

/-- Specialization of the three-residue normalization to the full admissibility predicate. -/
theorem scaledCoordinates_of_admissible (z : ℤ) (hz : z ≠ 0) (p : Params)
    (hp : Admissible z p) :
    ∃ c : NOneCoordinates, c.ScaledValid ((z : ℝ)^2) ∧
      c.H + c.q = c.x * (lamH p + p.lamD) ∧
      c.x * balance z p = p.lamD * c.scaledC ((z : ℝ)^2) := by
  obtain ⟨heqs, hh, hd, hleft, _, _, hfinite, _, hright⟩ := hp
  exact scaledCoordinates_of_three_residues z hz p heqs hh hd hleft hfinite hright

#print axioms scaledCoordinates_of_three_residues
#print axioms scaledCoordinates_of_admissible

end VacuumBlackHoles
