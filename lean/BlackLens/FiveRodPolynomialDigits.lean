import Mathlib.Tactic

/-! Exact polynomial identity checks by nested natural-number digit uniqueness.
The coefficients are bounded by evaluation of both unsigned parts at one.
The computation at the selected integer point is kernel-reduced. -/

namespace BlackLens.FiveRod.PolynomialDigits
open Polynomial
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 0

private theorem eval_step (p : ℕ[X]) (b : ℕ) :
    b*p.divX.eval b+p.coeff 0=p.eval b := by
  simpa using congrArg (Polynomial.eval b) p.X_mul_divX_add

private theorem coeff_le (p : ℕ[X]) (k : ℕ) : p.coeff k ≤ p.eval 1 := by
  induction k generalizing p with
  | zero => have h := eval_step p 1; omega
  | succ k ih =>
    rw [← Polynomial.coeff_divX]
    have h := eval_step p 1
    have le := ih p.divX
    omega

private theorem same_const (p q : ℕ[X]) (b : ℕ) (hp : p.eval 1<b) (hq : q.eval 1<b)
    (eq : p.eval b=q.eval b) : p.coeff 0=q.coeff 0 := by
  have h := congrArg (·%b) eq
  rw [← eval_step p b,← eval_step q b,Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt ((coeff_le p 0).trans_lt hp),Nat.mod_eq_of_lt ((coeff_le q 0).trans_lt hq)] at h
  exact h

private theorem univariate (p q : ℕ[X]) (b : ℕ) (hp : p.eval 1<b) (hq : q.eval 1<b)
    (eq : p.eval b=q.eval b) : p=q := by
  ext k
  induction k generalizing p q with
  | zero => exact same_const p q b hp hq eq
  | succ k ih =>
    have zero := same_const p q b hp hq eq
    have h : b*p.divX.eval b=b*q.divX.eval b := by
      have h₁ := eval_step p b
      have h₂ := eval_step q b
      omega
    have bp : 0<b := Nat.zero_lt_of_lt hp
    rw [← Polynomial.coeff_divX,← Polynomial.coeff_divX]
    apply ih
    · have H := eval_step p 1; omega
    · have H := eval_step q 1; omega
    · exact Nat.eq_of_mul_eq_mul_left bp h

/-- A bounded evaluation point in a coefficient semiring, including the
earlier evaluations required to decode its remaining variables. -/
structure Decoder (R : Type) [CommSemiring R] where
  point : R →+* ℕ
  bounds : List ((R →+* ℕ) × ℕ)
  injective : ∀ p q : R, (∀ t ∈ bounds, t.1 p+t.1 q<t.2) → point p=point q → p=q

def ground : Decoder ℕ where
  point := RingHom.id _
  bounds := []
  injective := by intro _ _ _ h; exact h

def specialize {R S : Type} [CommSemiring R] [CommSemiring S] (f : R→+*S) (x : S) :
    R[X]→+*S := (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom f)

@[simp] theorem specialize_C {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R→+*S) (x : S) (v : R) : specialize f x (C v)=f v := by simp [specialize]
@[simp] theorem specialize_X {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R→+*S) (x : S) : specialize f x (X : R[X])=x := by simp [specialize]

def lift {R : Type} [CommSemiring R] (D : Decoder R) (b : ℕ) : Decoder R[X] where
  point := specialize D.point b
  bounds := (specialize D.point 1,b)::D.bounds.map (fun w => (specialize w.1 1,w.2))
  injective := by
    intro p q H h
    have big : (p.map D.point).eval 1+(q.map D.point).eval 1<b := H (specialize D.point 1,b) (by simp)
    have pol := univariate (p.map D.point) (q.map D.point) b (by omega) (by omega) h
    ext k
    apply D.injective
    · intro w hw
      have mem : (specialize w.1 1,w.2) ∈ (specialize D.point 1,b)::
          D.bounds.map (fun u => (specialize u.1 1,u.2)) := by
        apply List.mem_cons_of_mem
        exact List.mem_map_of_mem hw
      have sum : (p.map w.1).eval 1+(q.map w.1).eval 1<w.2 := H _ mem
      have x := coeff_le (p.map w.1) k
      have y := coeff_le (q.map w.1) k
      rw [Polynomial.coeff_map] at x y
      omega
    · simpa only [Polynomial.coeff_map] using congrArg (fun f : ℕ[X] => f.coeff k) pol

end
end BlackLens.FiveRod.PolynomialDigits
