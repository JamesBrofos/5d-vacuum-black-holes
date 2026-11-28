import BlackLens.FiveRodIntegerCircuit

namespace BlackLens.FiveRod.PolynomialDigits
namespace Circuit
instance : Add Circuit := ⟨a⟩
instance : Neg Circuit := ⟨n⟩
instance : Sub Circuit := ⟨fun x y => a x (n y)⟩
instance : Mul Circuit := ⟨m⟩
instance : Pow Circuit ℕ := ⟨p⟩
instance (i : ℕ) : OfNat Circuit i := ⟨c i⟩

variable [CommRing R] (x y : Circuit) (v : ℕ→R)
@[simp] theorem score_add : score (x+y) v=score x v+score y v := rfl
@[simp] theorem score_neg : score (-x) v= -score x v := rfl
@[simp] theorem score_sub : score (x-y) v=score x v-score y v := by
  rw [sub_eq_add_neg (score x v)]
  rfl
@[simp] theorem score_mul : score (x*y) v=score x v*score y v := rfl
@[simp] theorem score_pow (i : ℕ) : score (x^i) v=(score x v)^i := rfl
@[simp] theorem score_num (i : ℕ) : score (OfNat.ofNat i : Circuit) v=(i:R) := rfl
@[simp] theorem score_var (i : ℕ) : score (Circuit.v i) v=v i := rfl

end Circuit
end BlackLens.FiveRod.PolynomialDigits
