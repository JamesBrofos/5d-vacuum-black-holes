import BlackLens.FiveRodPolynomialDigits

/-! Operations and their preservation under specialization. A certificate may share any
of its subexpressions, including the minors of a Sylvester matrix. -/
namespace BlackLens.FiveRod.PolynomialDigits
open Polynomial
open scoped Polynomial
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Operations (R : Type) where
  lit : ℕ→R
  var : ℕ→R
  add : R→R→R
  neg : R→R
  mul : R→R→R
  pow : R→ℕ→R

def integerOps (x : ℕ→R) [CommRing R] : Operations R :=
  ⟨Nat.cast,x,(·+·),(-·),(·*·),(·^·)⟩

def unsignedOps (x : ℕ→ℕ) : Operations ℕ := ⟨id,x,(·+·),id,(·*·),(·^·)⟩

private def product [CommSemiring R] (a b : R×R) : R×R :=
  (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)

private def power [CommSemiring R] (a : R×R) : ℕ→R×R
  | 0 => (1,0)
  | n+1 => product (power a n) a

private def splitOps (x : ℕ→R) [CommSemiring R] : Operations (R×R) :=
  ⟨fun n => (n,0),fun i => (x i,0), fun a b => (a.1+b.1,a.2+b.2),Prod.swap,
    product,power⟩

structure Preserves (A : Operations R) (B : Operations S) (f : R→S) : Prop where
  lit : ∀ n, f (A.lit n)=B.lit n
  var : ∀ n, f (A.var n)=B.var n
  add : ∀ a b, f (A.add a b)=B.add (f a) (f b)
  neg : ∀ a, f (A.neg a)=B.neg (f a)
  mul : ∀ a b, f (A.mul a b)=B.mul (f a) (f b)
  pow : ∀ a n, f (A.pow a n)=B.pow (f a) n

structure Circuit where
  eval : {R : Type} → Operations R → R
  maps : ∀ {R S : Type} (A : Operations R) (B : Operations S) (f : R→S),
    Preserves A B f → f (eval A)=eval B

namespace Circuit
def c (n : ℕ) : Circuit :=
  ⟨fun o => o.lit n,fun _ _ _ h => h.lit _⟩
def v (i : ℕ) : Circuit :=
  ⟨fun o => o.var i,fun _ _ _ h => h.var _⟩
def a (x y : Circuit) : Circuit :=
  ⟨fun o => o.add (x.eval o) (y.eval o),by
    intro R S A B f h
    rw [h.add,x.maps A B f h,y.maps A B f h]⟩
def n (x : Circuit) : Circuit :=
  ⟨fun o => o.neg (x.eval o),by
    intro R S A B f h
    rw [h.neg,x.maps A B f h]⟩
def m (x y : Circuit) : Circuit :=
  ⟨fun o => o.mul (x.eval o) (y.eval o),by
    intro R S A B f h
    rw [h.mul,x.maps A B f h,y.maps A B f h]⟩
def p (x : Circuit) (k : ℕ) : Circuit :=
  ⟨fun o => o.pow (x.eval o) k,by
    intro R S A B f h
    rw [h.pow,x.maps A B f h]⟩
end Circuit

private theorem unsigned [CommSemiring R] (x : ℕ→R) (φ : R→+*ℕ) :
    Preserves (splitOps x) (unsignedOps (fun i => φ (x i))) (fun v => φ (v.1+v.2)) := by
  constructor
  · intro n; simp [splitOps,unsignedOps]
  · intro i; simp [splitOps,unsignedOps]
  · intro a b; simp [splitOps,unsignedOps]; ring
  · intro a; simp [splitOps,unsignedOps,add_comm]
  · intro a b; simp [splitOps,unsignedOps,product]; ring
  · intro a n
    change φ ((power a n).1+(power a n).2)=(φ (a.1+a.2))^n
    induction n with
    | zero => simp [power]
    | succ n ih =>
      rw [pow_succ,← ih,← map_mul]
      congr 1
      simp [power,product]
      ring

private theorem signed [CommSemiring R] [CommRing S] (x : ℕ→R) (φ : R→+*S) :
    Preserves (splitOps x) (integerOps (fun i => φ (x i))) (fun v => φ v.1-φ v.2) := by
  constructor
  · intro n; simp [splitOps,integerOps]
  · intro i; simp [splitOps,integerOps]
  · intro a b; simp [splitOps,integerOps]; ring
  · intro a; simp [splitOps,integerOps]
  · intro a b; simp [splitOps,integerOps,product]; ring
  · intro a n
    change φ (power a n).1-φ (power a n).2=(φ a.1-φ a.2)^n
    induction n with
    | zero => simp [power]
    | succ n ih => rw [pow_succ,← ih]; simp [power,product]; ring


def triple (a b c : R) : ℕ→R | 0 => a | 1 => b | _ => c
def quad (a b c d : R) : ℕ→R | 0 => a | 1 => b | 2 => c | _ => d

abbrev T₁ := Polynomial ℕ
abbrev T₂ := Polynomial T₁
abbrev T₃ := Polynomial T₂
private noncomputable instance : CommSemiring T₃ := @Polynomial.commSemiring T₂ inferInstance
abbrev T₄ := Polynomial T₃
private noncomputable instance : CommSemiring T₄ := @Polynomial.commSemiring T₃ inferInstance

def mass (e : Circuit) (x : ℕ→ℕ) := e.eval (unsignedOps x)
def score (e : Circuit) [CommRing R] (x : ℕ→R) := e.eval (integerOps x)

private noncomputable def formal₃ : ℕ→T₃ := triple (C (C (X : T₁))) (C (X : T₂)) (X : T₃)
private noncomputable def special₃ [CommSemiring R] (φ : ℕ→+*R) (a b c : R) : T₃→+*R := (specialize (specialize (specialize φ a) b) c)
private theorem at_triple [CommSemiring R] (φ : ℕ→+*R) (a b c : R) :
    (fun i => special₃ φ a b c (formal₃ i))=triple a b c := by
  funext i
  cases i with
  | zero => simp [formal₃,triple,special₃]
  | succ i =>
    cases i <;> simp [formal₃,triple,special₃]

def packed3 (e : Circuit) (b₁ b₂ b₃ : ℕ) : Prop :=
  mass e (triple 1 1 1)<b₁ ∧
  mass e (triple b₁ 1 1)<b₂ ∧
  mass e (triple b₁ b₂ 1)<b₃ ∧
  score e (triple (b₁:ℤ) b₂ b₃)=0

instance (e : Circuit) (b₁ b₂ b₃ : ℕ) : Decidable (packed3 e b₁ b₂ b₃) := by
  unfold packed3
  infer_instance

/-- Exact decoding in 3 variables. -/
theorem decode3 (e : Circuit) (b₁ b₂ b₃ : ℕ)
    (checks : packed3 e b₁ b₂ b₃) (a b c : ℝ) : score e (triple a b c)=0 := by
  rcases checks with ⟨h0,h1,h2,zero⟩
  let v := e.eval (splitOps formal₃)
  let N := RingHom.id ℕ
  have unsignedValue (a b c : ℕ) : special₃ N a b c (v.1+v.2)=mass e (triple a b c) := by
    have h := e.maps _ _ _ (unsigned formal₃ (special₃ N a b c))
    rw [at_triple] at h
    exact h
  have eval {R : Type} [CommRing R] (a b c : R) :
      special₃ (Nat.castRingHom R) a b c v.1-special₃ (Nat.castRingHom R) a b c v.2=
      score e (triple a b c) := by
    have h := e.maps _ _ _ (signed formal₃ (special₃ (Nat.castRingHom R) a b c))
    rw [at_triple] at h
    exact h
  let D := (lift (lift (lift ground b₁) b₂) b₃)
  have both : v.1=v.2 := by
    apply D.injective
    · intro t ht
      change t ∈ [(special₃ N b₁ b₂ 1,b₃), (special₃ N b₁ 1 1,b₂), (special₃ N 1 1 1,b₁)] at ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl <;> dsimp only <;> rw [← map_add,unsignedValue] <;> assumption
    · have intpoint : ((Nat.castRingHom ℤ).comp D.point) v.1-
          ((Nat.castRingHom ℤ).comp D.point) v.2=0 := by
        have h := e.maps _ _ _ (signed formal₃ ((Nat.castRingHom ℤ).comp D.point))
        have T : (fun i => ((Nat.castRingHom ℤ).comp D.point) (formal₃ i))=triple (b₁:ℤ) b₂ b₃ := by
          change (fun i => (↑(special₃ N b₁ b₂ b₃ (formal₃ i)):ℤ))=_
          have h' := at_triple N b₁ b₂ b₃
          funext k
          change (↑((fun i => special₃ N b₁ b₂ b₃ (formal₃ i)) k):ℤ)=_
          rw [h']
          cases k with
          | zero => rfl
          | succ k =>
            cases k <;> rfl
        rw [T] at h
        exact h.trans zero
      change (D.point v.1:ℤ)-(D.point v.2:ℤ)=0 at intpoint
      exact_mod_cast sub_eq_zero.mp intpoint
  have h := eval a b c
  rw [both,sub_self] at h
  exact h.symm

private noncomputable def formal₄ : ℕ→T₄ := quad (C (C (C (X : T₁)))) (C (C (X : T₂))) (C (X : T₃)) (X : T₄)
private noncomputable def special₄ [CommSemiring R] (φ : ℕ→+*R) (a b c d : R) : T₄→+*R := (specialize (specialize (specialize (specialize φ a) b) c) d)
private theorem at_quad [CommSemiring R] (φ : ℕ→+*R) (a b c d : R) :
    (fun i => special₄ φ a b c d (formal₄ i))=quad a b c d := by
  funext i
  cases i with
  | zero => simp [formal₄,quad,special₄]
  | succ i =>
    cases i with
    | zero => simp [formal₄,quad,special₄]
    | succ i =>
      cases i <;> simp [formal₄,quad,special₄]

def packed4 (e : Circuit) (b₁ b₂ b₃ b₄ : ℕ) : Prop :=
  mass e (quad 1 1 1 1)<b₁ ∧
  mass e (quad b₁ 1 1 1)<b₂ ∧
  mass e (quad b₁ b₂ 1 1)<b₃ ∧
  mass e (quad b₁ b₂ b₃ 1)<b₄ ∧
  score e (quad (b₁:ℤ) b₂ b₃ b₄)=0

instance (e : Circuit) (b₁ b₂ b₃ b₄ : ℕ) : Decidable (packed4 e b₁ b₂ b₃ b₄) := by
  unfold packed4
  infer_instance

/-- Exact decoding in 4 variables. -/
theorem decode4 (e : Circuit) (b₁ b₂ b₃ b₄ : ℕ)
    (checks : packed4 e b₁ b₂ b₃ b₄) (a b c d : ℝ) : score e (quad a b c d)=0 := by
  rcases checks with ⟨h0,h1,h2,h3,zero⟩
  let v := e.eval (splitOps formal₄)
  let N := RingHom.id ℕ
  have unsignedValue (a b c d : ℕ) : special₄ N a b c d (v.1+v.2)=mass e (quad a b c d) := by
    have h := e.maps _ _ _ (unsigned formal₄ (special₄ N a b c d))
    rw [at_quad] at h
    exact h
  have eval {R : Type} [CommRing R] (a b c d : R) :
      special₄ (Nat.castRingHom R) a b c d v.1-special₄ (Nat.castRingHom R) a b c d v.2=
      score e (quad a b c d) := by
    have h := e.maps _ _ _ (signed formal₄ (special₄ (Nat.castRingHom R) a b c d))
    rw [at_quad] at h
    exact h
  let D := (lift (lift (lift (lift ground b₁) b₂) b₃) b₄)
  have both : v.1=v.2 := by
    apply D.injective
    · intro t ht
      change t ∈ [(special₄ N b₁ b₂ b₃ 1,b₄), (special₄ N b₁ b₂ 1 1,b₃), (special₄ N b₁ 1 1 1,b₂), (special₄ N 1 1 1 1,b₁)] at ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> dsimp only <;> rw [← map_add,unsignedValue] <;> assumption
    · have intpoint : ((Nat.castRingHom ℤ).comp D.point) v.1-
          ((Nat.castRingHom ℤ).comp D.point) v.2=0 := by
        have h := e.maps _ _ _ (signed formal₄ ((Nat.castRingHom ℤ).comp D.point))
        have T : (fun i => ((Nat.castRingHom ℤ).comp D.point) (formal₄ i))=quad (b₁:ℤ) b₂ b₃ b₄ := by
          change (fun i => (↑(special₄ N b₁ b₂ b₃ b₄ (formal₄ i)):ℤ))=_
          have h' := at_quad N b₁ b₂ b₃ b₄
          funext k
          change (↑((fun i => special₄ N b₁ b₂ b₃ b₄ (formal₄ i)) k):ℤ)=_
          rw [h']
          cases k with
          | zero => rfl
          | succ k =>
            cases k with
            | zero => rfl
            | succ k =>
              cases k <;> rfl
        rw [T] at h
        exact h.trans zero
      change (D.point v.1:ℤ)-(D.point v.2:ℤ)=0 at intpoint
      exact_mod_cast sub_eq_zero.mp intpoint
  have h := eval a b c d
  rw [both,sub_self] at h
  exact h.symm

#print axioms decode3
#print axioms decode4
end BlackLens.FiveRod.PolynomialDigits
