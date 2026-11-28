import BlackLens.FiveRodExtremalCalculus

/-! Polynomial substitution retaining the constant and linear Taylor coefficients.
It applies an ordinary implicit function theorem directly in second-order chart
coordinates and certifies the sign of a residue whose first two terms vanish. -/
namespace BlackLens.FiveRod.Extremal.Chart
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Taylor where
  constant : ℚ
  linear : ℚ
  tail : Expr
  whole : Expr

namespace Taylor
private def add (p q : Taylor) : Taylor :=
  ⟨p.constant+q.constant,p.linear+q.linear,.a p.tail q.tail,.a p.whole q.whole⟩

private def mul (p q : Taylor) : Taylor :=
  ⟨p.constant*q.constant,p.constant*q.linear+p.linear*q.constant,
   .a (.a (.m p.tail q.whole)
     (.m (.a (.c p.constant) (.m .s (.c p.linear))) q.tail)) (.c (p.linear*q.linear)),
   .m p.whole q.whole⟩

private def literal (q : ℚ) : Taylor := ⟨q,0,.c 0,.c q⟩

private def power (p : Taylor) : ℕ→Taylor
  | 0 => literal 1
  | k+1 => mul (power p k) p

def branch (a b : Vec ℚ) : Expr→Taylor
  | .c q => literal q
  | .s => ⟨0,1,.c 0,.s⟩
  | .x i =>
    ⟨a i,b i,.x i,.a (.a (.c (a i)) (.m .s (.c (b i)))) (.m (.p .s 2) (.x i))⟩
  | .a f g => add (branch a b f) (branch a b g)
  | .m f g => mul (branch a b f) (branch a b g)
  | .p f n => power (branch a b f) n

def shifted (a b : Vec ℚ) (p : Point ℝ) : Point ℝ :=
  (p.1,fun i => (a i:ℝ)+p.1*(b i:ℝ)+p.1^2*p.2 i)

private def represents (u : Point ℝ) (x : Taylor) (r : ℝ) : Prop :=
  Expr.eval u x.whole=r ∧ r=(x.constant:ℝ)+u.1*(x.linear:ℝ)+u.1^2*Expr.eval u x.tail

private theorem represents_const (u : Point ℝ) (a : ℚ) : represents u (literal a) a := by
  simp [represents,literal,Expr.eval]

private theorem represents_add {u : Point ℝ} {p q : Taylor} {a b : ℝ}
    (hp : represents u p a) (hq : represents u q b) : represents u (add p q) (a+b) := by
  obtain ⟨pw,pt⟩ := hp
  obtain ⟨qw,qt⟩ := hq
  simp only [represents,add,Expr.eval,Rat.cast_add,pw,qw,true_and]
  rw [pt,qt]
  ring

private theorem represents_mul {u : Point ℝ} {p q : Taylor} {a b : ℝ}
    (hp : represents u p a) (hq : represents u q b) : represents u (mul p q) (a*b) := by
  obtain ⟨pw,pt⟩ := hp
  obtain ⟨qw,qt⟩ := hq
  simp only [represents,mul,Expr.eval,Rat.cast_add,Rat.cast_mul,pw,qw,true_and]
  rw [pt,qt]
  ring

private theorem represents_power {u : Point ℝ} {p : Taylor} {a : ℝ}
    (h : represents u p a) (k : ℕ) : represents u (power p k) (a^k) := by
  induction k with
  | zero => simpa [power] using represents_const u 1
  | succ k ih => exact pow_succ a k ▸ represents_mul ih h

private theorem at_input (f : Expr) (a b : Vec ℚ) (u : Point ℝ) :
    represents u (branch a b f) (Expr.eval (shifted a b u) f) := by
  induction f with
  | c q => exact represents_const u q
  | s => simp [branch,represents,Expr.eval,shifted]
  | x i => simp [branch,represents,Expr.eval,shifted]
  | a f g hf hg => exact represents_add hf hg
  | m f g hf hg => exact represents_mul hf hg
  | p f k hf => exact represents_power hf k

theorem whole_eval (f : Expr) (a b : Vec ℚ) (u : Point ℝ) :
    Expr.eval u (branch a b f).whole=Expr.eval (shifted a b u) f :=
  (at_input f a b u).1

/-- Exact recentering, valid at every real s before division by any power of s. -/
theorem expansion (f : Expr) (a b : Vec ℚ) (u : Point ℝ) :
    Expr.eval (shifted a b u) f =
      ((branch a b f).constant:ℝ)+u.1*((branch a b f).linear:ℝ)+
      u.1^2*Expr.eval u (branch a b f).tail :=
  (at_input f a b u).2

end Taylor
#print axioms Taylor.expansion
end
end BlackLens.FiveRod.Extremal.Chart
