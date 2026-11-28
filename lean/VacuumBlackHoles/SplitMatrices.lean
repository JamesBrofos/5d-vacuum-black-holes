import VacuumBlackHoles.SameSideMatrices
import VacuumBlackHoles.FiveRodOuterMoments

/-! Original transfer matrices for the opposite-side order L,D,H,E,R. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix
open scoped Matrix
abbrev Mat := SameSide.Mat ℝ
abbrev Vec := Fin 3 → ℝ
abbrev Frame := SameSide.Frame ℝ
abbrev C : Mat := SameSide.infinityForm

structure Data where
  a : ℝ
  b : ℝ
  d : ℝ
  e : ℝ
  j1 : ℝ
  j2 : ℝ
  w1 : ℝ
  w2 : ℝ
  f : ℝ
  x : ℝ
  g : ℝ
  t : ℝ

def Data.h (p : Data) := 1-p.w1*p.j1-p.w2*p.j2
def Data.Y (p : Data) := p.d+p.h
def Data.Z (p : Data) := p.Y+p.e
def Data.beta (p : Data) := p.w2-p.a*p.f-p.g
def Data.leftX (p : Data) := -p.w2*p.j1+p.a*(p.d+p.a*p.x)-p.t
def Data.rightT (p : Data) := -p.w1+p.f+p.b*p.g
def Data.rightX (p : Data) := p.w1*p.j2+p.x-p.b*(p.e+p.b*p.t)
def Data.J (p : Data) := p.j1+p.a*p.j2
def Data.reflect (p : Data) : Data :=
  ⟨p.b,p.a,p.e,p.d,p.j2,p.j1,p.w2,p.w1,p.g,p.t,p.f,p.x⟩

inductive Rod | L | D | H | E | R deriving DecidableEq
inductive Corner | LD | DH | HE | ER deriving DecidableEq
inductive FiniteRod | D | H | E deriving DecidableEq

def Corner.lo : Corner → Rod | .LD => .L | .DH => .D | .HE => .H | .ER => .E
def Corner.hi : Corner → Rod | .LD => .D | .DH => .H | .HE => .E | .ER => .R

def Data.atY (p : Data) : Corner → ℝ | .LD => 0 | .DH => p.d | .HE => p.Y | .ER => p.Z

def Data.frame (p : Data) : Rod → Frame
  | .L => ⟨1,1⟩
  | .D => ⟨!![1,0,0;0,-p.a,1;0,1,0], !![1,0,0;0,0,1;0,1,p.a]⟩
  | .H => ⟨!![-p.w1,-p.w2,1;1,0,0;0,1,0], !![0,1,0;0,0,1;1,p.w1,p.w2]⟩
  | .E => ⟨!![1,0,0;0,1,0;0,-p.b,1], !![1,0,0;0,1,0;0,p.b,1]⟩
  | .R => ⟨!![1,0,0;0,0,1;0,1,0], !![1,0,0;0,0,1;0,1,0]⟩

def Data.upper (p : Data) : Rod → ℝ×ℝ
  | .L => (p.beta,p.leftX) | .D => (p.f,p.x) | .H => (p.j1,p.j2) | .E => (p.g,p.t)
  | .R => (0,0)

def Data.lower (p : Data) : Rod → ℝ×ℝ
  | .R => (p.rightT,p.rightX) | _ => (0,0)

def Data.step (p : Data) (i : Corner) (y : ℝ) (rev : Bool) : Mat :=
  let x := y-p.atY i
  if rev then (p.frame i.hi).adj (p.lower i.hi) x * (p.frame i.lo).block (p.upper i.lo) x
  else (p.frame i.lo).adj (p.upper i.lo) x * (p.frame i.hi).block (p.lower i.hi) x

def product (f g : Corner → Mat) : Rod → Mat
  | .L => -(C*(f .LD*f .DH*f .HE*f .ER)ᵀ)
  | .D => -(g .LD*C*(f .DH*f .HE*f .ER)ᵀ)
  | .H => -(g .DH*g .LD*C*(f .HE*f .ER)ᵀ)
  | .E => -(g .HE*g .DH*g .LD*C*(f .ER)ᵀ)
  | .R => -(g .ER*g .HE*g .DH*g .LD*C)

def Data.num (p : Data) (k : Rod) (y : ℝ) : Mat :=
  (p.frame k).inv * product (fun i => p.step i y false) (fun i => p.step i y true) k *
    (p.frame k).invᵀ

def Data.other (p : Data) : Corner → ℝ
  | .LD => (-p.d)*(-p.Y)*(-p.Z)
  | .DH => p.d*(p.d-p.Y)*(p.d-p.Z)
  | .HE => p.Y*(p.Y-p.d)*(p.Y-p.Z)
  | .ER => p.Z*(p.Z-p.d)*(p.Z-p.Y)

def Data.pole (p : Data) (k : Rod) (i : Corner) : Mat :=
  (p.other i)⁻¹ • p.num k (p.atY i)

def Data.r (p : Data) (k : Rod) (i : Corner) := p.pole k i 2 2 / 2

def Data.spectral (p : Data) (y : ℝ) := C*(p.step .LD y false*p.step .DH y false*
  p.step .HE y false*p.step .ER y false)

/-- Polynomial spectral symmetry of the original cleared forward product. -/
def SymmetricData (p : Data) := ∀ y, (p.spectral y).IsSymm

structure Signed (p : Data) : Prop where
  d : 0<p.d
  horizon : 0<p.h
  e : 0<p.e
  symmetry : SymmetricData p
  l : p.r .L .LD<0
  dm : 0<p.r .D .LD
  dp : p.r .D .DH<0
  hm : p.r .H .DH<0
  hp : 0<p.r .H .HE
  em : 0<p.r .E .HE
  ep : p.r .E .ER<0
  r : 0<p.r .R .ER

theorem frame_cancel (p : Data) (i : Rod) :
    (p.frame i).basis*(p.frame i).inv=1 ∧ (p.frame i).inv*(p.frame i).basis=1 := by
  cases i <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Data.frame]

theorem other_ne (p : Data) (hd : 0<p.d) (hh : 0<p.h) (he : 0<p.e) (i : Corner) :
    p.other i≠0 := by
  cases i <;> unfold Data.other <;> apply mul_ne_zero
  all_goals first | apply mul_ne_zero | skip
  all_goals (dsimp [Data.Z, Data.Y]; linarith)

theorem distinct (p : Data) (hd : 0<p.d) (hh : 0<p.h) (he : 0<p.e)
    {i j : Corner} (hij : i≠j) : p.atY i-p.atY j≠0 := by
  cases i <;> cases j <;> first | contradiction | (unfold Data.atY;dsimp [Data.Y,Data.Z];linarith)

theorem left_sym (p : Data) (h : SymmetricData p) (y : ℝ) : (p.num .L y).IsSymm := by
  let Q := p.step .LD y false*p.step .DH y false*p.step .HE y false*p.step .ER y false
  have hc : C*C=1 ∧ Cᵀ=C := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [SameSide.infinityForm]
  have eq := (h y).eq
  change (C*Q)ᵀ=C*Q at eq
  rw [Matrix.transpose_mul,hc.2] at eq
  have sx : C*Qᵀ=Q*C := by
    calc _ = C*(Qᵀ*C)*C := by simp only [Matrix.mul_assoc,hc.1,Matrix.mul_one]
         _ = _ := by rw [eq,←Matrix.mul_assoc C C,hc.1,Matrix.one_mul]
  change (p.num .L y)ᵀ=_
  simp only [Data.num,Data.frame,product,Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one,
    Matrix.transpose_neg,Matrix.transpose_mul,Matrix.transpose_transpose,hc.2]
  simpa only [Q, Matrix.transpose_mul] using congrArg Neg.neg sx.symm

end
end VacuumBlackHoles.Split
