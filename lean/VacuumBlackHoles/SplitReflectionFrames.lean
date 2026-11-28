import VacuumBlackHoles.SplitUpperPoles
import VacuumBlackHoles.SplitGramMatrices

/-! Reversal of the original split matrices, exchanging the angles and finite rods. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix Filter
open scoped Matrix Topology

def Rod.flip : Rod → Rod | .L => .R | .D => .E | .H => .H | .E => .D | .R => .L
def Corner.flip : Corner → Corner | .LD => .ER | .DH => .HE | .HE => .DH | .ER => .LD
def swap : Mat := !![1,0,0;0,0,1;0,1,0]
def Data.jumpPair (p : Data) : Rod → ℝ×ℝ
  | .D => (p.f,p.x) | .H => (p.j1,p.j2) | .E => (p.g,p.t) | _ => (0,0)
def flipCore (f : ℝ×ℝ) : Mat := !![1,0,-f.1;0,1,-f.2;0,0,-1]
def Data.fluxGauge (p : Data) (i : Rod) :=
  (p.frame i).basis*flipCore (p.jumpPair i)*(p.frame i).inv
def Data.toStar (p : Data) (i : Rod) := swap*p.fluxGauge i
def Data.fromStar (p : Data) (i : Rod) := p.fluxGauge i*swap

theorem gauge_cancel (p : Data) (i : Rod) : p.fromStar i*p.toStar i=1 := by
  have sw : swap*swap=1 := by ext i j;fin_cases i <;> fin_cases j <;> norm_num [swap]
  have gu : flipCore (p.jumpPair i)*flipCore (p.jumpPair i)=1 := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [flipCore]
  simp only [Data.fromStar,Data.toStar,Data.fluxGauge,Matrix.mul_assoc,
    ←Matrix.mul_assoc swap swap,sw,Matrix.one_mul,←Matrix.mul_assoc (p.frame i).inv (p.frame i).basis,
    (frame_cancel p i).2,←Matrix.mul_assoc (flipCore _) (flipCore _),gu,(frame_cancel p i).1]

theorem exteriors (p : Data) :
    p.fromStar .R*C*(p.fromStar .L)ᵀ=C ∧ C*p.toStar .R=(p.fromStar .L)ᵀ*C ∧ Cᵀ=C := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Data.fromStar,Data.toStar,Data.fluxGauge,Data.jumpPair,Data.frame,flipCore,swap,
      SameSide.infinityForm,Matrix.mul_apply,Matrix.transpose_apply,Matrix.vecMul_apply_eq_sum,
      Fin.sum_univ_three]

theorem reflected_endpoint (p : Data) (i : Corner) : p.reflect.atY i.flip=p.Z-p.atY i := by
  cases i <;> simp [Data.reflect,Data.atY,Corner.flip,Data.Z,Data.Y,Data.h] <;> ring

theorem reflected_other (p : Data) (i : Corner) : p.reflect.other i.flip= -p.other i := by
  cases i <;> simp [Data.reflect,Data.other,Corner.flip,Data.Z,Data.Y,Data.h] <;> ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
theorem flip_steps (p : Data) (i : Corner) (y : ℝ) :
    p.reflect.step i.flip (p.Z-y) false= -(p.toStar i.hi*p.step i y true*p.fromStar i.lo) ∧
    p.reflect.step i.flip (p.Z-y) true= -(p.toStar i.lo*p.step i y false*p.fromStar i.hi) := by
  have shift : p.Z-y-p.reflect.atY i.flip= -(y-p.atY i) := by rw [reflected_endpoint];ring
  simp only [Data.step,shift,Bool.false_eq_true,↓reduceIte]
  cases i <;> constructor <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [Corner.flip,Corner.hi,Corner.lo,Data.reflect,Data.frame,Data.upper,Data.lower,
      Data.fromStar,Data.toStar,Data.fluxGauge,Data.jumpPair,SameSide.Frame.block,
      SameSide.Frame.adj,SameSide.core,SameSide.adjCore,flipCore,swap,Data.beta,Data.leftX,
      Data.rightT,Data.rightX] <;> ring

theorem outside_edges (p : Data) :
    p.fromStar .R*C=C*(p.toStar .L)ᵀ ∧ C*(p.fromStar .L)ᵀ=p.toStar .R*C := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Data.fromStar,Data.toStar,Data.fluxGauge,Data.jumpPair,Data.frame,flipCore,swap,
      SameSide.infinityForm,Matrix.mul_apply,Matrix.transpose_apply,Matrix.vecMul_apply_eq_sum,
      Fin.sum_univ_three]

#print axioms flip_steps
end
end VacuumBlackHoles.Split
