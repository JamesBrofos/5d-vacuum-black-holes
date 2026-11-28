import BlackLens.FiveRodExtremalEquations
import BlackLens.FiveRodExtremalTaylor

/-! Exact Jacobians and continuous zero branches through the extremal corner
at horizon to inner-axis length ratio three. -/
namespace BlackLens.FiveRod.Extremal.Chart
noncomputable section
open Matrix Filter
open scoped Topology Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000

inductive Surface where
  | inner | outer
  deriving DecidableEq

def Surface.gap : Surface → Observable
  | .inner => .innerBalance
  | .outer => .outerBalance

def Surface.otherGap : Surface → Observable
  | .inner => .outerBalance
  | .outer => .innerBalance

def Surface.obs (k : Surface) : Fin 7 → Observable :=
  ![.leftTime,.horizon01,.horizon02,.inner02,.leftDifference,.innerDifference,k.gap]

def center : Vec ℚ := ![1,(3/2),(-5/2),0,2,(3/2),3]

def firstJet : Surface → Vec ℚ
  | .inner => ![(-7/2),(-5/2),(9/2),(21/4),(-6),(-15/2),(-6)]
  | .outer => ![(-7/2),(-5/2),(9/2),(21/4),(-27/2),(15/8),(51/4)]

def secondJet : Surface → Vec ℚ
  | .inner => ![11,(57/8),(-125/8),(-51/2),(43/2),(141/4),(75/4)]
  | .outer => ![(73/8),(3/2),(-95/2),(117/16),(289/8),(3/32),(615/16)]

def jacobian : Surface → Matrix (Fin 7) (Fin 7) ℚ
  | .inner => ![![16,0,0,0,0,0,0],![0,(-2),0,0,0,0,0],![(-1),1,(-1),(-1),0,0,0],![0,(-6),6,0,0,0,0],![24,16,(-16),(-16),(-40),0,(-16)],![0,(-15),15,0,15,(-12),12],![0,0,0,0,(11/2),2,6]]
  | .outer => ![![16,0,0,0,0,0,0],![0,(-2),0,0,0,0,0],![(-1),1,(-1),(-1),0,0,0],![0,(-6),6,0,0,0,0],![24,16,(-16),(-16),(-40),0,(-16)],![0,(-15),15,0,15,(-12),12],![0,0,0,0,(-11/2),2,(-8)]]

def jacobianInverse : Surface → Matrix (Fin 7) (Fin 7) ℚ
  | .inner => ![![(1/16),0,0,0,0,0,0],![0,(-1/2),0,0,0,0,0],![0,(-1/2),0,(1/6),0,0,0],![(-1/16),0,(-1),(-1/6),0,0,0],![(5/48),0,(2/3),(5/144),(-1/24),(-1/72),(-1/12)],![(5/192),0,(1/6),(95/576),(-1/96),(-19/288),(5/48)],![(-5/48),0,(-2/3),(-25/288),(1/24),(5/144),(5/24)]]
  | .outer => ![![(1/16),0,0,0,0,0,0],![0,(-1/2),0,0,0,0,0],![0,(-1/2),0,(1/6),0,0,0],![(-1/16),0,(-1),(-1/6),0,0,0],![(5/64),0,(1/2),(-5/144),(-1/32),(1/72),(1/12)],![(15/256),0,(3/8),(145/576),(-3/128),(-29/288),(-5/48)],![(-5/128),0,(-1/4),(25/288),(1/64),(-5/144),(-5/24)]]

def recentered (k : Surface) (o : Observable) : Taylor :=
  Taylor.branch center (firstJet k) (numerator o)

def system (k : Surface) (i : Fin 7) : Expr := (recentered k (k.obs i)).tail

theorem centered_rows (k : Surface) (i : Fin 7) :
    (recentered k (k.obs i)).constant=0 ∧ (recentered k (k.obs i)).linear=0 := by
  cases k <;> fin_cases i <;> decide +kernel

theorem system_zeros (k : Surface) (i : Fin 7) :
    (system k i).eval ((0:ℚ),secondJet k)=0 := by
  cases k <;> fin_cases i <;> decide +kernel

theorem system_jacobian (k : Surface) : jac (system k) (secondJet k)=jacobian k := by
  ext i j
  cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem jacobian_right (k : Surface) : jacobian k*jacobianInverse k=1 := by
  ext i j
  cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem jacobian_left (k : Surface) : jacobianInverse k*jacobian k=1 := by
  ext i j
  cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem zero_branch (k : Surface) :
    ∃ curve : ℝ→Vec ℝ, Tendsto curve (𝓝 0) (𝓝 (fun i => (secondJet k i:ℝ))) ∧
      ∀ᶠ s in 𝓝 0, ∀ i, (numerator (k.obs i)).eval
          (Taylor.shifted center (firstJet k) (s,curve s))=0 := by
  obtain ⟨curve,hlim,hrow⟩ := implicit_curve (system k) (secondJet k) (jacobianInverse k)
    (system_zeros k) ((system_jacobian k) ▸ jacobian_right k)
    ((system_jacobian k) ▸ jacobian_left k)
  refine ⟨curve,hlim,?_⟩
  filter_upwards [hrow] with s h i
  rw [Taylor.expansion]
  change ((recentered k (k.obs i)).constant:ℝ)+s*((recentered k (k.obs i)).linear:ℝ)+
    s^2*(system k i).eval (s,curve s)=0
  simp [(centered_rows k i).1,(centered_rows k i).2,h]

#print axioms zero_branch
end
end BlackLens.FiveRod.Extremal.Chart
