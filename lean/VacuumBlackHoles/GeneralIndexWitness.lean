import VacuumBlackHoles.GeneralIndexFromPoles

/-! The three-rod nonrotating Myers–Perry datum realizes both exterior
moments and the horizon expansion with equality at index one. -/
namespace VacuumBlackHoles.General.StaticWitness
noncomputable section
open GeneralGram
open scoped Matrix

def leftVec : Vec := ![0,1]
def rightVec : Vec := ![1,0]

def horizon : HorizonExpansion where
  A := 0
  B := 1
  ordered := zero_lt_one
  poles := ∅
  outside := by simp
  constant := !![-1,0;0,0]
  linear := !![1,0;0,-1]
  column := fun _ => 0
  weight := fun _ => 0
  dual := fun _ => 0
  positiveLeft := by simp
  positiveRight := by simp

theorem horizon_data : horizon.Endpoints leftVec rightVec 1 1 := by
  constructor
  · norm_num
  · norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [HorizonExpansion.angular,horizon,leftVec,outer,perp,Matrix.vecMulVec]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [HorizonExpansion.angular,horizon,rightVec,outer,perp,Matrix.vecMulVec]
  · intro y _ _
    simp [HorizonExpansion.angular,horizon,Matrix.det_fin_two]; ring

def side : Side 0 where
  nearerWeight := fun _ => 1
  fartherWeight := Fin.elim0
  H := 1
  toward := fun _ => ![0,1]
  away := Fin.elim0
  axisCoord := ![0,1]
  horizonCol := ![-1,0]

theorem native : Native side := by
  constructor
  · intro; norm_num [side]
  · exact fun i => Fin.elim0 i
  · norm_num [side]
  · intro i; fin_cases i; rfl
  · intro i j h; fin_cases i; fin_cases j <;> contradiction
  · exact fun i => Fin.elim0 i
  · exact fun i => Fin.elim0 i
  · rfl
  · rfl
  · norm_num [side]

def exterior : ExteriorPoles 0 where
  side := side
  native := native
  count := 0
  weight := Fin.elim0
  column := Fin.elim0
  nonneg := fun i => Fin.elim0 i
  moment := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Moment,side,GeneralGram.square,timeSlot,
      Matrix.vecMulVec,Fin.sum_univ_one]

theorem sharp : |wedge leftVec rightVec|=1 ∧
    |wedge leftVec rightVec| ≤ 1 := by
  refine ⟨by norm_num [wedge,leftVec,rightVec], ?_⟩
  exact balanced_index_from_poles exterior exterior horizon leftVec rightVec
    (by simpa [ExteriorPoles.adjacent,exterior,side] using horizon_data) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

#print axioms horizon_data
#print axioms sharp
end
end VacuumBlackHoles.General.StaticWitness
