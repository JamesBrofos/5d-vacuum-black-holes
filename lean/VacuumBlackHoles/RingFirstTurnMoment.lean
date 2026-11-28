import VacuumBlackHoles.RingFirstTurnRows
import VacuumBlackHoles.RingTerminalAngularMoment
import VacuumBlackHoles.RingExteriorSpinNodes

/-! Angular contraction against the first three rod generators at both
horizon endpoints, for arbitrary finite axis lists. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
noncomputable section
open SameSide GeneralTransfer Matrix Finset
open scoped Matrix BigOperators

namespace Sites
variable {d : GeneralTransfer.Data} (p : Sites d)

def coefficients (y : ℝ) : TerminalAngular.Vec := ![y,p.c*(y-p.s)-p.f,-(y-p.s)*p.t]

private def slot (j : Fin (d.leftAxes.length+1)) : RawSlot d := Sum.inl j.succ
private def slots : Fin 3 → RawSlot d :=
  ![slot ⟨0,by omega⟩,slot ⟨1,by have a := p.size; omega⟩,slot ⟨2,by have a := p.size; omega⟩]

private theorem projections (j : ℕ) :
    allLower d j ∘ p.slots=![lowerCol d j 0 2,lowerCol d j 1 2,lowerCol d j 2 2] ∧
    allUpper d j ∘ p.slots=![upperCol d j 0 2,upperCol d j 1 2,upperCol d j 2 2] := by
  constructor <;> funext k <;> fin_cases k <;> rfl

private theorem coordinates (j : Fin 3) :
    (fun i => (rodAt d (position d (p.slots i))).inv 2 j)=
      ![d.L.inv 2 j,p.A.inv 2 j,p.C.inv 2 j] := by
  funext i
  fin_cases i
  · exact congrArg (fun a : R => a.inv 2 j) p.positions.1
  · exact congrArg (fun a : R => a.inv 2 j) p.positions.2.1
  · exact congrArg (fun a : R => a.inv 2 j) p.positions.2.2

private theorem outside_horizon (h : Signed d) {j : ℕ} (hj : j < d.corners.length) :
    0 ≤ (d.A-(nodeAt d j).atY)*(d.B-(nodeAt d j).atY) := by
  have top := horizon_index_lt d
  have ab : d.A < d.B := lt_add_of_pos_right _ h.horizon
  rcases lt_trichotomy j d.firstPart.length with early|rfl|late
  · have le : (nodeAt d j).atY ≤ d.A := by
      simpa only [node_horizon_lower,GeneralTransfer.Data.horizonLower] using
        (ordered d h j d.firstPart.length (by omega) early).le
    exact mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (le.trans ab.le))
  · simp [node_horizon_lower,GeneralTransfer.Data.horizonLower]
  · rcases eq_or_lt_of_le (show d.firstPart.length+1 ≤ j from late) with eq|lt
    · rw [←eq,node_horizon_upper]; simp [GeneralTransfer.Data.horizonUpper]
    · have le : d.B ≤ (nodeAt d j).atY := by
        simpa only [node_horizon_upper,GeneralTransfer.Data.horizonUpper] using
          (ordered d h (d.firstPart.length+1) j hj lt).le
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ab.le.trans le)) (sub_nonpos.mpr le)

private theorem total_at_infinity (ua : p.k^2=1) (az : p.A.inv 2 2=0) (uc : p.t^2=1)
    (y Y : ℝ) :
    let m : TerminalAngular.Vec := ![d.L.inv 2 1,p.A.inv 2 1,p.C.inv 2 1]
    let n : TerminalAngular.Vec := ![d.L.inv 2 2,p.A.inv 2 2,p.C.inv 2 2]
    (p.coefficients y ⬝ᵥ m)*(p.coefficients Y ⬝ᵥ m)-
    (p.coefficients y ⬝ᵥ n)*(p.coefficients Y ⬝ᵥ n)=p.f^2-p.s^2 := by
  have read1 (x : ℝ) : p.coefficients x ⬝ᵥ ![d.L.inv 2 1,p.A.inv 2 1,p.C.inv 2 1] = -p.k*p.f := by
    simp [coefficients,c,GeneralTransfer.Data.L,leftRod,dotProduct,Fin.sum_univ_three,k]
    dsimp only [k] at ua
    linear_combination (p.t*p.C.inv 2 1*(x-p.s))*ua
  have read2 (x : ℝ) : p.coefficients x ⬝ᵥ ![d.L.inv 2 2,p.A.inv 2 2,p.C.inv 2 2] = p.s := by
    simp [coefficients,GeneralTransfer.Data.L,leftRod,dotProduct,Fin.sum_univ_three,az,t]
    dsimp only [t] at uc
    linear_combination -(x-p.s)*uc
  dsimp only
  rw [read1,read1,read2,read2]
  linear_combination p.f^2*ua

/-- Every later pole contributes a nonpositive amount to the angular moment.
The two exceptional horizon weights are killed by the endpoint factors. -/
theorem affine_contraction (h : Signed d) (ua : p.k^2=1) (az : p.A.inv 2 2=0)
    (uc : p.t^2=1) (b0 : upperWeight d 0=lowerWeight d 0)
    (b1 : upperWeight d 1=lowerWeight d 1) :
    (upperWeight d 0*d.A*d.B-p.s^2)*(1-p.z^2) ≤
      upperWeight d 1*(d.A-p.s)*(d.B-p.s)*(1-(p.c-p.z)^2) := by
  let g := p.slots
  let term (i : ℕ) := TerminalAngular.bilinear ((rawPole d i).submatrix g g)
    (p.coefficients d.A) (p.coefficients d.B)
  have len : 1 < d.corners.length := by rw [corner_count]; have n := p.size; omega
  have sp (i : Fin 3) : Spatial d (g i) := by fin_cases i <;> exact Spatial.left _
  have total : ∑ j ∈ range d.corners.length, term j=p.f^2-p.s^2 := by
    have eq := TerminalAngular.raw_contraction d h g sp (p.coefficients d.A) (p.coefficients d.B)
    change _ = (_ ⬝ᵥ (fun i => (rodAt d (position d (p.slots i))).inv 2 1))*_ - _ at eq
    rw [p.coordinates 1,p.coordinates 2] at eq
    exact eq.trans (p.total_at_infinity ua az uc _ _)
  have eval (i : ℕ) := TerminalAngular.square_contraction g (allLower d i) (allUpper d i)
    (p.coefficients d.A) (p.coefficients d.B) (lowerWeight d i) (upperWeight d i)
  have atPole (i : ℕ) := p.projections i
  have transverse := p.local_columns h ua az uc
  have s_pos := (p.normals h).1.positive
  have fz : p.f= -p.s*p.z := by dsimp [z,s]; field_simp [s_pos.ne']
  have local0 (a : ℝ) : p.coefficients a ⬝ᵥ ![0,1,lowerCol d 0 2 2]=p.z*a := by
    simp [coefficients,dotProduct,Fin.sum_univ_three,fz]
    linear_combination -(a-p.s)*transverse.2
  have first : term 0=upperWeight d 0*(p.z^2-1)*d.A*d.B := by
    have eq := eval 0
    change _= _*(_ ⬝ᵥ (allLower d 0 ∘ p.slots))*_ - _ at eq
    rw [(atPole 0).1,(atPole 0).2,lower_outside d 0 0 2 le_rfl,
      lower_own d h 0 (by omega),upper_own d h 0 (by omega),
      upper_outside d 0 1 2 (by decide),upper_outside d 0 2 2 (by decide)] at eq
    change TerminalAngular.bilinear ((rawPole d 0).submatrix g g) _ _=_
    rw [rawPole,eq,local0,local0,←b0]
    simp [coefficients,dotProduct,Fin.sum_univ_three]; ring
  have local1 (a : ℝ) : p.coefficients a ⬝ᵥ ![-p.z,1,0]=(p.c-p.z)*(a-p.s) := by
    simp [coefficients,dotProduct,Fin.sum_univ_three,fz]; ring
  have second : term 1=upperWeight d 1*(d.A-p.s)*(d.B-p.s)*(1-(p.c-p.z)^2) := by
    have eq := eval 1
    change _= _*(_ ⬝ᵥ (allLower d 1 ∘ p.slots))*_ - _ at eq
    rw [(atPole 1).1,(atPole 1).2,lower_outside d 1 0 2 (by decide),lower_outside d 1 1 2 le_rfl,
      lower_own d h 1 len,transverse.1,upper_own d h 1 len,upper_outside d 1 2 2 (by decide)] at eq
    change TerminalAngular.bilinear ((rawPole d 1).submatrix g g) _ _=_
    rw [rawPole,eq,local1,local1,←b1]
    simp [coefficients,dotProduct,Fin.sum_univ_three]
    linear_combination (upperWeight d 1*(d.A-p.s)*(d.B-p.s))*uc
  have after (i : ℕ) (lo : 1 < i) (hi : i < d.corners.length) : term i ≤ 0 := by
    let a : TerminalAngular.Vec := ![upperCol d i 0 2,upperCol d i 1 2,upperCol d i 2 2]
    let x := (nodeAt d i).atY
    let v := a 0 + p.c*a 1-p.t*a 2
    have krel := p.later_upper_columns h ua az uc lo hi
    have read (y : ℝ) : p.coefficients y ⬝ᵥ a = (y-x)*v := by
      simp [coefficients,dotProduct,Fin.sum_univ_three,v,a,x]
      unfold relation at krel
      linarith only [krel]
    have eq := eval i
    change _= _*(_ ⬝ᵥ (allLower d i ∘ p.slots))*_ - _ at eq
    rw [(atPole i).1,(atPole i).2,lower_outside d i 0 2 (by omega),lower_outside d i 1 2 (by omega),
        lower_outside d i 2 2 (by omega)] at eq
    change TerminalAngular.bilinear ((rawPole d i).submatrix g g) _ _≤0
    rw [rawPole,eq]
    change _ - upperWeight d i*(p.coefficients d.A ⬝ᵥ a)*(p.coefficients d.B ⬝ᵥ a)≤0
    rw [read,read]
    simp [dotProduct,Fin.sum_univ_three]
    change 0 ≤ upperWeight d i*((d.A-x)*v)*((d.B-x)*v)
    by_cases exc : i=d.firstPart.length+1
    · have atB : x=d.B := by simp [x,exc,node_horizon_upper,GeneralTransfer.Data.horizonUpper]
      simp [atB]
    · have wt : 0≤upperWeight d i := (Spin.ordinary_weight .left d h i hi exc).le
      have dist := outside_horizon h hi
      change 0 ≤ (d.A-x)*(d.B-x) at dist
      linarith only [mul_nonneg wt (mul_nonneg dist (sq_nonneg v))]
  have small : (∑ j ∈ range d.corners.length,term j) ≤ term 0+term 1 := by
    have count : d.corners.length=2+(d.corners.length-2) := by omega
    rw [count,sum_range_add]
    simp only [sum_range_succ,sum_range_zero,zero_add]
    apply add_le_of_nonpos_right
    exact sum_nonpos fun i hi => after _ (by omega) (by have lt := mem_range.mp hi; omega)
  rw [total,first,second,fz] at small
  linarith only [small]

end Sites
#print axioms Sites.affine_contraction
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
