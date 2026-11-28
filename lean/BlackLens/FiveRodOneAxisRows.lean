import BlackLens.FiveRodOneOuterMinor

/-! Polynomial pairings of the D,E,R axial rows at winding one. -/
namespace BlackLens.FiveRod.OneAxes
noncomputable section
open Matrix CornerSpatial OuterGram
open scoped Matrix

def eta (p : Data) (y : ℝ) := y - Y p
def zeta (p : Data) (y : ℝ) := eta p y - p.g1

def horizonRow (p : Data) (y : ℝ) (j : Fin 3) :=
  finiteNum 1 p .H true y 1 j + finiteNum 1 p .H true y 2 j

def timeColumn (p : Data) (y : ℝ) (w : Fin 3 → ℝ) :=
  (leftPotential p .LH).1 * w 0+
    ((leftPotential p .LH).2-(rightPotential 1 p .ER).2)*w 1+y*w 2

def axesNum (p : Data) (y : ℝ) : Mat :=
  let V := gramNum 1 p y
  let w := horizonRow p y
  let b := timeColumn p y w
  let rr := delta p y
  let dd := eta p y
  !![rr^2*w 1-zeta p y*b, -dd*b, rr*dd*w 1;
    -dd*b, V 2 2, V 2 1;
    rr*dd*w 1, V 2 1, V 1 1]

def fromOuter (p : Data) (y : ℝ) : Mat :=
  !![0,delta p y/eta p y,zeta p y/eta p y;0,0,1;0,1,0]

def axesPole (p : Data) (i : Corner) : Mat :=
  (other p i (endpoint p i))⁻¹ • axesNum p (endpoint p i)

def axisKernel (p : Data) (y : ℝ) : Fin 3 → ℝ := ![eta p y,-zeta p y,-delta p y]

private def outerD (p : Data) (y : ℝ) (H : Mat) :=
  -(basisInv 1 p .D * adj 1 p .D (0,0) (y-endpoint p .HD) * H *
    leftBlock 1 p y * FourRod.infinityMatrix * (rightBlock 1 p y)ᵀ *
    (finiteNum 1 p .E false y)ᵀ * (adj 1 p .D (leftPotential p .DE) (y-endpoint p .DE))ᵀ *
    (basisInv 1 p .D)ᵀ)

private theorem forward_E (p : Data) (y : ℝ) :
    block 1 p .E (0,0) (y-endpoint p .DE) * adj 1 p .E (leftPotential p .ER)
      (delta p y) = finiteNum 1 p .E false y := by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [finiteNum,signedJump,jump_formula,poleAt,FiniteRod.hi,FiniteRod.rod,
      FiniteRod.length,leftPotential,endpoint,adj,block,basis,basisInv,winding,frame,
      FourRod.basis,FourRod.basisInv,FourRod.block,FourRod.adjBlock,FourRod.core,FourRod.adjCore,delta]
  all_goals ring

private theorem grouped_D (p : Data) (y : ℝ) :
    numerator 1 p .D y = outerD p y (finiteNum 1 p .H true y) := by
  simp only [outerD,←forward_E,←pair_reverse,numerator,adapt,product,cleared,
    lower,upper,leftBlock,rightBlock,FiniteRod.lo,FiniteRod.hi,FiniteRod.rod,rightPotential,
    delta,Bool.false_eq_true,↓reduceIte,Matrix.transpose_mul,Matrix.mul_neg,Matrix.neg_mul,
    Matrix.mul_assoc]

local macro "frames" : tactic =>
  `(tactic| (simp [outerD,outerE,outerDiagonal,onOuterAxis,leftBlock,rightBlock,basisInv,
    adj,block,basis,frame,winding,FourRod.basis,FourRod.basisInv,FourRod.block,FourRod.adjBlock,
    FourRod.core,FourRod.adjCore,FourRod.infinityMatrix,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,
    Fin.sum_univ_three,finiteNum,signedJump,jump_formula,poleAt,FiniteRod.lo,FiniteRod.hi,FiniteRod.rod,
    FiniteRod.length,leftPotential,rightPotential,rightTime,endpoint,delta,eta,zeta,Y,timeColumn]))

theorem physical_DD (p : Data) (y : ℝ) :
    axesNum p y 0 0 = numerator 1 p .D y 2 2 := by
  rw [grouped_D]
  unfold axesNum horizonRow
  generalize finiteNum 1 p .H true y = H
  frames
  ring

private theorem entry_E12 (p : Data) (y : ℝ) :
    numerator 1 p .E y 1 2 = eta p y*timeColumn p y (shortProduct 1 p y 1) := by
  rw [grouped_E]
  generalize shortProduct 1 p y = T
  frames
  ring

private theorem Tsum (p : Data) (y : ℝ) (j : Fin 3) :
    shortProduct 1 p y 1 j + shortProduct 1 p y 2 j = eta p y*horizonRow p y j := by
  unfold shortProduct horizonRow
  generalize finiteNum 1 p .H true y = H
  frames
  ring

private theorem Vrow (p : Data) (y : ℝ) :
    groupedProduct 1 p true y 1 1 =
      eta p y * shortProduct 1 p y 1 1 + p.g1 * shortProduct 1 p y 2 1 := by
  change ((finiteNum 1 p .E true y * finiteNum 1 p .D true y)*finiteNum 1 p .H true y) 1 1=_
  rw [Matrix.mul_assoc]
  change (finiteNum 1 p .E true y * shortProduct 1 p y) 1 1=_
  generalize shortProduct 1 p y = T
  frames

private theorem spatial_entries (p : Data) (y : ℝ) :
    gramNum 1 p y 1 1 = groupedProduct 1 p true y 1 1 ∧
    gramNum 1 p y 1 2 = delta p y*shortProduct 1 p y 2 1 ∧
    gramNum 1 p y 2 1 = delta p y*shortProduct 1 p y 2 1 ∧
    gramNum 1 p y 2 2 = -timeColumn p y (shortProduct 1 p y 2) := by
  simp [gramNum,regularGram,Matrix.diagonal_mul,onOuterAxis,outerDiagonal,timeColumn]
  ring

private theorem kernel_relations (p : Data) (y : ℝ) (hs : (numerator 1 p .E y).IsSymm) :
    let N := axesNum p y
    let z := delta p y
    let b := zeta p y
    let t := eta p y
    z*N 2 2+b*N 1 2=t*N 0 2 ∧ z*N 1 2+b*N 1 1=t*N 0 1 ∧
      z*N 0 2+b*N 0 1=t*N 0 0 := by
  obtain ⟨rr,_,er,ee⟩ := spatial_entries p y
  have tmp : timeColumn p y (shortProduct 1 p y 1) + timeColumn p y (shortProduct 1 p y 2) =
      eta p y*timeColumn p y (horizonRow p y) := by
    unfold timeColumn
    linear_combination (leftPotential p .LH).1*Tsum p y 0 +
      ((leftPotential p .LH).2-(rightPotential 1 p .ER).2)*Tsum p y 1+y*Tsum p y 2
  have m1 := entry_E12 p y
  have m2 := (e_mixed_entries 1 p y).2
  have es : numerator 1 p .E y 1 2 = numerator 1 p .E y 2 1 := congrFun (congrFun hs.eq 2) 1
  rw [m1,m2] at es
  have sm : outerDiagonal 1 p y (shortProduct 1 p y) = -timeColumn p y (shortProduct 1 p y 2) := by
    simp [outerDiagonal,onOuterAxis,timeColumn];ring
  rw [sm] at es
  simp [onOuterAxis] at es
  dsimp only [axesNum]
  constructor
  · simp [rr,er,Vrow,zeta]
    linear_combination delta p y*eta p y*Tsum p y 1
  constructor
  · simp [er,ee,zeta]
    linear_combination es-eta p y*tmp
  · simp;ring

private theorem congruence_formula (z b t : ℝ) (g11 g12 g22 x11 x12 x13 : ℝ) (ht : t≠0)
    (a : z*g11+b*g12=t*x13) (c : z*g12+b*g22=t*x12) (d : z*x13+b*x12=t*x11) :
    let B : Mat := !![0,z/t,b/t;0,0,1;0,1,0]
    ∀ M : Mat, M 1 1=g11 → M 1 2=g12 → M 2 1=g12 → M 2 2=g22 →
    (!![x11,x12,x13;x12,g22,g12;x13,g12,g11] : Mat) = B*M*Bᵀ := by
  intro B M h1 h2 h3 h4
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three,h1,h2,h3,h4] <;>
    field_simp [ht]
  all_goals first
    | solve | linear_combination -t*d-z*a-b*c
    | solve | linear_combination -a
    | solve | linear_combination -c

theorem axes_congruence (p : Data) (y : ℝ) (ht : eta p y ≠ 0) (hs : (numerator 1 p .E y).IsSymm) :
    axesNum p y=fromOuter p y*gramNum 1 p y*(fromOuter p y)ᵀ := by
  obtain ⟨a,c,d⟩ := kernel_relations p y hs
  have s := (spatial_entries p y).2
  exact congruence_formula (delta p y) (zeta p y) (eta p y) _ _ _ _ _ _ ht a c d
    (gramNum 1 p y) rfl (s.1.trans s.2.1.symm) rfl rfl

private theorem physical_pole_DD (p : Data) (i : Corner) :
    axesPole p i 0 0 = 2*entry 1 p .D i 2 2 := by
  simp [axesPole,physical_DD,entry,div_eq_mul_inv];ring

theorem axes_inner (p : Data) (h : SignedCorners 1 p) :
    axesPole p .DE =
      (2*residue 1 p .D .DE) • outerSquare ![1,0,0]+
      (2*residue 1 p .E .DE) • outerSquare ![0,1,-zJump p] := by
  have e := lower_E_gram 1 p h
  have hDD := physical_pole_DD p .DE
  have cv (i j : Fin 3) := congrFun (congrFun e i) j
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [outerSquare,residue] using hDD
  all_goals first
    | solve | simp [axesPole,axesNum,eta,endpoint,Y,outerSquare]
    | solve | simpa [axesPole,gramPole,axesNum,outerSquare] using cv 2 2
    | solve | simpa [axesPole,gramPole,axesNum,outerSquare] using cv 2 1
    | solve | simpa [axesPole,gramPole,axesNum,outerSquare] using cv 1 1

theorem axes_outer (p : Data) (h : SignedCorners 1 p) :
    axesPole p .ER =
      (2*residue 1 p .E .ER) • outerSquare ![1-zJump p,1,0]+
      (2*residue 1 p .R .ER) • outerSquare ![0,0,1] := by
  let z := endpoint p .ER
  have etaZ : eta p z = p.e := by simp [eta,z,endpoint,Y]
  have b : fromOuter p z = !![0,0,1-zJump p;0,0,1;0,1,0] := by
    simp [fromOuter,zeta,zJump,delta,z,eta,endpoint,Y]
    field_simp [h.outer.ne']
  have c := axes_congruence p z (etaZ.trans_ne h.outer.ne')
    (cornerNumerator_symmetric 1 p .E .ER h.horizon h.inner h.outer h.symmetry)
  change (other p .ER z)⁻¹ • axesNum p z = _
  rw [c,←Matrix.smul_mul,←Matrix.mul_smul]
  change fromOuter p z*gramPole 1 p .ER*(fromOuter p z)ᵀ=_
  rw [pole_at_right,b]
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [outerSquare] <;> ring

/-- The earlier two residues have the signed transported columns and the
endpoint-dependent linear relation between their three axial components. -/
theorem earlier_column (p : Data) (h : SignedCorners 1 p) (a : FiniteRod) (hne : a.lo ≠ .DE) :
    ∃ v : Fin 3 → ℝ, axesPole p a.lo = (2*residue 1 p a.rod a.lo) • outerSquare v ∧
      dotProduct (axisKernel p (endpoint p a.lo)) v=0 := by
  let y := endpoint p a.lo
  have hy : eta p y ≠ 0 := endpoint_distinct p h.horizon h.inner h.outer a.lo .DE hne
  have s := axes_congruence p y hy (cornerNumerator_symmetric 1 p .E a.lo
    h.horizon h.inner h.outer h.symmetry)
  obtain ⟨v,hv⟩ := gram_pole_square 1 p h a
  refine ⟨fromOuter p y *ᵥ v, ?_, ?_⟩
  · change (other p a.lo y)⁻¹ • axesNum p y=_
    rw [s,←Matrix.smul_mul,←Matrix.mul_smul]
    change fromOuter p y*gramPole 1 p a.lo*(fromOuter p y)ᵀ=_
    rw [hv,Matrix.mul_smul,Matrix.smul_mul,square_congruence]
  · simp [axisKernel,fromOuter,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    field_simp [hy];ring

#print axioms physical_DD
#print axioms axes_inner
#print axioms axes_outer
#print axioms earlier_column
end
end BlackLens.FiveRod.OneAxes
