import VacuumBlackHoles.GeneralTransferDual
import VacuumBlackHoles.PublishedGeometricInputs
import Mathlib.Tactic.NoncommRing

/-! At a real spectral ordinate in the interior of a rod, divide the final row of
each BZ frame by ε and the final row and column of the metric by ε. Limits of
these three matrices, together with the conserved raw pairing, determine the
repository's mixed product. The characteristic estimates giving these limits
and the normalization of the pairing at infinity are geometric hypotheses. -/
namespace VacuumBlackHoles.GeneralTransfer.RealRodPairing
noncomputable section
open Matrix SameSide Filter
open scoped Matrix Topology

abbrev Block := Matrix (Fin 2) (Fin 2) ℝ
abbrev Column := Fin 2 → ℝ

/-- In the adapted basis this multiplies only the final coordinate by s. -/
def scale (s : ℝ) : M := Matrix.diagonal ![1,1,s]

def scaledFrame (ε : ℝ) (U : M) := scale ε⁻¹ * U
def scaledGram (ε : ℝ) (g : M) := scale ε⁻¹ * g * scale ε⁻¹
def pairing (g U V : M) : M := Vᵀ * g⁻¹ * U

/-- The inverse metric in the raw pairing can be singular in the limit. For
every nonzero ε the scaled and raw pairings agree exactly. -/
theorem pairing_scale (ε : ℝ) (nonzero : ε ≠ 0) (g U V : M) :
    pairing (scaledGram ε g) (scaledFrame ε U) (scaledFrame ε V) = pairing g U V := by
  let D := scale ε⁻¹
  have dt : Dᵀ = D := Matrix.diagonal_transpose _
  have unit : IsUnit D.det := by
    simp [D,scale,Matrix.det_diagonal,Fin.prod_univ_three,nonzero]
  change (D*V)ᵀ * (D*g*D)⁻¹ * (D*U) = Vᵀ * g⁻¹ * U
  rw [Matrix.transpose_mul,dt,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  calc
    _ = Vᵀ * (D*D⁻¹) * g⁻¹ * (D⁻¹*D) * U := by noncomm_ring
    _ = _ := by rw [Matrix.mul_nonsing_inv D unit,Matrix.nonsing_inv_mul D unit]; simp

/-- Limit of the scaled Gram on ε > 0, with the noncollapsing 2×2 block H. -/
def gramLimit (H : Block) : M :=
  !![H 0 0,H 0 1,0; H 1 0,H 1 1,0; 0,0,-1/H.det]

/-- The divided last row on the two real sheets has opposite signs. -/
def sheet (s : ℝ) (b : Column) : M := !![-1,0,b 0; 0,-1,b 1; 0,0,s]

theorem gramLimit_det (H : Block) (nonzero : H.det ≠ 0) : (gramLimit H).det = -1 := by
  simp only [Matrix.det_fin_two] at nonzero
  simp [gramLimit,Matrix.det_fin_three,Matrix.det_fin_two]
  field_simp [nonzero]
  ring

private theorem positive_inverse (b : Column) : sheet 1 b * sheet 1 b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sheet,Matrix.mul_apply,Fin.sum_univ_three]

private theorem negative_inverse (b : Column) : sheet (-1) (-b) * sheet (-1) b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sheet,Matrix.mul_apply,Fin.sum_univ_three]

private theorem metric_of_pairing (G U V : M) (unit : IsUnit G.det)
    (constant : pairing G U V = infinityForm) : U * infinityForm * Vᵀ = G := by
  have c : (infinityForm : M) * infinityForm = 1 := by simpa only [central,neg_mul_neg] using central_square
  have e : Vᵀ * (G⁻¹ * U * infinityForm) = 1 := by
    calc
      _ = pairing G U V * infinityForm := by unfold pairing; noncomm_ring
      _ = 1 := by rw [constant,c]
  have rev := mul_eq_one_comm.mp e
  calc
    U * infinityForm * Vᵀ = (G*G⁻¹) * (U * infinityForm * Vᵀ) := by rw [Matrix.mul_nonsing_inv G unit,Matrix.one_mul]
    _ = G * ((G⁻¹*U*infinityForm)*Vᵀ) := by noncomm_ring
    _ = G := by rw [rev,Matrix.mul_one]

/-- The signed matrix predicted by the scaled rod limit in the native frame. -/
def nativeLimit (H : Block) (b : Column) : M :=
  -(sheet 1 b * gramLimit H * (sheet (-1) (-b))ᵀ)

private theorem solve_frames (H : Block) (b : Column) (S T : M) (nonzero : H.det ≠ 0)
    (constant : pairing (gramLimit H) (sheet 1 b * S) (sheet (-1) b * T) = infinityForm) :
    paired S T central = nativeLimit H b := by
  have g := metric_of_pairing _ _ _ (by simp [gramLimit_det H nonzero]) constant
  have neg := congrArg Matrix.transpose (negative_inverse b)
  rw [Matrix.transpose_mul,Matrix.transpose_one] at neg
  rw [Matrix.transpose_mul] at g
  change S * (-infinityForm) * Tᵀ = -(sheet 1 b * gramLimit H * (sheet (-1) (-b))ᵀ)
  rw [← g]
  calc
    _ = -((sheet 1 b * sheet 1 b) * (S * infinityForm * Tᵀ) *
      ((sheet (-1) b)ᵀ * (sheet (-1) (-b))ᵀ)) := by
        rw [positive_inverse b,neg,Matrix.one_mul,Matrix.mul_one]
        noncomm_ring
    _ = _ := by noncomm_ring

/-- The normalized metric and the divided-row limits required at this spectral
ordinate. The polynomial argument y equals twice the mass-normalized ordinate. -/
structure ScaledLimits (g U V : ℝ → M) (H : Block) (b : Column)
    (l r : List K) (a : R) (y : ℝ) : Prop where
  metric : Tendsto (fun ε => scaledGram ε (g ε)) (𝓝[>] (0 : ℝ)) (𝓝 (gramLimit H))
  positive : Tendsto (fun ε => scaledFrame ε (U ε)) (𝓝[>] (0 : ℝ))
    (𝓝 (sheet 1 b * (a.inv * backward l y)))
  negative : Tendsto (fun ε => scaledFrame ε (V ε)) (𝓝[>] (0 : ℝ))
    (𝓝 (sheet (-1) b * (a.inv * forward r y)))

/-- The full native matrix follows from the scaled limits and the conserved raw
bilinear pairing on a punctured positive neighborhood. -/
theorem mixed_limit (g U V : ℝ → M) (H : Block) (b : Column) (l r : List K) (a : R) (y : ℝ)
    (nonzero : H.det ≠ 0) (limits : ScaledLimits g U V H b l r a y)
    (constant : ∀ᶠ ε in 𝓝[>] (0 : ℝ), pairing (g ε) (U ε) (V ε) = infinityForm) :
    mixed l r a a y = nativeLimit H b := by
  apply solve_frames H b _ _ nonzero
  have cinv : ContinuousAt (Inv.inv : M → M) (gramLimit H) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by rw [gramLimit_det H nonzero]; norm_num)
  have trans : Continuous (fun A : M => Aᵀ) := continuous_id.matrix_transpose
  have lim := ((trans.continuousAt.tendsto.comp limits.negative).mul
      (cinv.tendsto.comp limits.metric)).mul limits.positive
  apply tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),constant] with ε pos eq
  exact (pairing_scale ε (ne_of_gt pos) _ _ _).trans eq

theorem native_bottom (H : Block) (b : Column) : nativeLimit H b 2 2 = -1/H.det := by
  simp [nativeLimit,gramLimit,sheet,Matrix.vecMul,dotProduct,Fin.sum_univ_three]

theorem native_column (H : Block) (b : Column) (i : Fin 2) :
    nativeLimit H b i.castSucc 2 = -b i/H.det ∧ nativeLimit H b 2 i.castSucc = -b i/H.det := by
  fin_cases i <;> simp [nativeLimit,gramLimit,sheet,Matrix.vecMul,dotProduct,Fin.sum_univ_three,div_eq_mul_inv,mul_comm]

theorem native_block (H : Block) (b : Column) (i j : Fin 2) :
    nativeLimit H b i.castSucc j.castSucc = -H i j - b i * b j / H.det := by
  fin_cases i <;> fin_cases j <;>
    simp [nativeLimit,gramLimit,sheet,Matrix.vecMul,dotProduct,Fin.sum_univ_three,div_eq_mul_inv,mul_comm] <;> ring

/-- The Schur components and signed reciprocal with the exact signs and entries of
`PublishedGeometry.RodEnd`. No native symmetry or nonzero bottom entry is assumed. -/
theorem rod_identities (g U V : ℝ → M) (H : Block) (b : Column) (l r : List K) (a : R) (y : ℝ)
    (nonzero : H.det ≠ 0) (limits : ScaledLimits g U V H b l r a y)
    (constant : ∀ᶠ ε in 𝓝[>] (0 : ℝ), pairing (g ε) (U ε) (V ε) = infinityForm) :
    (∀ μ ν : Fin 2, H μ ν = -mixed l r a a y μ.castSucc ν.castSucc +
      mixed l r a a y μ.castSucc 2 * mixed l r a a y 2 ν.castSucc / mixed l r a a y 2 2) ∧
    H.det = -1 / mixed l r a a y 2 2 := by
  rw [mixed_limit g U V H b l r a y nonzero limits constant]
  constructor
  · intro μ ν
    rw [native_block,(native_column H b μ).1,(native_column H b ν).2,native_bottom]
    field_simp [nonzero]
    ring
  · rw [native_bottom]
    field_simp [nonzero]

/-- Builds the geometric endpoint interface on a whole open rod. The metric
signature, endpoint continuity and rank drop enter as geometric inputs. The
two matrix identities come from the positive-filter pairing calculation. -/
theorem rodEnd_of_scaled_limits (G : ℝ → Block) (l r : List K) (a : R)
    (x : ℝ) (interior : Set ℝ) (F : Filter ℝ) (isHorizon : Prop)
    (zero : (G x).det = 0) (continuous : Tendsto (fun y => (G y).det) F (𝓝 (G x).det))
    (axis : ¬isHorizon → ∀ y ∈ interior, (G y).det < 0)
    (horizon : isHorizon → ∀ y ∈ interior, 0 < (G y).det)
    (frames : ∀ y ∈ interior, ∃ (g U V : ℝ → M) (b : Column),
      ScaledLimits g U V (G y) b l r a y ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), pairing (g ε) (U ε) (V ε) = infinityForm) :
    PublishedGeometry.RodEnd G (mixed l r a a) x interior F isHorizon := by
  have identities (y : ℝ) (hy : y ∈ interior) :
      (∀ μ ν : Fin 2, G y μ ν = -mixed l r a a y μ.castSucc ν.castSucc +
        mixed l r a a y μ.castSucc 2 * mixed l r a a y 2 ν.castSucc / mixed l r a a y 2 2) ∧
      (G y).det = -1 / mixed l r a a y 2 2 := by
    obtain ⟨g,U,V,b,limits,constant⟩ := frames y hy
    have nonzero : (G y).det ≠ 0 := by
      by_cases h : isHorizon
      · exact (horizon h y hy).ne'
      · exact (axis h y hy).ne
    exact rod_identities g U V (G y) b l r a y nonzero limits constant
  exact ⟨fun y hy => (identities y hy).1,zero,continuous,fun y hy => (identities y hy).2,axis,horizon⟩

def horizonControl : Block := !![2,0;0,2]

/-- Tangherlini at the center of the horizon, and on the open exterior axis at
k = 2 in the Weyl normalization with endpoints -1 and +1. -/
theorem tangherlini_control :
    nativeLimit horizonControl 0 = !![-2,0,0;0,-2,0;0,0,-1/4] ∧
    nativeLimit !![-1/3,0;0,6] 0 2 2 = 1/2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [nativeLimit,gramLimit,sheet,horizonControl,Matrix.det_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
  · rw [native_bottom]
    norm_num [Matrix.det_fin_two]

/-- A Lorentzian block with an off-diagonal entry and nonzero adapted potentials
tests both mixed column entries as well as the reciprocal. -/
theorem nondiagonal_control :
    let H : Block := !![-1,1;1,2]
    let b : Column := ![2,-1]
    nativeLimit H b 0 2 = 2/3 ∧ nativeLimit H b 1 2 = -1/3 ∧ nativeLimit H b 2 2 = 1/3 := by
  dsimp only
  norm_num [nativeLimit,gramLimit,sheet,Matrix.det_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_three]

/-- With the positive sign on both divided sheets, these explicit invertible
factors still give the conserved pairing, but return the opposite bottom entry
for the Tangherlini horizon control. -/
theorem wrong_sheet_control :
    let T : M := !![-2,0,0;0,2,0;0,0,1/4]
    pairing (gramLimit horizonControl) (sheet 1 0) (sheet 1 0 * T) = infinityForm ∧
    paired 1 T central 2 2 = 1/4 ∧ paired 1 T central 2 2 ≠ nativeLimit horizonControl 0 2 2 := by
  dsimp only
  have inv : (gramLimit horizonControl)⁻¹ = !![1/2,0,0;0,1/2,0;0,0,-4] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [gramLimit,horizonControl,Matrix.det_fin_two,
      Matrix.mul_apply,Fin.sum_univ_three]
  constructor
  · unfold pairing
    rw [inv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sheet,infinityForm,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
  · rw [native_bottom]
    norm_num [paired,central,infinityForm,horizonControl,Matrix.det_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_three]

#print axioms rodEnd_of_scaled_limits
#print axioms wrong_sheet_control

#print axioms pairing_scale
#print axioms mixed_limit
#print axioms rod_identities
end
end VacuumBlackHoles.GeneralTransfer.RealRodPairing
