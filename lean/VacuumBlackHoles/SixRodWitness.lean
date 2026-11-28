import VacuumBlackHoles.SameSideCoefficients
import VacuumBlackHoles.FiveRodCornerControls
import Mathlib.Tactic

/-! A six-rod witness in the original common-endpoint matrices. -/
namespace VacuumBlackHoles.SameSide
open Matrix
open scoped Matrix

def sixRodData (R : Type*) [DivisionRing R] : Data R :=
  ⟨0,0,0,0,[⟨0,5/67,0,-2/67⟩,⟨-1,8/67,0,8/335⟩,⟨-2,8/67,0,2/67⟩]⟩

set_option maxHeartbeats 1000000
set_option maxRecDepth 1000000

private theorem sixRod_rational_residues :
    cornerEntries (sixRodData ℚ) 2 2 =
      [(-737/1800,-1/2),(1/2,1675/546),(-9/5,2),(-25/26,8/5),(-80/21,11/40)] := by
  decide +kernel

private theorem sixRod_rational_gauges :
    ((cornerEntries (sixRodData ℚ) 2 0).map Prod.snd).take 4 = [0,0,0,0] ∧
    ((cornerEntries (sixRodData ℚ) 2 1).map Prod.snd).take 4 = [0,0,0,0] := by
  decide +kernel

local macro "expand_six" : tactic =>
  `(tactic| norm_num [spectral, forwardProduct, Corner.forward, Frame.adj, Frame.block,
    Data.corners, junctions, Data.horizon, Data.right, Data.left, finiteRod, sixRodData,
    Data.h, core, adjCore, infinityForm, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three])

private def staticBlock (t a b c d : ℝ) : Mat ℝ := !![t,0,0;0,a,b;0,c,d]

private theorem staticBlock_mul (t a b c d T A B C D : ℝ) :
    staticBlock t a b c d * staticBlock T A B C D =
      staticBlock (t*T) (a*A+b*C) (a*B+b*D) (c*A+d*C) (c*B+d*D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [staticBlock,Matrix.mul_apply,Fin.sum_univ_three]

private theorem staticBlock_transpose (t a b c d : ℝ) :
    (staticBlock t a b c d)ᵀ = staticBlock t a c b d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private noncomputable def sixFactors (y : ℝ) : List (Mat ℝ) :=
  [staticBlock (-y^2) y (8/335) 0 (-1),
   staticBlock (-1) (y-1) 0 0 (-(y-1)^2),
   staticBlock ((67*y-72)/67) ((4623*y-4834)/4489) (-2*(67*y-72)/4489)
     (-(67*y-5)/67) ((67*y-72)/67),
   staticBlock ((67*y-80)/67) ((21373*y-26056)/22445) (8*(67*y-80)/22445)
     (-(23517*y-5099)/22445) (343*(67*y-80)/22445),
   staticBlock ((67*y-88)/67) (-(22445*y^2-57620*y+36816)/22445) (-2/67)
     (-2*(22445*y^2-35175*y+4924)/22445) (-71/67)]

private theorem sixFactors_eq (y : ℝ) :
    (sixRodData ℝ).corners.map (fun c => c.forward y) = sixFactors y := by
  change [_,_,_,_,_] = [_,_,_,_,_]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals unfold staticBlock; ext i j; fin_cases i <;> fin_cases j <;> expand_six <;> ring

theorem sixRod_symmetric (y : ℝ) :
    (spectral (sixRodData ℝ) y)ᵀ = spectral (sixRodData ℝ) y := by
  simp only [spectral,forwardProduct,sixFactors_eq]
  change (staticBlock (-1) 1 0 0 (-1) * (sixFactors y).prod)ᵀ =
    staticBlock (-1) 1 0 0 (-1) * (sixFactors y).prod
  simp only [sixFactors,List.prod_cons,List.prod_nil,mul_one,staticBlock_mul,staticBlock_transpose]
  congr 1 <;> ring

private theorem sixRod_cast : (sixRodData ℚ).map (Rat.castHom ℝ) = sixRodData ℝ := by
  norm_num [sixRodData,Data.map,Axis.map]

private theorem sixRod_real_entries (i j : Fin 3) : cornerEntries (sixRodData ℝ) i j =
    (cornerEntries (sixRodData ℚ) i j).map (mapPair (Rat.castHom ℝ)) := by
  rw [map_cornerEntries,sixRod_cast]

theorem sixRod_residues :
    cornerEntries (sixRodData ℝ) 2 2 =
      [(-737/1800,-1/2),(1/2,1675/546),(-9/5,2),(-25/26,8/5),(-80/21,11/40)] := by
  rw [sixRod_real_entries,sixRod_rational_residues]
  norm_num [mapPair]

theorem sixRod_gauges :
    ((cornerEntries (sixRodData ℝ) 2 0).map Prod.snd).take 4 = [0,0,0,0] ∧
    ((cornerEntries (sixRodData ℝ) 2 1).map Prod.snd).take 4 = [0,0,0,0] := by
  have transport (j : Fin 3) : ((cornerEntries (sixRodData ℝ) 2 j).map Prod.snd).take 4 =
      (((cornerEntries (sixRodData ℚ) 2 j).map Prod.snd).take 4).map (Rat.castHom ℝ) := by
    rw [sixRod_real_entries]
    simp only [List.map_map,List.map_take]
    rfl
  rw [transport,transport,sixRod_rational_gauges.1,sixRod_rational_gauges.2]
  norm_num

/-- The first endpoint has two negative residues, the next has two positive
residues, and each subsequent corner has a negative and a positive residue. -/
def signedResidues : List (ℝ × ℝ) → Prop
  | l::h::rest => l.1<0 ∧ l.2<0 ∧ 0<h.1 ∧ 0<h.2 ∧
      ∀ ax ∈ rest, ax.1<0 ∧ 0<ax.2
  | _ => False

def cornerProduct (a : ℝ × ℝ) : ℝ := (-2*a.1)*(2*a.2)

theorem sixRod_signed :
    0 < (sixRodData ℝ).h ∧ (∀ ax ∈ (sixRodData ℝ).axes, 0 < ax.length) ∧
    signedResidues (cornerEntries (sixRodData ℝ) 2 2) := by
  rw [sixRod_residues]
  norm_num [sixRodData,Data.h,signedResidues]

theorem sixRod_products :
    ((cornerEntries (sixRodData ℝ) 2 2).drop 2).map cornerProduct = [72/5,80/13,88/21] := by
  rw [sixRod_residues]
  norm_num [cornerProduct]

def ringData (R : Type*) [DivisionRing R] : Data R :=
  ⟨8/7,0,1/2,0,[⟨0,9/7,0,0⟩]⟩

private theorem ring_cast : (ringData ℚ).map (Rat.castHom ℝ) = ringData ℝ := by
  norm_num [ringData,Data.map,Axis.map]

theorem ring_residues :
    cornerEntries (ringData ℝ) 2 2 = [(-1/8,-3/8),(1/2,1/6),(-2/3,2/3)] := by
  have raw : cornerEntries (ringData ℚ) 2 2 = [(-1/8,-3/8),(1/2,1/6),(-2/3,2/3)] := by
    decide +kernel
  rw [←ring_cast,←map_cornerEntries,raw]
  norm_num [mapPair]

/-- The winding-zero balanced ring is represented by the same endpoint
matrix construction. Its two surviving axis residues cancel exactly. -/
theorem balanced_ring_control :
    signedResidues (cornerEntries (ringData ℝ) 2 2) ∧
    ((cornerEntries (ringData ℝ) 2 2).drop 2).map cornerProduct = [16/9] ∧
    ((cornerEntries (ringData ℝ) 2 2).drop 2).map (fun r => r.1+r.2) = [0] ∧
    balance 0 balancedRing = 0 := by
  rw [ring_residues]
  refine ⟨?_,?_,?_,balancedRing_spec.2⟩ <;> norm_num [signedResidues,cornerProduct]

#print axioms sixRod_residues
#print axioms sixRod_gauges
#print axioms sixRod_signed
#print axioms sixRod_symmetric
#print axioms sixRod_products
#print axioms balanced_ring_control
end VacuumBlackHoles.SameSide
