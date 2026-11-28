import VacuumBlackHoles.SixRodWitness

/-! Signed six-rod data at the exceptional lens slopes (2,1,0). -/
namespace VacuumBlackHoles.SameSide.SixRodPositive
noncomputable section
open Matrix
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def point (R : Type*) [DivisionRing R] : Data R :=
  ⟨0,0,0,0,[⟨2,1/9,0,-1/18⟩,⟨1,10/189,0,-5/189⟩,⟨0,95/189,0,10/189⟩]⟩

private theorem cast_point : (point ℚ).map (Rat.castHom ℝ)=point ℝ := by
  norm_num [point,Data.map,Axis.map]

private theorem cast_entries (i j : Fin 3) : cornerEntries (point ℝ) i j =
    (cornerEntries (point ℚ) i j).map (mapPair (Rat.castHom ℝ)) := by
  rw [map_cornerEntries,cast_point]

private theorem rational_residues : cornerEntries (point ℚ) 2 2 =
    [(-15/44,-1/2),(1/2,31/3),(-5/2,1),(-44/19,95/124),(-19/12,15/38)] := by
  decide +kernel

theorem residues : cornerEntries (point ℝ) 2 2 =
    [(-15/44,-1/2),(1/2,31/3),(-5/2,1),(-44/19,95/124),(-19/12,15/38)] := by
  rw [cast_entries,rational_residues]
  norm_num [mapPair]

theorem signed : signedResidues (cornerEntries (point ℝ) 2 2) := by
  rw [residues]
  norm_num [signedResidues]

private theorem rational_gauges :
    ((cornerEntries (point ℚ) 2 0).map Prod.snd).take 4=[0,0,0,0] ∧
    ((cornerEntries (point ℚ) 2 1).map Prod.snd).take 4=[0,0,0,0] := by
  decide +kernel

theorem gauges :
    ((cornerEntries (point ℝ) 2 0).map Prod.snd).take 4=[0,0,0,0] ∧
    ((cornerEntries (point ℝ) 2 1).map Prod.snd).take 4=[0,0,0,0] := by
  have eq (j : Fin 3) : ((cornerEntries (point ℝ) 2 j).map Prod.snd).take 4 =
      (((cornerEntries (point ℚ) 2 j).map Prod.snd).take 4).map (Rat.castHom ℝ) := by
    rw [cast_entries]
    simp only [List.map_map,List.map_take]
    rfl
  rw [eq,eq,rational_gauges.1,rational_gauges.2]
  norm_num

theorem symmetric (y : ℝ) : (spectral (point ℝ) y).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> first | rfl | (
    norm_num [spectral,forwardProduct,Corner.forward,Frame.adj,Frame.block,Data.corners,junctions,
      Data.horizon,Data.right,Data.left,finiteRod,point,Data.h,core,adjCore,infinityForm,
      Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three] <;> ring)

#print axioms residues
#print axioms signed
#print axioms gauges
#print axioms symmetric
end
end VacuumBlackHoles.SameSide.SixRodPositive
