import VacuumBlackHoles.FiveRodOuterPoles
import VacuumBlackHoles.FiveRodSpectral

/-! Recovering a symmetric spectral matrix from the six independent pole equations. -/
namespace VacuumBlackHoles.FiveRod.Extremal
noncomputable section
open Matrix
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def vecOuter (u v : Fin 3 → ℝ) : Mat := fun i j => u i*v j

def polePivot (n : ℝ) (p : Data) (i : Corner) (k : Fin 3) :=
  spectralNumerator n p (endpoint p i) k k

private def rankOne (M : Mat) : Prop := ∃ u v, M = vecOuter u v

private theorem rank_left (M : Mat) {N : Mat} (h : rankOne N) : rankOne (M*N) := by
  obtain ⟨u,v,rfl⟩ := h
  refine ⟨M *ᵥ u,v,?_⟩
  ext i j
  simp [vecOuter,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

private theorem rank_right {M : Mat} (h : rankOne M) (N : Mat) : rankOne (M*N) := by
  obtain ⟨u,v,rfl⟩ := h
  refine ⟨u,fun j => ∑ k, v k*N k j,?_⟩
  ext i j
  simp [vecOuter,Matrix.mul_apply,Fin.sum_univ_three]
  ring

private theorem rank_cleared (n : ℝ) (p : Data) (i : Corner) :
    rankOne (cleared n p i (endpoint p i) false) := by
  rw [← poleFactor_eq]
  unfold poleFactor
  dsimp only [Bool.false_eq_true,↓reduceIte]
  apply rank_right
  apply rank_right
  apply rank_left
  refine ⟨![(leftPotential p i).1,(leftPotential p i).2,1],![0,0,1],?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [vecOuter]

private theorem spectral_rank (n : ℝ) (p : Data) (i : Corner) :
    rankOne (spectralNumerator n p (endpoint p i)) := by
  unfold spectralNumerator
  apply rank_left
  cases i with
  | LH => exact rank_right (rank_right (rank_right (rank_cleared n p .LH) _) _) _
  | HD => exact rank_right (rank_right (rank_left _ (rank_cleared n p .HD)) _) _
  | DE => exact rank_right (rank_left _ (rank_cleared n p .DE)) _
  | ER => exact rank_left _ (rank_cleared n p .ER)

private theorem pivot_symmetry {M : Mat} (rk : rankOne M) (k : Fin 3) (hk : M k k≠0)
    (entries : ∀ i, M i k=M k i) : M.IsSymm := by
  have minors (i j : Fin 3) : M i j*M k k = M i k*M k j := by
    obtain ⟨u,v,rfl⟩ := rk
    unfold vecOuter
    ring
  ext i j
  change M j i=M i j
  apply mul_right_cancel₀ hk
  rw [minors, minors, entries j, entries i]
  ring

/-- At a pole with nonzero chosen diagonal, symmetry of its indexed row and column
suffices, by the rank-one factor in the original transfer product. -/
theorem pole_symmetry {n : ℝ} {p : Data} (i : Corner) (k : Fin 3)
    (hk : polePivot n p i k≠0)
    (hcol : ∀ a, spectralNumerator n p (endpoint p i) a k=
      spectralNumerator n p (endpoint p i) k a) : (spectralNumerator n p (endpoint p i)).IsSymm :=
  pivot_symmetry (spectral_rank n p i) k hk hcol

def residueZero (n : ℝ) (p : Data) (i : Corner) (a b : Fin 3) :=
  spectralNumerator n p (endpoint p i) a b=spectralNumerator n p (endpoint p i) b a

theorem residueZero_of_skew {n : ℝ} {p : Data} (hh : 0<p.h) (hd : 0<p.lamD) (he : 0<p.e)
    {i : Corner} {a b : Fin 3} (h : skew n p i a b=0) : residueZero n p i a b := by
  change (_-_) / other p i (endpoint p i)=0 at h
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (other_ne p hh hd he i))

/-- All six lower gauge entries of the finite rods vanish on the signed-length
symmetric original spectral system. -/
theorem lower_gauges {n : ℝ} {p : Data} (hh : 0<p.h) (hd : 0<p.lamD) (he : 0<p.e)
    (hs : SymmetricData n p) (r : FiniteRod) :
    gaugeEntry n p r.lo 0=0 ∧ gaugeEntry n p r.lo 1=0 := by
  have h := OuterGram.finite_lower_projector n p r hh hd he hs
  have h0 := congrFun (congrFun h 2) 0
  have h1 := congrFun (congrFun h 2) 1
  have hr : upper r.lo = r.rod := by cases r <;> rfl
  simp only [gaugeEntry,hr]
  simpa [OuterGram.doubledResidue,OuterGram.axialProjector] using And.intro h0 h1

#print axioms pole_symmetry
#print axioms lower_gauges
end
end VacuumBlackHoles.FiveRod.Extremal
