import VacuumBlackHoles.SameSidePairMatrices
import VacuumBlackHoles.SameSideTimeSign
import VacuumBlackHoles.SameSideLowerPoles

/-! Signed original lower residues and the first time skew in the five-rod
class with arbitrary inner frame. -/
namespace VacuumBlackHoles.SameSide.Pair
noncomputable section
open Matrix
open scoped Matrix

private abbrev loRod (a : FiveRod.FiniteRod) := FiveRod.lower a.lo

theorem right_squares (p : Data) (h : Signed p) (a : FiveRod.FiniteRod) :
    ∃ v : Fin 3 → ℝ, p.pole .R a.lo=(2*p.r a.rod a.lo) • poleSquare v := by
  let l := p.prefix (loRod a)
  let c := p.corner a.lo
  let r := p.suffix a.rod
  have fit : (l++[c])++r=p.prefix .R := by cases a <;> rfl
  have src : l++[c]=p.prefix a.rod := by cases a <;> rfl
  have matchRod : c.right=p.rod a.rod := by cases a <;> rfl
  have zero : c.right.lower=(0,0) := by cases a <;> rfl
  have vr : ∀ k∈r, validCorner k := by
    intro k hk
    cases a <;> simp only [r,FiveRod.FiniteRod.rod,Data.suffix,List.mem_nil_iff,List.mem_cons,or_false] at hk <;>
      rcases hk with rfl|rfl|rfl <;> exact valid_corner p h _
  have nz : poleFactors r c.atY≠0 := by
    cases a <;> simp [r,c,FiveRod.FiniteRod.rod,FiveRod.FiniteRod.lo,Data.suffix,Data.corner,
      poleFactors,FiveRod.endpoint]
    all_goals repeat' apply And.intro
    all_goals linarith [h.horizon,h.d,h.e]
  have sym : (numerator (l++[c]) r c.right c.atY).IsSymm := by
    rw [src,matchRod]
    exact num_symmetric p h a.rod c.atY
  have raw := lower_right_square l c r (p.rod .R) (by rw [matchRod];exact valid_rods p h _)
    zero vr nz sym
  obtain ⟨v,e⟩ := raw
  rw [fit,src,matchRod] at e
  change p.num .R (p.atY a.lo)=p.num a.rod (p.atY a.lo) 2 2 • poleSquare v at e
  refine ⟨v,?_⟩
  rw [Data.pole,e,smul_smul,Data.r]
  congr 1
  field_simp [other_ne p h a.lo]

theorem time_correction (p : Data) (h : Signed p) : 0≤p.j2*p.Beta := by
  let tail := [p.corner .DE,p.corner .ER]
  have hs : ∀ c∈tail, axialCorner c := by
    intro c hc
    rcases (show c=p.corner .DE ∨ c=p.corner .ER by simpa [tail] using hc) with rfl|rfl
    · exact ⟨h.frame,finite_axial _⟩
    · exact ⟨finite_axial _,swap_axial⟩
  have Yp : 0<p.Y := add_pos h.horizon h.d
  have Zp : 0<p.Z := add_pos Yp h.e
  have nz : poleFactors tail 0≠0 := by
    change (0-p.Y)*((0-p.Z)*1)≠0
    simpa using mul_ne_zero Yp.ne' Zp.ne'
  have eq := first_time_relation p.charges (p.Beta,p.leftX) (p.rod .D) tail h.frame hs
    h.horizon.ne' nz (h.symmetry 0)
  dsimp only at eq
  have ratio : leftResidue [] (p.corner .LH) (p.corner .HD::tail)=p.r .L .LH := by
    unfold leftResidue Data.r
    congr 1
    change _*( (0-p.h)*((0-p.Y)*((0-p.Z)*1))) = _*((0-p.h)*(0-p.Y)*(0-p.Z))
    ring
  change 2*p.h*leftResidue [] (p.corner .LH) (p.corner .HD::tail)*p.Beta= -p.j2 at eq
  rw [ratio] at eq
  have neg : 0< -2*p.h*p.r .L .LH := mul_pos_of_neg_of_neg (by linarith [h.horizon]) h.l
  have id : p.j2*p.Beta=(-2*p.h*p.r .L .LH)*p.Beta^2 := by
    linear_combination p.Beta*eq
  rw [id]
  exact mul_nonneg neg.le (sq_nonneg _)

theorem pressure_gt_one (p : Data) (h : Signed p) :
    1<pressure p.charges p.Beta (p.lamD+p.e) := by
  have s : 0<p.lamD+p.e := add_pos h.d h.e
  have z : 0<p.charges.h+(p.lamD+p.e) := add_pos h.horizon s
  have corr : 0≤p.charges.j2*p.Beta/((p.lamD+p.e)*(p.charges.h+(p.lamD+p.e))) :=
    div_nonneg (time_correction p h) (mul_pos s z).le
  unfold pressure
  linarith [one_div_pos.mpr s]

#print axioms right_squares
#print axioms pressure_gt_one
end
end VacuumBlackHoles.SameSide.Pair
