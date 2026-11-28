import VacuumBlackHoles.GeneralTransferMixed
import VacuumBlackHoles.GeneralTransferPartial

/-! Simple poles of mixed native row pairings are actual real Laurent
limits. A pole separated by the two native rods has zero mixed residue. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Filter
open scoped Topology Matrix

theorem corner_cont (c : K) : Continuous c.forward ∧ Continuous c.backward := by
  have frame (a : R) (b : ℝ × ℝ) :
      Continuous (fun y => a.block b (y-c.atY)) ∧ Continuous (fun y => a.adj b (y-c.atY)) := by
    have v : Continuous (fun y : ℝ => core b (y-c.atY)) := by
      apply continuous_matrix;intro i j;fin_cases i <;> fin_cases j <;> simp [core] <;>fun_prop
    have w : Continuous (fun y : ℝ => adjCore b (y-c.atY)) := by
      apply continuous_matrix;intro i j;fin_cases i <;> fin_cases j <;> simp [adjCore] <;>fun_prop
    exact ⟨(continuous_const.mul v).mul continuous_const,(continuous_const.mul w).mul continuous_const⟩
  exact ⟨(frame c.left c.left.upper).2.mul (frame c.right c.right.lower).1,
    (frame c.right c.right.lower).2.mul (frame c.left c.left.upper).1⟩

theorem raw_cont (xs : List K) : Continuous (forwardProduct xs) ∧ Continuous (backwardProduct xs) ∧
    Continuous (poleFactors xs) := by
  induction xs with
  | nil => exact ⟨continuous_const,continuous_const,continuous_const⟩
  | cons c xs ih =>
    exact ⟨(corner_cont c).1.mul ih.1,by
      change Continuous (fun y => backwardProduct (c::xs) y)
      simp only [backward_cons];exact ih.2.1.mul (corner_cont c).2,
      (continuous_id.sub continuous_const).mul ih.2.2⟩

theorem local_cont (xs : List K) (z : ℝ) (nz : poleFactors xs z≠0) :
    ContinuousAt (forward xs) z ∧ ContinuousAt (backward xs) z := by
  have cc := ((raw_cont xs).2.2.continuousAt.inv₀ nz)
  exact ⟨cc.smul (raw_cont xs).1.continuousAt,cc.smul (raw_cont xs).2.1.continuousAt⟩

theorem paired_cont {S T : ℝ → M} {z : ℝ} (hs : ContinuousAt S z) (ht : ContinuousAt T z) (J : M) :
    ContinuousAt (fun y => paired (S y) (T y) J) z :=
  (hs.mul continuousAt_const).mul ((continuous_id.matrix_transpose : Continuous (fun A : M => Aᵀ)).continuousAt.comp ht)

theorem mixed_cont (l r : List K) (a b : R) (z : ℝ) (hl : poleFactors l z≠0) (hr : poleFactors r z≠0) :
    ContinuousAt (mixed l r a b) z := paired_cont (continuousAt_const.mul (local_cont l z hl).2)
      (continuousAt_const.mul (local_cont r z hr).1) _

theorem mixed_regular_pole (l r : List K) (a b : R) (z : ℝ) (hl : poleFactors l z≠0)
    (hr : poleFactors r z≠0) :
    Tendsto (fun y : ℝ => (y-z) • mixed l r a b y) (𝓝[≠] z) (𝓝 0) := by
  have e : ContinuousAt (fun y => (y-z) • mixed l r a b y) z :=
    (continuousAt_id.sub (continuousAt_const (y:=z))).smul (mixed_cont l r a b z hl hr)
  simpa using e.continuousWithinAt.tendsto (s:={z}ᶜ)

theorem forward_step (c : K) (r : List K) (y : ℝ) : forward (c::r) y =
    (y-c.atY)⁻¹ • (c.forward y*forward r y) := by
  simp [forward,smul_smul,mul_comm]

theorem backward_step (c : K) (r : List K) (y : ℝ) : backward (c::r) y =
    (y-c.atY)⁻¹ • (backward r y*c.backward y) := by
  simp [backward,smul_smul,mul_comm]

theorem mixed_upper_pole (l near : List K) (c : K) (r : List K) (a b : R)
    (hl : poleFactors l c.atY≠0) (hn : poleFactors near c.atY≠0) (hr : poleFactors r c.atY≠0) :
    Tendsto (fun y => (y-c.atY) • mixed l (near++c::r) a b y) (𝓝[≠] c.atY)
      (𝓝 (upperMixed l near c r a b)) := by
  let F := fun y => paired (a.inv*backward l y) (b.inv*forward near y*c.forward y*forward r y) central
  have cont : ContinuousAt F c.atY := paired_cont (continuousAt_const.mul (local_cont l _ hl).2)
    (((continuousAt_const.mul (local_cont near _ hn).1).mul (corner_cont c).1.continuousAt).mul (local_cont r _ hr).1) _
  apply cont.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin (s:={c.atY}ᶜ)] with y hy
  have ne : y-c.atY≠0 := sub_ne_zero.mpr hy
  simp [F,mixed,forward_join,forward_step,paired,smul_smul,ne,Matrix.mul_assoc]

theorem mixed_lower_pole (l : List K) (c : K) (near r : List K) (a b : R)
    (hl : poleFactors l c.atY≠0) (hn : poleFactors near c.atY≠0) (hr : poleFactors r c.atY≠0) :
    Tendsto (fun y => (y-c.atY) • mixed (l++c::near) r a b y) (𝓝[≠] c.atY)
      (𝓝 (lowerMixed l c near r a b)) := by
  let F := fun y => paired (a.inv*backward near y*c.backward y*backward l y) (b.inv*forward r y) central
  have cont : ContinuousAt F c.atY := paired_cont
    (((continuousAt_const.mul (local_cont near _ hn).2).mul (corner_cont c).2.continuousAt).mul (local_cont l _ hl).2)
    (continuousAt_const.mul (local_cont r _ hr).1) _
  apply cont.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin (s:={c.atY}ᶜ)] with y hy
  have ne : y-c.atY≠0 := sub_ne_zero.mpr hy
  simp [F,mixed,backward_join,backward_step,paired,smul_smul,ne,Matrix.mul_assoc]

theorem eventually_away_poles (s : Finset ℝ) (z : ℝ) : ∀ᶠ y in 𝓝[≠] z,y∉s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have e : ∀ᶠ y in 𝓝[≠] z,y≠a := by
      by_cases eq : z=a
      · rw [←eq];exact self_mem_nhdsWithin
      · exact eventually_ne_nhdsWithin eq
    filter_upwards [ih,e] with y hi hj
    simp [hi,hj]

#print axioms mixed_regular_pole
#print axioms mixed_upper_pole
#print axioms mixed_lower_pole
end
end VacuumBlackHoles.GeneralTransfer
