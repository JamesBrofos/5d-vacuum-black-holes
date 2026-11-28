import VacuumBlackHoles.GeneralTransferMixed
import Mathlib.Analysis.Polynomial.Basic

/-! Exact forward and reverse collection of an arbitrary prefix or suffix.
Every finite factor tends to the identity at infinity, in arbitrary frames. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Filter
open scoped Matrix Topology

def upperFactor (z : ℝ) (a : R) (y : ℝ) :=
  (y-(z+a.length))⁻¹ • (a.block a.lower (y-z)*a.adj a.upper (y-(z+a.length)))
def lowerFactor (z : ℝ) (a : R) (y : ℝ) :=
  (y-z)⁻¹ • (a.block a.upper (y-(z+a.length))*a.adj a.lower (y-z))
def collectedF (z : ℝ) : List R → ℝ → M
  | [],_ => 1
  | a::xs,y => upperFactor z a y*collectedF (z+a.length) xs y
def collectedB (z : ℝ) : List R → ℝ → M
  | [],_ => 1
  | a::xs,y => collectedB (z+a.length) xs y*lowerFactor z a y

theorem forward_collected (z : ℝ) (a : R) (xs : List R) (terminal : R) (y : ℝ) :
    forward (junctions z a (xs++[terminal])) y =
    ((y-z)⁻¹ • a.adj a.upper (y-z))*collectedF z xs y*
      terminal.block terminal.lower (y-Chain.lastY z xs) := by
  induction xs generalizing z a with
  | nil => simp [forward,junctions,Corner.forward,collectedF,Chain.lastY]
  | cons b xs ih =>
    change forward (_::junctions (z+b.length) b (xs++[terminal])) y=_
    rw [show ∀ (c:K) (cs:List K),forward (c::cs) y=(y-c.atY)⁻¹ • (c.forward y*forward cs y) from
      fun c cs => by simp [forward,smul_smul,mul_comm],ih]
    simp [collectedF,upperFactor,Corner.forward,Chain.lastY,Matrix.mul_assoc,smul_smul,mul_comm]

theorem backward_collected (z : ℝ) (a : R) (xs : List R) (terminal : R) (y : ℝ) :
    backward (junctions z a (xs++[terminal])) y =
    ((y-Chain.lastY z xs)⁻¹ • terminal.adj terminal.lower (y-Chain.lastY z xs))*
      collectedB z xs y*a.block a.upper (y-z) := by
  induction xs generalizing z a with
  | nil => simp [backward,junctions,Corner.backward,collectedB,Chain.lastY]
  | cons b xs ih =>
    change backward (_::junctions (z+b.length) b (xs++[terminal])) y=_
    rw [show ∀ (c:K) (cs:List K),backward (c::cs) y=(y-c.atY)⁻¹ • (backward cs y*c.backward y) from
      fun c cs => by simp [backward,smul_smul,mul_comm],ih]
    simp [collectedB,lowerFactor,Corner.backward,Chain.lastY,Matrix.mul_assoc,smul_smul]

theorem upper_factor (z : ℝ) (a : R) (y : ℝ) (valid : a.toFrame.Valid) (gauge : a.lower=(0,0))
    (nz : y-(z+a.length)≠0) : upperFactor z a y=1+(y-(z+a.length))⁻¹ • forwardJump a := by
  have coreEq : core (0,0) (y-z)*adjCore a.upper (y-(z+a.length))=
      (y-(z+a.length)) • (1:M)-Chain.jumpCore a.upper a.length := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [core,adjCore,Chain.jumpCore]
    ring
  simp only [upperFactor,Frame.block,Frame.adj,gauge,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc a.inv a.basis,valid.2,Matrix.one_mul,←Matrix.mul_assoc (core _ _) (adjCore _ _),coreEq]
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,valid.1,smul_sub,
    smul_smul,inv_mul_cancel₀ nz,one_smul,forwardJump,Chain.jump,Matrix.mul_assoc,smul_neg]
  rw [sub_eq_add_neg]

theorem lower_factor (z : ℝ) (a : R) (y : ℝ) (valid : a.toFrame.Valid) (gauge : a.lower=(0,0))
    (nz : y-z≠0) : lowerFactor z a y=1-(y-z)⁻¹ • forwardJump a := by
  rw [lowerFactor,Chain.collected_one a valid gauge z y]
  simp [forwardJump,smul_add,smul_smul,nz]

theorem reciprocal_tendsto (z : ℝ) : Tendsto (fun y : ℝ => (y-z)⁻¹) atTop (𝓝 0) := by
  have inf : Tendsto (fun y : ℝ => y-z) atTop atTop := by
    simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-z) tendsto_id)
  exact tendsto_inv_atTop_zero.comp inf

theorem finite_factor_limits (z : ℝ) (a : R) (valid : a.toFrame.Valid) (gauge : a.lower=(0,0)) :
    Tendsto (upperFactor z a) atTop (𝓝 1) ∧ Tendsto (lowerFactor z a) atTop (𝓝 1) := by
  constructor
  · have lim := (tendsto_const_nhds (x:=(1:M))).add ((reciprocal_tendsto (z+a.length)).smul
      (tendsto_const_nhds (x:=forwardJump a)))
    simp only [zero_smul,add_zero] at lim
    exact lim.congr' ((eventually_gt_atTop (z+a.length)).mono (fun y hy => (upper_factor z a y valid gauge
      (sub_ne_zero.mpr hy.ne')).symm))
  · have lim := (tendsto_const_nhds (x:=(1:M))).sub ((reciprocal_tendsto z).smul
      (tendsto_const_nhds (x:=forwardJump a)))
    simp only [zero_smul,sub_zero] at lim
    exact lim.congr' ((eventually_gt_atTop z).mono (fun y hy => (lower_factor z a y valid gauge
      (sub_ne_zero.mpr hy.ne')).symm))

theorem collected_limits (z : ℝ) (xs : List R) (valid : ∀ a∈xs,a.toFrame.Valid ∧ a.lower=(0,0)) :
    Tendsto (collectedF z xs) atTop (𝓝 1) ∧ Tendsto (collectedB z xs) atTop (𝓝 1) := by
  induction xs generalizing z with
  | nil => exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  | cons a xs ih =>
    have hi := ih (z+a.length) (fun b hb => valid b (.tail _ hb))
    have ha := valid a (.head _)
    have ft := finite_factor_limits z a ha.1 ha.2
    exact ⟨by simpa only [collectedF,mul_one] using ft.1.mul hi.1,by simpa only [collectedB,mul_one] using hi.2.mul ft.2⟩

theorem native_adj_row (a : R) (b : ℝ × ℝ) (s : ℝ) (valid : a.toFrame.Valid) (j : Fin 3) :
    (a.inv*a.adj b s) 2 j=a.inv 2 j := by
  simp only [Frame.adj,←Matrix.mul_assoc,valid.2,Matrix.one_mul]
  simp [adjCore,Matrix.mul_apply,Fin.sum_univ_three]

theorem native_left_row (z : ℝ) (a : R) (xs : List R) (rod : R) (y : ℝ) (valid : rod.toFrame.Valid)
    (j : Fin 3) :
    (rod.inv*backward (junctions z a (xs++[rod])) y) 2 j =
      (y-Chain.lastY z xs)⁻¹*(rod.inv*collectedB z xs y*a.block a.upper (y-z)) 2 j := by
  rw [backward_collected]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
  rw [←Matrix.mul_assoc rod.inv _ _,←Matrix.mul_assoc rod.inv _ _]
  simp only [Matrix.mul_apply,Fin.sum_univ_three,native_adj_row rod _ _ valid]

theorem native_right_row (z : ℝ) (rod : R) (xs : List R) (b : R) (y : ℝ) (valid : rod.toFrame.Valid)
    (j : Fin 3) :
    (rod.inv*forward (junctions z rod (xs++[b])) y) 2 j =
      (y-z)⁻¹*(rod.inv*collectedF z xs y*b.block b.lower (y-Chain.lastY z xs)) 2 j := by
  rw [forward_collected]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
  rw [←Matrix.mul_assoc rod.inv _ _,←Matrix.mul_assoc rod.inv _ _]
  simp only [Matrix.mul_apply,Fin.sum_univ_three,native_adj_row rod _ _ valid]

#print axioms forward_collected
#print axioms backward_collected
#print axioms collected_limits
end
end VacuumBlackHoles.GeneralTransfer
