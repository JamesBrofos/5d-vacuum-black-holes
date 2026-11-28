import BlackLens.FiveRodOpenRodCertificates

/-! Continuity of the homogeneous cubic coefficients under variation of the
ten physical parameters, including a perturbation in the second spin. -/
namespace BlackLens.FiveRod.OpenRods
noncomputable section
open Filter Matrix Extremal Extremal.Chart
open scoped Matrix Topology
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def middle (n : ℝ) (p : Data) : Prop := ∀ r, 0<weight n p r 1 ∧ 0<weight n p r 2

private def recover (g : ℝ→ℝ) : Fin 4→ℝ :=
  let a := (g 2-3*g 1-g (-1)+3*g 0)/6
  ![g 0,(g 1-g (-1))/2-a,(g 1+g (-1)-2*g 0)/2,a]

private theorem recover_cubic (f : Fin 4→ℝ) : recover (cubic f)=f := by
  funext j
  fin_cases j <;> simp [recover,cubic] <;> ring

theorem coefficients_smooth {P : Point ℝ→Data} {z : Point ℝ} (h : SmoothData P z)
    (n : ℝ) (r : Rod) (j : Fin 4) : Smooth z (fun a => coefficients n (P a) r j) := by
  have c (x : ℝ) : Smooth z (fun a => cubic (coefficients n (P a) r) x) := by
    simpa only [← diagonal] using h.numerator_entry n r (fun _ => x) contDiffAt_const 2 2
  have c₀ := c 0
  have c₁ := c 1
  have c₂ := c 2
  have c₃ := c (-1)
  have eq : (fun a => coefficients n (P a) r j) =
      fun a => recover (cubic (coefficients n (P a) r)) j := by simp only [recover_cubic]
  rw [eq]
  fin_cases j <;> dsimp [recover] <;> unfold Smooth at * <;> fun_prop

theorem weight_smooth {P : Point ℝ→Data} {z : Point ℝ} (h : SmoothData P z)
    (n : ℝ) (r : Rod) (i : Fin 4) : Smooth z (fun a => weight n (P a) r i) := by
  have hh := h.horizon
  have hd := h.d
  have he := h.e
  have c₀ := coefficients_smooth h n r 0
  have c₁ := coefficients_smooth h n r 1
  have c₂ := coefficients_smooth h n r 2
  have c₃ := coefficients_smooth h n r 3
  cases r <;> fin_cases i <;> dsimp [weight,bounded,derivative,cubic] <;>
    unfold Smooth at * <;> fun_prop

theorem middle_open {P : Point ℝ→Data} {z : Point ℝ} (h : SmoothData P z)
    (n : ℝ) (h₀ : middle n (P z)) : ∀ᶠ a in 𝓝 z, middle n (P a) := by
  have rod (r : Rod) : ∀ᶠ a in 𝓝 z, 0<weight n (P a) r 1 ∧ 0<weight n (P a) r 2 :=
    ((weight_smooth h n r 1).continuousAt.eventually (eventually_gt_nhds (h₀ r).1)).and
      ((weight_smooth h n r 2).continuousAt.eventually (eventually_gt_nhds (h₀ r).2))
  filter_upwards [rod .L,rod .H,rod .D,rod .E,rod .R] with a hl hh hd he hr r
  cases r <;> assumption

#print axioms middle_open
end
end BlackLens.FiveRod.OpenRods
