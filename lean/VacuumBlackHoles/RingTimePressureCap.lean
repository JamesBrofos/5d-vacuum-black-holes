import VacuumBlackHoles.RingNativeTimeBudget

/-! Mass-normalized uniform upper bounds on the pressure at every
ordinary corner of a signed single-horizon diagram. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Finset

theorem time_weight_gaps (d : Data) (h : Signed d) :
    (∀x∈leftTimeNodes d,d.h≤d.B-x) ∧ (∀x∈rightTimeNodes d,d.h≤x-d.A) := by
  have cases_of_node (x : ℝ) (hx : x∈d.nodes) : x≤d.A ∨ d.B≤x := by
    have split : x∈d.firstPart.map Corner.atY ∨ x=d.A ∨ x=d.B ∨ x∈d.lastPart.map Corner.atY := by
      simpa only [Data.nodes,List.mem_toFinset,corners_horizon d,afterH_start d,List.map_append,
        List.map_cons,List.mem_append,List.mem_cons,Data.horizonLower,Data.horizonUpper] using hx
    rcases split with early|rfl|rfl|late
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp early
      exact Or.inl (before_horizon d h hc).le
    · exact Or.inl le_rfl
    · exact Or.inr le_rfl
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp late
      exact Or.inr (after_horizon d h hc).le
  constructor
  · intro x hx
    obtain ⟨member,lt⟩ := mem_filter.mp hx
    have le := (cases_of_node x member).resolve_right (not_le.mpr lt)
    unfold Data.B;linarith only [le]
  · intro x hx
    obtain ⟨member,lt⟩ := mem_filter.mp hx
    have ge := (cases_of_node x member).resolve_left (not_le.mpr lt)
    unfold Data.B at ge;linarith only [ge]

private theorem pressure_cap (S : Finset ℝ) (w δ : ℝ→ℝ) (s h m : ℝ)
    (hs : 0<s) (hh : 0<h) (weights : ∀x∈S,0≤w x) (dist : ∀x∈S,h≤δ x)
    (budget : (∑x∈S,δ x*w x)≤m) :
    pressureSum S w δ s≤1+1/s+m/(s*(s+h)) := by
  have pos : 0<s*(s+h) := by positivity
  unfold pressureSum
  apply add_le_add_right
  calc ∑x∈S,w x*δ x/(s*(s+δ x)) ≤ ∑x∈S,(δ x*w x/(s*(s+h))) := by
         apply sum_le_sum
         intro x hx
         rw [mul_comm (w x)]
         exact div_le_div_of_nonneg_left (mul_nonneg (hh.le.trans (dist x hx)) (weights x hx)) pos
           (mul_le_mul_of_nonneg_left (add_le_add_right (dist x hx) s) hs.le)
       _ ≤ _ := by rw [←sum_div]; exact div_le_div_of_nonneg_right budget pos.le

theorem pressures_upper (d : Data) (h : Signed d) (s : ℝ) (hs : 0<s) :
    rightPressure d s≤1+1/s+(1-d.h)/(s*(s+d.h)) ∧
    leftPressure d s≤1+1/s+(1-d.h)/(s*(s+d.h)) := by
  have total := total_time_budget d h
  obtain ⟨lp,rp⟩ := budgets_nonneg d h
  obtain ⟨lw,rw'⟩ := pressure_weights_nonneg d h
  obtain ⟨lg,rg⟩ := time_weight_gaps d h
  exact ⟨pressure_cap _ _ _ s d.h _ hs h.horizon lw lg (show leftBudget d≤_ by linarith),
    pressure_cap _ _ _ s d.h _ hs h.horizon rw' rg (show rightBudget d≤_ by linarith)⟩

theorem pressures_lt_square (d : Data) (h : Signed d) (s : ℝ) (hs : 0<s) :
    rightPressure d s<(1+1/s)^2 ∧ leftPressure d s<(1+1/s)^2 := by
  have HH := h.horizon
  have pos : 0<s*(s+d.h) := by positivity
  have below : (1-d.h)/(s*(s+d.h)) < 1/(s*s) := by
    apply (div_lt_div_iff₀ pos (mul_pos hs hs)).mpr
    nlinarith only [mul_pos HH (sq_pos_of_pos hs),mul_pos hs HH]
  have eq : (1+1/s)^2=1+1/s+1/(s*s)+1/s := by ring
  rw [eq]
  obtain ⟨r,l⟩ := pressures_upper d h s hs
  constructor <;> linarith only [r,l,below,one_div_pos.mpr hs]

#print axioms pressures_upper
#print axioms pressures_lt_square
end
end VacuumBlackHoles.GeneralTransfer
