import BlackLens.SplitOneSpin
import BlackLens.SplitReflection

/-! Relative corner gaps on either single-spin slice of the opposite-side family. -/
namespace BlackLens.Split
noncomputable section

theorem first_spin_zero (p : Data) (h : Signed p) (hj : p.j1=0) :
    2*p.r .R .ER<1 ∧ 1≤ -2*p.r .E .ER := by
  have H := second_spin_zero p.reflect (reflected_signed p h) (show p.reflect.j2=0 from hj)
  have L := reflected_residue p .R .ER
  have D := reflected_residue p .E .ER
  simp only [Rod.flip,Corner.flip] at L D
  rw [L,D] at H
  exact ⟨by linarith [H.1],by linarith [H.2]⟩

def Data.leftGap (p : Data) := (-p.r .L .LD-p.r .D .LD)/(-p.r .L .LD+p.r .D .LD)
def Data.rightGap (p : Data) := (-p.r .E .ER-p.r .R .ER)/(-p.r .E .ER+p.r .R .ER)

theorem second_spin_left_gap (p : Data) (h : Signed p) (hj : p.j2=0) : p.leftGap<0 := by
  obtain ⟨l,d⟩ := second_spin_zero p h hj
  apply div_neg_of_neg_of_pos <;> linarith [h.l,h.dm]

theorem first_spin_right_gap (p : Data) (h : Signed p) (hj : p.j1=0) : 0<p.rightGap := by
  obtain ⟨l,d⟩ := first_spin_zero p h hj
  apply div_pos <;> linarith [h.ep,h.r]

theorem one_spin_no_joint_balance (p : Data) (h : Signed p) (hj : p.j1=0 ∨ p.j2=0)
    (left : p.r .L .LD+p.r .D .LD=0) (right : p.r .E .ER+p.r .R .ER=0) : False := by
  rcases hj with h1|h2
  · obtain ⟨r,e⟩ := first_spin_zero p h h1
    linarith
  · obtain ⟨l,d⟩ := second_spin_zero p h h2
    linarith

#print axioms first_spin_zero
#print axioms second_spin_left_gap
#print axioms first_spin_right_gap
#print axioms one_spin_no_joint_balance
end
end BlackLens.Split
