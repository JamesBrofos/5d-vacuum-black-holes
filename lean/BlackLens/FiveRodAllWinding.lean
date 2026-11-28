import BlackLens.FiveRodJointBalance
import BlackLens.FiveRodPositiveWinding
import BlackLens.FiveRodZeroWinding
import BlackLens.FiveRodNegativeWinding
import BlackLens.FiveRodTwoSignControl

namespace BlackLens.FiveRod
noncomputable section

/-- For singly spinning same-side five-rod data, the lower D residue sign is needed
by the positive-winding certificate only. The zero, one and negative branches retain
precisely the original winding-one matrix hypotheses. -/
theorem singlySpinning_integer_no_joint_balance (n : ℤ) (p : Data)
    (hj : p.j2=0) (hd : 0<p.lamD) (he : 0<p.e) (hh : 0<p.h)
    (hEm : 0<residue n p .E .DE) (hRm : 0<residue n p .R .ER)
    (gD : gaugeEntry n p .HD 1=0) (gE : gaugeEntry n p .DE 1=0)
    (s0 : skew n p .ER 0 2=0) (s1 : skew n p .ER 1 2=0)
    (hDm : 2≤n → 0<residue n p .D .HD) :
    ¬(innerGap n p=0 ∧ outerGap n p=0) := by
  by_cases neg : n≤ -1
  · exact negativeWinding_no_joint_balance n p (by exact_mod_cast neg)
      hj hd he hh hEm hRm gD gE s0 s1
  by_cases big : 2≤n
  · exact positiveWinding_no_joint_balance n p (by exact_mod_cast big)
      hj hd he hh (hDm big) hEm hRm gD gE s0 s1
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
  · simp only [Int.cast_zero] at hEm hRm gD gE s0 s1 ⊢
    exact windingZero_no_joint_balance p hj hd he hh hEm hRm gD gE s0 s1
  · simp only [Int.cast_one] at hEm hRm gD gE s0 s1 ⊢
    exact windingOne_no_joint_balance p hj hd he hh hEm hRm gD gE s0 s1

/-- The literal extension of the winding-one hypotheses to every integer fails at two. -/
theorem windingOne_hypotheses_do_not_extend : ¬ ∀ (n : ℤ) (p : Data),
    p.j2=0 → 0<p.lamD → 0<p.e → 0<p.h →
    0<residue n p .E .DE → 0<residue n p .R .ER →
    gaugeEntry n p .HD 1=0 → gaugeEntry n p .DE 1=0 →
    skew n p .ER 0 2=0 → skew n p .ER 1 2=0 →
    ¬(innerGap n p=0 ∧ outerGap n p=0) := by
  intro all
  obtain ⟨p,j,d,e,h,em,rm,gd,ge,s0,s1,bd,be,_⟩ := windingTwo_two_sign_counterexample
  exact all 2 p j d e h em rm gd ge s0 s1 ⟨bd,be⟩

#print axioms singlySpinning_integer_no_joint_balance
#print axioms windingOne_hypotheses_do_not_extend
end
end BlackLens.FiveRod
