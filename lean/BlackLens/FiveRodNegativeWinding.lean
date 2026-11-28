import BlackLens.FiveRodNegativeClearing
import BlackLens.FiveRodNegativeElimination

namespace BlackLens.FiveRod
noncomputable section

/-- Negative singly spinning winding, with the two signed residues and four original
matrix equalities retained by the winding-one theorem. The proof works for real n ≤ -1. -/
theorem negativeWinding_no_joint_balance (n : ℝ) (p : Data) (hn : n≤ -1)
    (hj : p.j2=0) (hd : 0<p.lamD) (he : 0<p.e) (hh : 0<p.h)
    (hEm : 0<residue n p .E .DE) (hRm : 0<residue n p .R .ER)
    (gD : gaugeEntry n p .HD 1=0) (gE : gaugeEntry n p .DE 1=0)
    (s0 : skew n p .ER 0 2=0) (s1 : skew n p .ER 1 2=0) :
    ¬(innerGap n p=0 ∧ outerGap n p=0) := by
  intro gaps
  obtain ⟨a,b,z,J⟩ := Winding.jointAxes_of_matrices n p hj hd he hh hEm hRm gD gE s0 s1 gaps
  let m := -1-n
  have hm : 0≤m := sub_nonneg.mpr hn
  have ne : -1-m=n := by dsimp [m]; ring
  have ⟨P,Q⟩ := Winding.Negative.polynomials_zero m (Winding.axes p) a b z hm (ne.symm ▸ J)
  exact Winding.Negative.impossible a b z m J.apos J.increasing J.bone hm P Q

#print axioms negativeWinding_no_joint_balance
end
end BlackLens.FiveRod
