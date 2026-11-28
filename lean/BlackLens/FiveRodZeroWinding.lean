import BlackLens.FiveRodWindingSlice
import BlackLens.FiveRodZeroElimination

namespace BlackLens.FiveRod.Winding.Zero
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def upperEquation (L d e Y t a b : ℝ) :=
  let s := d+e
  let Z := Y+e
  b*(s*(d*e*Y*(d+t)-a*d*t*Y^2)-a*d*s*e*((d-e+L)*(d+t)+d*t)+
    a*d*(e*(d+t)+d*t)*Z^2)-a*d*e*s*Z*(d+t)

private theorem scale (L d e Y t a b : ℝ) :
    upperEquation L (L*d) (L*e) (L*Y) (L*t) a b=L^5*upperEquation 1 d e Y t a b := by
  unfold upperEquation
  ring

private theorem clear_chart (a b z : ℝ) :
    let L := (1-a^2)*(1-b^2)*z
    let d := a^2*(1-b^2)*z
    let e := (b^2-a^2)*z
    let Y := a*(1-b^2)
    (d+e)*(1-z)-b*(Y+e)=b*polyP a b z ∧
    upperEquation L d e Y (e*z) a b =
      b*(b-1)*(b+1)*(a-b)*(a+b)*z^3*a^3*polyQ a b z := by
  dsimp only
  constructor
  · unfold polyP
    ring
  · unfold upperEquation polyQ
    ring

theorem noJoint (c : Axes) (a b z : ℝ) (H : JointAxes 0 c a b z) : False := by
  have hd := H.inner
  have he := H.outer
  have hh := H.horizon
  have ha := H.apos
  have hb := ha.trans H.increasing
  have hY : 0<c.Y := add_pos hh hd
  have hy : c.d=a*c.Y*z := by simpa [Axes.u] using H.ucoord
  have hz : 0<z := pos_of_mul_pos_right (hy ▸ hd) (mul_pos ha hY).le
  have hL : c.d*c.t+(c.d+c.t)*c.x=0 := by
    have h := H.gaugeD
    simpa [Axes.lowerD,Axes.L,hh.ne'] using h
  have hP : c.s*(1-z)=b*c.Z := by
    apply mul_left_cancel₀ he.ne'
    have h := H.right
    unfold Axes.N Axes.u at h
    rw [H.tcoord] at h
    unfold Axes.s
    linear_combination h
  have innerEq : a*(c.d*c.T 0+c.x*c.Y^2)+c.d*c.e*c.Y=0 := by
    have h := H.innerValue
    unfold Axes.innerLower Axes.u at h
    linear_combination -h
  have rel : c.qZ 0=c.T 0+c.e*(c.d-c.e-c.x+1) := by
    unfold Axes.qZ Axes.T Axes.P Axes.s
    ring
  have h0 : b*(c.s*(c.d*c.e*c.Y+a*c.x*c.Y^2)-a*c.d*c.s*c.e*(c.d-c.e-c.x+1)+
      a*c.d*(c.e-c.x)*c.Z^2)-a*c.d*c.e*c.s*c.Z=0 := by
    have h := H.outerValue
    unfold Axes.outerUpper Axes.u at h
    rw [rel] at h
    unfold Axes.s at h innerEq ⊢
    linear_combination a*c.d*h + b*(c.d+c.e)*innerEq
  have hE : upperEquation 1 c.d c.e c.Y c.t a b=0 := by
    unfold upperEquation
    unfold Axes.Z Axes.s at h0
    linear_combination (c.d+c.t)*h0 -
      b*((c.d+c.e)*a*c.Y^2+a*c.d*(c.d+c.e)*c.e-a*c.d*(c.Y+c.e)^2)*hL
  let L := (1-a^2)*(1-b^2)*z
  have d : L*c.d=a^2*(1-b^2)*z := by
    dsimp [L]
    linear_combination -(1-b^2)*z*H.alen
  have e : L*c.e=(b^2-a^2)*z := by
    have bl := H.blen
    unfold Axes.s at bl
    dsimp [L]
    linear_combination -(1-a^2)*z*bl + (1-b^2)*z*H.alen
  have y : L*c.Y=a*(1-b^2) := by
    apply mul_left_cancel₀ ha.ne'
    dsimp [L]
    linear_combination -(1-a^2)*(1-b^2)*hy - (1-b^2)*H.alen
  have t : L*c.t=((b^2-a^2)*z)*z := by rw [H.tcoord,← e]; ring
  have p0 : (L*c.d+L*c.e)*(1-z)-b*(L*c.Y+L*c.e)=0 := by
    unfold Axes.s Axes.Z at hP
    linear_combination L*hP
  have q0 := (scale L c.d c.e c.Y c.t a b).trans (by rw [hE,mul_zero])
  rw [d,e,y] at p0
  rw [d,e,y,t] at q0
  obtain ⟨p1,q1⟩ := clear_chart a b z
  have zP := p1.symm.trans p0
  have zQ := q1.symm.trans q0
  have bb : b-1≠0 := (sub_neg.mpr H.bone).ne
  have ab : a-b≠0 := (sub_neg.mpr H.increasing).ne
  apply impossible a b z ha H.increasing H.bone
  · exact (mul_eq_zero.mp zP).resolve_left hb.ne'
  · exact (mul_eq_zero.mp zQ).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb.ne' bb) (by positivity)) ab) (by positivity)) (pow_ne_zero 3 hz.ne')) (pow_ne_zero 3 ha.ne'))

end
end BlackLens.FiveRod.Winding.Zero

namespace BlackLens.FiveRod
noncomputable section

/-- The winding-zero singly spinning obstruction, with two signed residues, both lower
spatial gauges and only the two retained entries of the last spectral residue. -/
theorem windingZero_no_joint_balance (p : Data) (hj : p.j2=0) (hd : 0<p.lamD)
    (he : 0<p.e) (hh : 0<p.h) (hEm : 0<residue 0 p .E .DE) (hRm : 0<residue 0 p .R .ER)
    (gD : gaugeEntry 0 p .HD 1=0) (gE : gaugeEntry 0 p .DE 1=0)
    (s0 : skew 0 p .ER 0 2=0) (s1 : skew 0 p .ER 1 2=0) :
    ¬(innerGap 0 p=0 ∧ outerGap 0 p=0) := by
  intro gaps
  obtain ⟨a,b,z,H⟩ := Winding.jointAxes_of_matrices 0 p hj hd he hh hEm hRm gD gE s0 s1 gaps
  exact Winding.Zero.noJoint _ a b z H

#print axioms windingZero_no_joint_balance
end
end BlackLens.FiveRod
