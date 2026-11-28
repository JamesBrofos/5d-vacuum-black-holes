import BlackLens.FiveRodPositiveCoefficients
import BlackLens.FiveRodPositiveJump

namespace BlackLens.FiveRod.Winding.Positive
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem normalized (n H U k z : ℝ) (hn : 0<n) (hH : 0<H)
    (hU : 0<U) (hk : 0<k) (hz : 0<z) :
    let E := k/z
    let a := U/(H*z)
    let b := (E+U*(1-z)+(n-1)*k)/(H+E)
    let X := (U-1)/n
    F n H U k z = -H*n*z^3*(H*z+k)*spatial (1/a^2-1) n 1 E H U X k a b z ∧
    A n H U k z = (b-a)*H*z^2*(H+E) ∧ G n U k = -n*(k+(1+k)*X) := by
  dsimp only
  have hsum : H+k/z≠0 := by positivity
  have hsum' : H*z+k≠0 := by positivity
  refine ⟨?_,?_,?_⟩
  · unfold F spatial
    field_simp [hn.ne',hH.ne',hU.ne',hk.ne',hz.ne',hsum,hsum']
    ring
  · unfold A
    field_simp [hH.ne',hz.ne',hsum,hsum']
    ring
  · unfold G
    field_simp [hn.ne']
    ring

theorem noJoint (M : ℝ) (c : Axes) (a b z : ℝ) (hm : 0≤M)
    (J : JointAxes (M+2) c a b z) (hL : c.L<0) : False := by
  let n := M+2
  let V := c.d⁻¹*c.h
  let H := V+1
  let U := c.d⁻¹*c.u n
  let k := c.d⁻¹*c.t
  let E := k/z
  let X := (U-1)/n
  have hd := J.inner
  have ha := J.apos
  have hb := ha.trans J.increasing
  have one : c.d⁻¹*c.d=1 := inv_mul_cancel₀ hd.ne'
  have hn : 0<n := by dsimp [n]; linarith
  have hz := jump_pos M c a b z hm J
  have vp : 0<V := mul_pos (inv_pos.mpr hd) J.horizon
  have Hp : 0<H := by dsimp [H]; positivity
  have Yp : 0<c.Y := add_pos J.horizon hd
  have up : 0<c.u n := J.ucoord ▸ mul_pos (mul_pos ha Yp) hz
  have Up : 0<U := mul_pos (inv_pos.mpr hd) up
  have tp : 0<c.t := J.tcoord ▸ mul_pos J.outer hz
  have kp : 0<k := mul_pos (inv_pos.mpr hd) tp
  have Ep : 0<E := div_pos kp hz
  have ie : c.d⁻¹*c.e=E := by
    apply (eq_div_iff hz.ne').2
    dsimp [k]
    rw [J.tcoord]
    ring
  have iy : c.d⁻¹*c.Y=H := by
    dsimp [H,V,Axes.Y]
    linear_combination one
  have ix : c.d⁻¹*c.x=X := by
    apply (eq_div_iff hn.ne').2
    dsimp [U,Axes.u]
    linear_combination -one
  have aa : U/(H*z)=a := by
    apply (div_eq_iff (mul_ne_zero Hp.ne' hz.ne')).2
    dsimp [U]
    rw [J.ucoord,← iy]
    ring
  have RR : c.e+c.u n*(1-z)+(n-1)*c.t=b*c.Z := by
    apply mul_left_cancel₀ J.outer.ne'
    have r := J.right
    unfold Axes.N at r
    rw [J.tcoord] at r ⊢
    linear_combination r
  have bb : (E+U*(1-z)+(n-1)*k)/(H+E)=b := by
    apply (div_eq_iff (add_pos Hp Ep).ne').2
    rw [← ie,← iy]
    dsimp [U,k]
    unfold Axes.Z at RR
    linear_combination c.d⁻¹*RR
  have ia : 1/a^2-1=c.d⁻¹ := by
    field_simp [ha.ne',hd.ne']
    linear_combination -J.alen
  have S := spatial_scale c.d⁻¹ n c.d c.e c.Y (c.u n) c.x c.t a b z
  rw [spatial_zero n c a b z J,mul_zero,one,ie,iy,ix] at S
  change spatial c.d⁻¹ n 1 E H U X k a b z=0 at S
  have ⟨f,af,g⟩ := normalized n H U k z hn Hp Up kp hz
  change F n H U k z = -H*n*z^3*(H*z+k)*spatial (1/(U/(H*z))^2-1) n 1 E H U X k
    (U/(H*z)) ((E+U*(1-z)+(n-1)*k)/(H+E)) z at f
  rw [aa,bb,ia,S,mul_zero] at f
  change A n H U k z = (((E+U*(1-z)+(n-1)*k)/(H+E))-U/(H*z))*H*z^2*(H+E) at af
  rw [aa,bb] at af
  have ap : 0<A n H U k z := af ▸ mul_pos (mul_pos (mul_pos (sub_pos.mpr J.increasing) Hp)
    (sq_pos_of_pos hz)) (add_pos Hp Ep)
  have gg : k+(1+k)*X=c.d⁻¹^2*c.L := by
    rw [← ix]
    dsimp [k,Axes.L]
    field_simp [hd.ne']
  change G n U k = -n*(k+(1+k)*X) at g
  have gp : 0<G n U k := by
    rw [g,gg]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hn)
      (mul_neg_of_pos_of_neg (sq_pos_of_pos (inv_pos.mpr hd)) hL)
  have cp : 0<1-U := by
    unfold G at gp
    have p : 0<n-1+U := by dsimp [n]; linarith
    nlinarith only [gp,mul_pos p kp]
  have dp : 0<1-(M+1)*k := by
    unfold G at gp
    dsimp [n] at gp
    nlinarith only [gp, mul_pos Up (show 0<1+k by linarith)]
  have ff : 0<F n H U k z := by
    by_cases small : z<1
    · let w := z/(1-z)
      have hw : 0<w := div_pos hz (sub_pos.mpr small)
      have wi : w/(1+w)=z := by
        apply (div_eq_iff (show 1+w≠0 by positivity)).2
        dsimp [w]
        field_simp [(sub_pos.mpr small).ne']
        ring
      have pf := lowerPositive M V U k w hm vp Up kp hw.le
        (wi.symm ▸ ap) gp cp dp
      rwa [wi] at pf
    · let w := z-1
      have hw : 0≤w := sub_nonneg.mpr (le_of_not_gt small)
      have wi : 1+w=z := by dsimp [w]; ring
      have pf := upperPositive M V U k w hm vp Up kp hw
        (wi.symm ▸ ap) gp cp dp
      rwa [wi] at pf
  exact ff.ne' f

end BlackLens.FiveRod.Winding.Positive

namespace BlackLens.FiveRod
noncomputable section

/-- Positive lens winding with one spin, from the original matrices and the necessary
lower D residue sign. The certificate also covers every real winding at least two. -/
theorem positiveWinding_no_joint_balance (n : ℝ) (p : Data) (hn : 2≤n)
    (hj : p.j2=0) (hd : 0<p.lamD) (he : 0<p.e) (hh : 0<p.h)
    (hDm : 0<residue n p .D .HD) (hEm : 0<residue n p .E .DE) (hRm : 0<residue n p .R .ER)
    (gD : gaugeEntry n p .HD 1=0) (gE : gaugeEntry n p .DE 1=0)
    (s0 : skew n p .ER 0 2=0) (s1 : skew n p .ER 1 2=0) :
    ¬(innerGap n p=0 ∧ outerGap n p=0) := by
  intro gaps
  obtain ⟨a,b,z,H⟩ := Winding.jointAxes_of_matrices n p hj hd he hh hEm hRm gD gE s0 s1 gaps
  have L := Winding.lowerD_jump_neg n p (by linarith) hj hd he hh hDm gD
  exact Winding.Positive.noJoint (n-2) (Winding.axes p) a b z (by linarith)
    (by simpa only [sub_add_cancel] using H) L

#print axioms positiveWinding_no_joint_balance
end
end BlackLens.FiveRod
