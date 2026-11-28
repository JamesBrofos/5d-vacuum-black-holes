import VacuumBlackHoles.RingTerminalMassComparison

/-! Turn the unscaled terminal mixed moment into the strict scalar contradiction.
Only the mandatory terminal ordinary mass is retained in the exterior norm. -/
namespace VacuumBlackHoles.Ring.TerminalMassComparison
noncomputable section

theorem terminal_mass_contradiction {Y Z e q r c m w M : ℝ}
    (yp : 0<Y) (order : Y<Z) (he : e=Z-Y) (q1 : 1<q) (rp : 0<r)
    (pressure : q/r<1-1/q) (coord : Y/Z<(q-1)/r)
    (outerSize : 2*(1-1/q)*(Z*q)<1-Y/Z) (innerSize : 2*(Y*r)<1-Y/Z)
    (mass : m^2<Z*q/(1+Z)) (horizon : M≤4*(Y*r)^2)
    (norm : m^2/q≤1-w) (velocity : w≤1)
    (angular : 1-(c/e)^2≤(q-1)/r)
    (factor : 0≤Y*(w+M)-(1-w)+e*m^2/(Z*q))
    (weighted : (e*(1-m))^2 ≤
      (Y*(w+M)-(1-w)+e*m^2/(Z*q))*((Z*q-e)*(e^2-c^2)/e)) : False := by
  let L := 1-1/q
  let u := Y/Z
  let N := 1-u
  let C := Z*q
  let J := L+(1-L)*u
  let B := 1-(c/e)^2
  let F := Y*(w+M)-(1-w)+e*m^2/C
  have qp : 0<q := by linarith
  have zp : 0<Z := yp.trans order
  have ep : 0<e := he ▸ sub_pos.mpr order
  have cp : 0<C := mul_pos zp qp
  have ul1 : u<1 := (div_lt_one zp).mpr order
  have un : 0≤u := (div_pos yp zp).le
  have np : 0<N := sub_pos.mpr ul1
  have lp : 0<L := sub_pos.mpr ((div_lt_one qp).mpr q1)
  have lh : L<1 := by dsimp only [L]; linarith only [one_div_pos.mpr qp]
  have jp : 0<J := add_pos_of_pos_of_nonneg lp (mul_nonneg (sub_pos.mpr lh).le un)
  have cz : C*(1-L)=Z := by dsimp [C,L]; field_simp;ring
  have en : Z*N=e := by dsimp [N,u];rw [he];field_simp
  have yu : Z*u=Y := by dsimp [u];field_simp
  have cj : C-e=C*J := by
    dsimp only [J]
    nlinarith only [cz,congrArg (fun z : ℝ => z*u) cz,en,yu,show N=1-u from rfl]
  have pressureEq : (q-1)/r=(q/r)*L := by dsimp [L];field_simp
  have kbound : (q-1)/r<L^2 := by
    rw [pressureEq]
    simpa only [pow_two] using mul_lt_mul_of_pos_right pressure lp
  have ul : u≤L := by
    have x : u<L^2 := coord.trans kbound
    nlinarith only [x,mul_lt_mul_of_pos_right lh lp]
  have cu : 2*L*C≤N := outerSize.le
  have ap : 0<N+L*(1+u) := add_pos np (mul_pos lp (by linarith))
  have massCap : m^2≤N/(N+L*(1+u)) := by
    refine mass.le.trans ((div_le_div_iff₀ (by positivity) ap).mpr ?_)
    change C*(N+L*(1+u))≤N*(1+Z)
    have zz := congrArg (fun z : ℝ => z*N) cz
    dsimp only [N] at cu zz ⊢
    nlinarith only [cu,zz]
  have nativeGap := weighted_mass_gap lp lh un ul massCap
  change L*J*u*(1+N^2)/2 < (1-m)^2+L^2*J*u/N*m^2 at nativeGap
  have horizonCap : M≤N^2 := by
    have rpos : 0<2*(Y*r) := by positivity
    have sq := (sq_le_sq₀ rpos.le np.le).mpr innerSize.le
    nlinarith only [horizon,sq]
  have fBound : C*F≤Y*(C*(w+M)-m^2) := by
    have upper := mul_le_mul_of_nonneg_left norm cp.le
    have v : C*(m^2/q)=Z*m^2 := by dsimp [C];field_simp
    have f : C*F=C*(Y*(w+M)-(1-w))+e*m^2 := by dsimp [F];field_simp
    nlinarith only [upper,v,f,congrArg (fun x : ℝ => x*m^2) he]
  have fNon : 0≤F := factor
  have be : e^2-c^2=e^2*B := by dsimp [B];field_simp
  have original : e*(1-m)^2 ≤ C*F*J*B := by
    apply (mul_le_mul_iff_right₀ ep).mp
    change (e*(1-m))^2≤F*((C-e)*(e^2-c^2)/e) at weighted
    rw [be,cj] at weighted
    convert weighted using 1 <;> field_simp
  have bounded : e*(1-m)^2≤Y*(C*(w+M)-m^2)*J*L^2 := by
    calc
      _ ≤ C*F*J*B := original
      _ ≤ C*F*J*L^2 :=
        mul_le_mul_of_nonneg_left (angular.trans kbound.le) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fBound jp.le) (sq_nonneg L)
  have scaled : N*(1-m)^2≤u*(C*(w+M)-m^2)*J*L^2 := by
    apply (mul_le_mul_iff_right₀ zp).mp
    nlinarith only [bounded,congrArg (fun x : ℝ => x*(1-m)^2) en,
      congrArg (fun x : ℝ => x*(C*(w+M)-m^2)*J*L^2) yu]
  have cap : 2*L*C*(w+M)≤N*(1+N^2) := by
    calc
      _ ≤ (2*L*C)*(1+N^2) :=
        mul_le_mul_of_nonneg_left (by linarith only [velocity,horizonCap]) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right cu (by positivity)
  have impossible := mul_lt_mul_of_pos_left nativeGap np
  have normalize : N*(L^2*J*u/N*m^2)=L^2*J*u*m^2 := by field_simp
  have contradiction := mul_le_mul_of_nonneg_left cap (show 0≤L*J*u by positivity)
  nlinarith only [impossible,normalize,scaled,contradiction]

#print axioms terminal_mass_contradiction
end
end VacuumBlackHoles.Ring.TerminalMassComparison
