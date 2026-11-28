import BlackLens.RingSixPressureReadings

/-! The first exterior pole leaves too little mass for a large middle angular
jump. The weights at all three ordinary poles are native signed residues. -/
namespace BlackLens.GeneralGram.Indexed.ReturningSix
noncomputable section
open Matrix SameSide GeneralTransfer General HorizonRow ExteriorDual Finset

private theorem short_reading (h γ s S r q : ℝ) (hh : 0<h) (hs : 0<s) (ord : s<S) (sg : 0≤γ)
    (hr : 0<r) (hq : 0<q) (r2 : r^2=SixSpin.pressure h γ s) (q2 : q^2=SixSpin.pressure h γ S)
    (terminal : h+S<(h+S)*q-(h+s)*r) : (h+s)*r<1/2 := by
  let Y:=h+s
  let Z:=h+S
  let a:=Y*r
  have yp : 0<Y := add_pos hh hs
  have zp : 0<Z := add_pos hh (hs.trans ord)
  have ap : 0<a := mul_pos yp hr
  have gap : Z+a<Z*q := by change Z<Z*q-a at terminal;linarith only [terminal]
  have atS : 0<(Z*q)^2-(Z+a)^2 := by nlinarith only [mul_pos (sub_pos.mpr gap) (add_pos (mul_pos zp hq) (add_pos zp ap))]
  have ats : (Y*r)^2-(Y+a)^2<0 := by change a^2-(Y+a)^2<0;nlinarith only [sq_pos_of_pos yp,mul_pos yp ap]
  have eq := (SixSpin.pressure_identities h γ s S r q hh hs ord r2 q2).1
  change (Z*q)^2-(Y*r)^2=_ at eq
  have diff : ((Z*q)^2-(Z+a)^2)-((Y*r)^2-(Y+a)^2)=(S-s)*(1-2*a-h*(h+γ)/(s*S)) := by
    have yz : Z-Y=S-s := by unfold Y Z;ring
    nlinarith only [eq,congrArg (fun x:ℝ=>x*(Z+Y+2*a)) yz]
  have fac := pos_of_mul_pos_right (diff ▸ sub_pos.mpr (ats.trans atS)) (sub_pos.mpr ord).le
  change a<1/2
  linarith only [fac,div_nonneg (mul_nonneg hh.le (add_nonneg hh.le sg)) (mul_nonneg hs.le (hs.trans ord).le)]

private theorem residual_tail (d h s S u x y w A B : ℝ) (hd : 0<d) (hh : 0<h) (hs : 0<s) (hS : 0<S)
    (hu : 0<u) (hx : 0≤x) (hy : 0≤y) (large : 1<u/(h+d)*(u/d)) (cap : A*B≤1)
    (low : u/(h+d)+x/(h+s)+y/(h+S)=w+A) (high : u/d+x/s+y/S=w+B) :
    x/(h+s)+y/(h+S)<w := by
  by_contra! bad
  have lo : u/(h+d)≤A := by linarith only [low,bad]
  have hi : u/d≤B := by
    linarith only [high,bad,div_le_div_of_nonneg_left hx hs (by linarith only [hh] : s≤h+s),
      div_le_div_of_nonneg_left hy hS (by linarith only [hh] : S≤h+S)]
  exact (lt_of_lt_of_le large (le_trans (mul_le_mul lo hi (div_pos hu hd).le
    (le_trans (div_pos hu (add_pos hh hd)).le lo)) cap)).false

theorem middle_jump_square_lt_half (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d)
    (bal : d.Balanced) (spin : d.j2≠0) : c.t^2<1/2 := by
  let p := upperWeight d 2
  let r := upperWeight d 3
  let q := upperWeight d 4
  let u := shiftedWeight d 2
  let x := shiftedWeight d 3
  let y := shiftedWeight d 4
  let γ := d.j2*d.L.upper.1
  obtain ⟨an,dn,en⟩ := c.normals h
  have hd := an.positive
  have hs : 0<c.s := add_pos hd dn.positive
  have ord : c.s<c.S := lt_add_of_pos_right _ en.positive
  have hS := hs.trans ord
  have hds : c.A.length<c.s := lt_add_of_pos_right _ dn.positive
  have xx := c.lengths
  obtain ⟨_,_,nx,ny,nz⟩ := c.sites
  have pp := chart_pressures d h c bal 0 (by decide)
  have rr := chart_pressures d h c bal 1 (by decide)
  have qq := chart_pressures d h c bal 2 (by decide)
  simp only [Nat.reduceAdd,nx,ny,nz,xx.1,xx.2.1,xx.2.2,add_sub_cancel_left] at pp rr qq
  have pp2 : p^2=SixSpin.pressure d.h γ c.A.length := pp.2.2
  have rr2 : r^2=SixSpin.pressure d.h γ c.s := rr.2.2
  have qq2 : q^2=SixSpin.pressure d.h γ c.S := qq.2.2
  have term := terminal_pressure_difference d h c bal
  rw [xx.2.1,xx.2.2] at term
  have short := short_reading d.h γ c.s c.S r q h.horizon hs ord (nonnegative_weighted_spin d h c.left)
    rr.1 qq.1 rr2 qq2 term
  have ⟨pu,rx,qy⟩ := chart_squares d h c bal
  change p*u=1 at pu
  change r*x=c.t^2 at rx
  have up : 0<u := pos_of_mul_pos_right (show 0<p*u by rw [pu];norm_num) pp.1.le
  have non (i : ℕ) (positive : 0<lowerWeight d i) : 0≤shiftedWeight d i := mul_nonneg positive.le (sq_nonneg _)
  have xp : 0≤x := non 3 (rr.2.1 ▸ rr.1)
  have yp : 0≤y := non 4 (qq.2.1 ▸ qq.1)
  have den := (SixSpin.pressure_identities d.h γ c.A.length c.s p r h.horizon hd hds pp2 rr2).2.2
  have den2 := (SixSpin.pressure_identities d.h γ c.s c.S r q h.horizon hs ord rr2 qq2).2.2
  have Xp := add_pos h.horizon hd
  have Yp := add_pos h.horizon hs
  have Yu := mul_pos Yp rr.1
  have energy : p^2*(d.h+c.A.length)*c.A.length<1 := by
    have dY := mul_lt_mul hds (show d.h+c.A.length≤d.h+c.s by linarith only [hds]) Xp hs.le
    have small : (c.s*r)*((d.h+c.s)*r)<1 := by
      have lim : c.s*r<(d.h+c.s)*r := by nlinarith only [mul_pos h.horizon rr.1]
      nlinarith only [mul_lt_mul_of_pos_right lim Yu,mul_pos (sub_pos.mpr short) (add_pos Yu (by norm_num : (0:ℝ)<1/2))]
    nlinarith only [den,den2,dY,hds,small]
  have large : 1<u/(d.h+c.A.length)*(u/c.A.length) := by
    have id : (p*u)^2=1 := by rw [pu];norm_num
    rw [div_mul_div_comm,lt_div_iff₀ (mul_pos Xp hd)]
    apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos pp.1)).mp
    nlinarith only [id,energy]
  have sites : ordinary d={2,3,4} := by rw [ordinary,c.count];decide
  have inter := endpoint_interpolation d h c.left c.A [c.D,c.E] c.right c.first spin
  simp only [interpolant,sites,Finset.sum_insert (by decide : (2:ℕ)∉{3,4}),
    Finset.sum_insert (by decide : (3:ℕ)∉{4}),Finset.sum_singleton,nx,ny,nz,
    xx.1,xx.2.1,xx.2.2,sub_zero,add_sub_cancel_left] at inter
  have cap := endpoint_product_le d h
  obtain ⟨lbl,rbl⟩ := ordinary_balance d h bal
  rw [show leftRatios d=1 from sideRatio_of_balance _ lbl,show rightRatios d=1 from sideRatio_of_balance _ rbl] at cap
  have tail := residual_tail c.A.length d.h c.s c.S u x y (d.w1^2) (d.Dplus*d.Hminus) (d.Hplus*d.Rminus)
    hd h.horizon hs hS up xp yp large (by simpa only [one_mul,div_one,mul_comm d.Hplus] using cap)
    (by simpa only [add_assoc] using inter.1) (by simpa only [add_assoc] using inter.2)
  have vel := shifted_component_bound d h c.left (i:=3) (by rw [sites];decide)
  have bound : d.w1^2<1 := by linarith only [vel,mul_nonneg rr.1.le (sq_nonneg (shifted d 3))]
  have xu : x/(d.h+c.s)<1 := by linarith only [tail,bound,div_nonneg yp (add_pos h.horizon hS).le]
  have xx' : x<d.h+c.s := by simpa using (div_lt_one Yp).mp xu
  nlinarith only [rx,mul_lt_mul_of_pos_left xx' rr.1,short]

#print axioms middle_jump_square_lt_half
end
end BlackLens.GeneralGram.Indexed.ReturningSix
