import VacuumBlackHoles.RingTerminalTimeBudget
import VacuumBlackHoles.RingSixPressureDifference

/-! Two smooth balanced outer corners force a strict ratio gap between the
penultimate and terminal pressures, regardless of all interior rods. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix

private theorem compare_lengths (h γ s S r q : ℝ) (hh : 0<h) (sg : 0≤γ) (hs : 0<s)
    (ord : s<S) (r2 : r^2=SixSpin.pressure h γ s) (q2 : q^2=SixSpin.pressure h γ S) :
    let R:=r^2-1
    let Q:=q^2-1
    0<Q ∧ Q<R ∧ Q/R≤(h+s)/(h+S) ∧ 1/Q-1/R≤S-s := by
  let Y:=h+s
  let Z:=h+S
  let R:=r^2-1
  let Q:=q^2-1
  change 0<Q ∧ Q<R ∧ Q/R≤Y/Z ∧ 1/Q-1/R≤S-s
  have sp:=hs.trans ord
  have yp : 0<Y := add_pos hh hs
  have zp : 0<Z := add_pos hh sp
  have yγ : 0<Y+γ := add_pos_of_pos_of_nonneg yp sg
  have zγ : 0<Z+γ := add_pos_of_pos_of_nonneg zp sg
  have re : R*s*Y=Y+γ := by unfold R;rw [r2];unfold SixSpin.pressure;dsimp [Y];field_simp [hs.ne',yp.ne'];ring
  have qe : Q*S*Z=Z+γ := by unfold Q;rw [q2];unfold SixSpin.pressure;dsimp [Z];field_simp [sp.ne',zp.ne'];ring
  have rp : 0<R := by apply pos_of_mul_pos_left (b:=s*Y) _ (mul_pos hs yp).le;rwa [←mul_assoc,re]
  have qp : 0<Q := by apply pos_of_mul_pos_left (b:=S*Z) _ (mul_pos sp zp).le;rwa [←mul_assoc,qe]
  have coord : Q*Z<R*Y := by
    apply (mul_lt_mul_iff_left₀ (mul_pos hs sp)).mp
    have diff : (Y+γ)*S-(Z+γ)*s=(S-s)*(h+γ) := by unfold Y Z;ring
    nlinarith only [congrArg (fun a:ℝ=>a*S) re,congrArg (fun a:ℝ=>a*s) qe,diff,
      mul_pos (sub_pos.mpr ord) (add_pos_of_pos_of_nonneg hh sg)]
  have yz : Y<Z := by unfold Y Z;linarith only [ord]
  have qr : Q<R := by apply (mul_lt_mul_iff_left₀ yp).mp;exact (mul_lt_mul_of_pos_left yz qp).trans coord
  refine ⟨qp,qr,(div_le_div_iff₀ rp zp).mpr (by linarith only [coord]),?_⟩
  have is : 1/R=s*Y/(Y+γ) := (div_eq_div_iff rp.ne' yγ.ne').mpr (by linarith only [re])
  have iS : 1/Q=S*Z/(Z+γ) := (div_eq_div_iff qp.ne' zγ.ne').mpr (by linarith only [qe])
  rw [is,iS]
  have e : (S-s)-(S*Z/(Z+γ)-s*Y/(Y+γ))=γ*(S-s)*(h+γ)/((Y+γ)*(Z+γ)) := by
    field_simp [yγ.ne',zγ.ne'];unfold Y Z;ring
  have good := div_nonneg (mul_nonneg (mul_nonneg sg (sub_nonneg.mpr ord.le))
    (add_nonneg hh.le sg)) (mul_pos yγ zγ).le
  linarith only [good,e]

private theorem strict_ratio (h γ s S r q V : ℝ) (hh : 0<h) (sg : 0≤γ) (hs : 0<s) (ord : s<S)
    (rp : 0<r) (qp : 0<q) (vp : 0<V) (cap : q*V≤1)
    (r2 : r^2=SixSpin.pressure h γ s) (q2 : q^2=SixSpin.pressure h γ S)
    (time : (S-s)*(1-1/q^2)≤V*(1-(h+s)/(h+S)*r/(q-1))) : q/r<1-1/q := by
  let Y:=h+s
  let Z:=h+S
  let R:=r^2-1
  let Q:=q^2-1
  have ⟨Qp,QR,coord,len⟩ := compare_lengths h γ s S r q hh sg hs ord r2 q2
  change 0<Q at Qp
  change Q<R at QR
  change Q/R≤Y/Z at coord
  change 1/Q-1/R≤S-s at len
  change (S-s)*(1-1/q^2)≤V*(1-Y/Z*r/(q-1)) at time
  have Rp := Qp.trans QR
  have qbig : 1<q := by
    by_contra! bad
    change 0<q^2-1 at Qp
    nlinarith only [Qp,mul_nonneg (sub_nonneg.mpr bad) (add_pos qp (by norm_num : (0:ℝ)<1)).le]
  have rq : q<r := by
    by_contra! bad
    change q^2-1<r^2-1 at QR
    nlinarith only [QR,mul_nonneg (sub_nonneg.mpr bad) (add_pos qp rp).le]
  have q1:=sub_pos.mpr qbig
  have cf : 0<1-1/q^2 := by
    apply sub_pos.mpr;apply (div_lt_one (sq_pos_of_pos qp)).mpr;change 0<q^2-1 at Qp;linarith only [Qp]
  have factor : 0<1-Y/Z*r/(q-1) := pos_of_mul_pos_right ((mul_pos (sub_pos.mpr ord) cf).trans_le time) vp.le
  have tmp : q*((1/Q-1/R)*(1-1/q^2))≤1-Q/R*r/(q-1) := by
    calc
      _≤q*((S-s)*(1-1/q^2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right len cf.le) qp.le
      _≤q*(V*(1-Y/Z*r/(q-1))) := mul_le_mul_of_nonneg_left time qp.le
      _≤1-Y/Z*r/(q-1) := by rw [←mul_assoc];exact mul_le_of_le_one_left factor.le cap
      _≤_ := sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right coord rp.le) q1.le) _
  have algebra : q*r*(q+1)≤(q-1)*(r^2+q) := by
    have b := (mul_le_mul_iff_left₀ (show 0<q*R*(q-1) from mul_pos (mul_pos qp Rp) q1)).mpr tmp
    have l : q*((1/Q-1/R)*(1-1/q^2))*(q*R*(q-1)) = (R-Q)*(q-1) := by
      field_simp [Qp.ne',Rp.ne',qp.ne'];unfold Q;ring
    have rr : (1-Q/R*r/(q-1))*(q*R*(q-1))=q*R*(q-1)-q*Q*r := by field_simp [Rp.ne',q1.ne']
    rw [l,rr] at b
    have F : (q-1)*(q*r*(q+1))≤(q-1)*((q-1)*(r^2+q)) := by
      dsimp [R,Q] at b;nlinarith only [b]
    exact (mul_le_mul_iff_right₀ q1).mp F
  have small : q^2<(q-1)*r := by
    apply (mul_lt_mul_iff_left₀ rp).mp
    nlinarith only [algebra,mul_pos qp (show 0<r-(q-1) by linarith only [rq])]
  rw [div_lt_iff₀ rp]
  apply (mul_lt_mul_iff_right₀ qp).mp
  field_simp [qp.ne']
  nlinarith only [small]

/-- Full balance is needed only at the two outermost ordinary corners. The
interior normalized rods, their jumps, and both spins remain arbitrary. -/
theorem balanced_terminal_separation (p : Data) (h : Signed p) (nonempty : p.inner≠[])
    (zero : p.m=0) (unit : p.t^2=1) (endBalance : p.q=p.u)
    (penBalance : -2*leftResidue p.beforePenultimate p.penultimate [p.terminal]=p.penultimateLower)
    (smooth : (axisCross p.penultimate.left.toFrame p.last.toFrame)^2=1) :
    p.q/p.penultimateLower<1-1/p.q := by
  let s := (p.inner.map Rod.length).sum
  have ys : p.Y=p.h+s := by
    simp [Data.Y,Data.preRods,lastY_value,Data.H,Data.h,SameSide.Data.horizon,s]
  have hs : 0<s := by
    cases eq : p.inner with
    | nil => exact (nonempty eq).elim
    | cons a rs =>
      have ha := (signed_inner p h (eq ▸ List.Mem.head _)).positive
      have sum : 0≤(rs.map Rod.length).sum := List.sum_nonneg fun x hx=>by
        obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hx
        exact (signed_inner p h (eq ▸ List.Mem.tail a hb)).positive.le
      simpa [s,eq] using add_pos_of_pos_of_nonneg ha sum
  have total : p.S=s+p.last.length := by simp [Data.S,Data.axes,s]
  have ord : s<p.S := by linarith [(signed_last p h).positive]
  have pos := canonical_positive p h
  have rp : 0<p.penultimateLower := mul_pos (by norm_num : (0:ℝ)<2)
    (h.axialLower _ _ [] (before_penultimate p) pos.2.2.ne')
  have rprod := penultimate_product p h nonempty
  rw [smooth,one_mul,penBalance,ys,add_sub_cancel_left,←sq] at rprod
  have qprod := terminal_product p h
  rw [unit,one_mul,←endBalance,←sq] at qprod
  have cap := terminal_velocity_cap p h
  rw [←endBalance] at cap
  have time := retained_time_pressure p h zero unit
  rw [ys,(upper_positions p).2,←qprod] at time
  have vp := lt_of_lt_of_le (div_pos (add_pos h.horizon pos.1) (by linarith only [pos.1])) (time_length_bound p h)
  apply strict_ratio p.h (p.j2*p.Beta) s p.S p.penultimateLower p.q (1-p.alpha^2)
    h.horizon (charge_sign p h) hs ord rp h.terminal vp cap rprod qprod
  simpa only [add_sub_add_left_eq_sub] using time

#print axioms balanced_terminal_separation
end
end VacuumBlackHoles.SameSide.Chain
