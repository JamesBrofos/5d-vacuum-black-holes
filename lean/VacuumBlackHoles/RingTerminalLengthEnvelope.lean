import VacuumBlackHoles.RingTerminalPressureSeparation

/-! The last two native coordinates fit strictly inside a single length
interval after rescaling by the terminal pressure. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix

theorem pressure_length_envelope (h γ s S r q : ℝ) (hh : 0<h) (sg : 0≤γ) (hs : 0<s) (ord : s<S)
    (rp : 0<r) (qb : 1<q) (r2 : r^2=SixSpin.pressure h γ s) (q2 : q^2=SixSpin.pressure h γ S)
    (terminal : 1+(h+s)/(h+S)*r<q) :
    let Y:=h+s
    let Z:=h+S
    let L:=1-1/q
    2*L*(Z*q)<1-Y/Z ∧ 2*(Y*r)<1-Y/Z := by
  let Y:=h+s
  let Z:=h+S
  let y:=1/q
  let L:=1-y
  let C:=Z*q
  let c:=Y*r
  have qp:=zero_lt_one.trans qb
  have sp:=hs.trans ord
  have yp : 0<Y:=add_pos hh hs
  have zp : 0<Z:=add_pos hh sp
  have cp : 0<C:=mul_pos zp qp
  have cpos : 0<c:=mul_pos yp rp
  have yp' : 0<y:=one_div_pos.mpr qp
  have lp : 0<L:=sub_pos.mpr ((div_lt_one qp).mpr qb)
  have cy : C*y=Z := by unfold C y;field_simp [qp.ne']
  have cmp : c<C*L := by
    change 1+Y/Z*r<q at terminal
    have e:=mul_lt_mul_of_pos_left terminal zp
    field_simp [zp.ne'] at e
    unfold L;rw [mul_sub,mul_one,cy];dsimp [C,c];linarith only [e]
  have diff := (SixSpin.pressure_identities h γ s S r q hh hs ord r2 q2).1
  change C^2-c^2=(S-s)*(1+Z+Y-h*(h+γ)/(s*S)) at diff
  have pos:=mul_pos (sub_pos.mpr ord) (div_pos (mul_pos hh (add_pos_of_pos_of_nonneg hh sg)) (mul_pos hs sp))
  have yz : Z-Y=S-s := by unfold Z Y;ring
  have diff' : C^2-c^2-(Z^2-Y^2)<Z-Y := by
    nlinarith only [diff,pos,yz,congrArg (fun x:ℝ=>x*(Z+Y)) yz]
  have gap:=mul_pos (sub_pos.mpr cmp) (add_pos (mul_pos cp lp) cpos)
  have gl : C^2*(1-y^2-L^2)<Z-Y := by rw [←cy] at diff';nlinarith only [diff',gap,sq_nonneg Y,cy]
  have scalar : 1-y^2-L^2=2*y*L := by unfold L;ring
  rw [scalar] at gl
  change 2*L*C<1-Y/Z ∧ 2*c<1-Y/Z
  have first : 2*L*C<1-Y/Z := by
    rw [lt_sub_iff_add_lt]
    apply (mul_lt_mul_iff_left₀ zp).mp
    rw [add_mul,div_mul_cancel₀ Y zp.ne',one_mul,←cy]
    nlinarith only [gl,cy]
  exact ⟨first,by linarith only [cmp,first]⟩

/-- Only the final two ordinary corners impose balance. Their predecessor
list can have any length and all of its ordinary corners may be unbalanced. -/
theorem native_length_envelope (p : Data) (h : Signed p) (nonempty : p.inner≠[])
    (zero : p.m=0) (unit : p.t^2=1) (endBalance : p.q=p.u)
    (penBalance : -2*leftResidue p.beforePenultimate p.penultimate [p.terminal]=p.penultimateLower)
    (smooth : (axisCross p.penultimate.left.toFrame p.last.toFrame)^2=1) :
    1<p.q ∧ 0<p.penultimateLower ∧ p.q/p.penultimateLower<1-1/p.q ∧
    p.Y/p.Z<(p.q-1)/p.penultimateLower ∧
    2*(1-1/p.q)*(p.Z*p.q)<1-p.Y/p.Z ∧ 2*(p.Y*p.penultimateLower)<1-p.Y/p.Z := by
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
  have sep:=balanced_terminal_separation p h nonempty zero unit endBalance penBalance smooth
  have cmp:=penultimate_comparison p h zero unit
  have qb : 1<p.q := by linarith only [cmp,mul_pos (div_pos pos.2.2 pos.2.1) rp]
  have u : p.Y/p.Z<(p.q-1)/p.penultimateLower := (lt_div_iff₀ rp).mpr (by linarith only [cmp])
  refine ⟨qb,rp,sep,u,?_⟩
  rw [ys,(upper_positions p).2] at cmp ⊢
  exact pressure_length_envelope p.h (p.j2*p.Beta) s p.S p.penultimateLower p.q h.horizon
    (charge_sign p h) hs ord rp qb rprod qprod cmp

#print axioms native_length_envelope
end
end VacuumBlackHoles.SameSide.Chain
