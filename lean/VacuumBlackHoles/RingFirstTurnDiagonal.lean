import VacuumBlackHoles.RingFirstTurnMoment
import VacuumBlackHoles.RingFirstTurnPressure
import VacuumBlackHoles.RingTwoCornerBounds

/-! Discreteness of the second finite generator and orientation of its
spatial jump on an arbitrary smaller-side list. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
noncomputable section
open SameSide GeneralTransfer PublishedGeometry SpatialPeriod Spin ProjectedSpin
namespace Sites
variable {d : GeneralTransfer.Data} (p : Sites d)

theorem units (lat : AdmissibleLattice d) (aligned : p.A.inv 2 2=0) :
    p.k^2=1 ∧ p.t^2=1 ∧ ∃ b : ℤ, p.c=(b:ℝ) := by
  have n := p.size
  have u := left_lattice_unit d lat (by omega)
  rw [p.positions.2.1] at u
  obtain ⟨ls,_,rows,_,chain,_⟩ := lat
  rw [p.order] at rows
  rcases ls with _|⟨a,_|⟨b,rest⟩⟩ <;> try simp at rows
  have first : direction p.A=a.vector := rows.1
  have next : direction p.C=b.vector := rows.2.1
  have kInt : p.k=(a.first:ℝ) := congrFun first 0
  have aSecond : a.second=0 := by
    have v : p.A.inv 2 2=(a.second:ℝ) := congrFun first 1
    rw [aligned] at v; exact_mod_cast v.symm
  have cInt : p.C.inv 2 1=(b.first:ℝ) := congrFun next 0
  have tInt : p.t=(b.second:ℝ) := congrFun next 1
  have one : (a.determinant b).natAbs=1 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).1
  rw [PrimitiveAxis.determinant,aSecond,zero_mul,sub_zero,Int.natAbs_mul] at one
  have bu : b.second.natAbs=1 := Nat.dvd_one.mp (one ▸ dvd_mul_left _ _)
  refine ⟨u,?_,b.second*b.first*a.first,?_⟩
  · rw [tInt]
    rcases Int.natAbs_eq_natAbs_iff.mp (show b.second.natAbs=(1:ℤ).natAbs from bu) with q|q <;> norm_num [q]
  · simp [c,tInt,cInt,kInt]

/-- Quantization forces a diagonal generator once the measured time jump is
less than one. All spatial signs are left in their stored native frames. -/
theorem diagonal_jump (h : Signed d) (lat : AdmissibleLattice d) (bal : d.Balanced)
    (right : 0 < d.rightAxes.length) (aligned : p.A.inv 2 2=0)
    (small : (firstInteriorTime d)^2 ≤ 1) (mass : d.A*(upperWeight d 0-1) < 1) :
    p.c^2=1 ∧ 1/2 < |p.z| ∧ (p.c-p.z)^2=(1-|p.z|)^2 ∧ p.z^2 < (firstInteriorTime d)^2 := by
  let P := upperWeight d 0
  let r := upperWeight d 1
  have n := p.size
  have al : (rodAt d 1).inv 2 2=0 := p.positions.2.1 ▸ aligned
  obtain ⟨ua,uc,b,bInt⟩ := p.units lat aligned
  have col := (p.local_columns h ua aligned uc).1
  have zEq : firstSpatialJump d=p.z := by simp [firstSpatialJump,col]
  have base := aligned_two_corner_bounds d h lat bal n right al
  have zz : p.z^2<(firstInteriorTime d)^2 := zEq ▸ base.2.2.2.1
  have z1 : |p.z|<1 := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp
    (by simpa only [sq_abs,one_pow] using zz.trans_le small)
  obtain ⟨lb,rb⟩ := extreme_balances d h bal (by omega) right
  obtain ⟨_,ru⟩ := split_lattice_units d lat (by omega) right
  have lu := left_lattice_unit d lat (by omega)
  obtain ⟨head,_,pg,_⟩ := split_pressure_squares d h (by omega) right lu ru lb rb
  rw [firstDistance,(outer_positions d).1,sub_zero] at head
  obtain ⟨s0,sd,press,bs⟩ := first_interior_pressure d h lat n
  rw [p.nodes.2] at s0 sd press
  obtain ⟨b1,_⟩ := bs bal
  rw [←b1,←sq] at press
  have rg : P < r := (first_pivots_ordered d h lat bal n right).2
  have pp : 0 < P := zero_lt_one.trans pg
  have ys : p.s < d.B := sd.trans (lt_add_of_pos_right _ h.horizon)
  have lp : 0 < (d.A-p.s)*(d.B-p.s) := mul_pos (sub_pos.mpr sd) (sub_pos.mpr ys)
  have compare := pressure_difference_pos d h s0 sd pp mass head press
  have stronger : r*((d.A-p.s)*(d.B-p.s)) < P*d.A*d.B-p.s^2 := by
    apply (mul_lt_mul_iff_right₀ pp).mp
    have rpos : 0 < r := pp.trans rg
    nlinarith only [compare,mul_pos (mul_pos rpos (sub_pos.mpr rg)) lp]
  have contraction := p.affine_contraction h ua aligned uc lb b1
  have sgn : 0 < 1-p.z^2 := sub_pos.mpr (zz.trans_le small)
  have force : (p.c-p.z)^2 < p.z^2 := by
    by_contra! no
    have rightpos := mul_nonneg (pp.trans rg).le lp.le
    change (P*d.A*d.B-p.s^2)*(1-p.z^2) ≤ r*(d.A-p.s)*(d.B-p.s)*(1-(p.c-p.z)^2) at contraction
    nlinarith only [mul_pos (sub_pos.mpr stronger) sgn,
      mul_nonneg rightpos (sub_nonneg.mpr no),contraction]
  have bound : |p.c-p.z| < |p.z| := (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa only [sq_abs] using force)
  have bAbs : |(b:ℝ)| < 2 := by
    have tr := abs_add_le (p.c-p.z) p.z
    rw [sub_add_cancel] at tr
    rw [←bInt]
    linarith only [tr,bound,z1]
  have azInt : |b| < 2 := by exact_mod_cast bAbs
  have bn : b≠0 := by intro q;rw [bInt,q,Int.cast_zero,zero_sub,neg_sq] at force;exact (lt_irrefl _ force)
  have bs : b=1 ∨ b= -1 := by rw [abs_lt] at azInt; omega
  rw [bInt] at force ⊢
  rcases bs with q|q
  · rw [q,Int.cast_one] at force ⊢
    have pos : 1/2 < p.z := by nlinarith only [force]
    rw [abs_of_pos (by linarith only [pos])]
    exact ⟨by norm_num,pos,rfl,zz⟩
  · rw [q,Int.cast_neg,Int.cast_one] at force ⊢
    have neg : p.z < -(1/2) := by nlinarith only [force]
    rw [abs_of_neg (by linarith only [neg])]
    exact ⟨by norm_num,by linarith only [neg],by ring,zz⟩

end Sites
#print axioms Sites.diagonal_jump
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstTurn
