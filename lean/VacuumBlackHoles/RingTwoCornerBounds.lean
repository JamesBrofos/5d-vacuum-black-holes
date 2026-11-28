import VacuumBlackHoles.RingTwoCornerSchur
import Mathlib.Algebra.QuadraticDiscriminant

/-! Consequences of the two-probe Schur form at the first two ordinary
nodes. The signed axial jump and signed inner time are native column readings. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Spin ProjectedSpin Finset

theorem first_pivots_ordered (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0 < d.rightAxes.length) :
    1 < upperWeight d 0 ∧ upperWeight d 0 < upperWeight d 1 := by
  obtain ⟨lu,ru⟩ := split_lattice_units d lat (by omega) right
  obtain ⟨lb,rb⟩ := extreme_balances d h bal (by omega) right
  obtain ⟨ps,_,pg,_⟩ := split_pressure_squares d h (by omega) right lu ru lb rb
  obtain ⟨xp,early,mult,localBal⟩ := first_interior_pressure d h lat left
  obtain ⟨e,rp⟩ := localBal bal
  rw [←e,←sq (upperWeight d 1)] at mult
  rw [firstDistance,(outer_positions d).1,sub_zero] at ps
  have press := (pressures_decreasing d h).2 (sub_pos.mpr early) (xp.trans early) (sub_lt_self _ xp)
  rw [←ps,←mult] at press
  exact ⟨pg,(sq_lt_sq₀ (zero_lt_one.trans pg).le (zero_lt_one.trans rp).le).mp press⟩

private theorem scalar_schur {P r z t β : ℝ} (pg : 1 < P) (rg : P < r)
    (form : ∀ u v : ℝ, (u-z*v)^2+v^2/(P-1) ≤ (u*β+v*t)^2+u^2/P+v^2/r) :
    1-1/P≤β^2 ∧ z^2+1/(P-1)-1/r≤t^2 ∧ 1-(P-1)/r≤z^2 ∧ z^2 < t^2 ∧ β*t*z < 0 ∧
    (t^2≤1 → 2 < P) := by
  let a := 1-1/P
  let b := z^2+1/(P-1)-1/r
  let A := β^2-a
  let B := t^2-b
  let C := β*t+z
  have pp : 0 < P := zero_lt_one.trans pg
  have rp : 0 < r := pp.trans rg
  have gp : 0 < P-1 := sub_pos.mpr pg
  have aq : 0 < a := sub_pos.mpr ((div_lt_one pp).mpr pg)
  have gt : 1/r < 1/(P-1) := one_div_lt_one_div_of_lt gp (by linarith only [rg])
  have bq : 0 < b := by dsimp [b];linarith only [gt,sq_nonneg z]
  have lower : a≤β^2 := by have f:=form 1 0;norm_num at f;dsimp only [a];simp only [one_div];linarith only [f]
  have second : b≤t^2 := by have f:=form 0 1;norm_num at f;dsimp only [b];simp only [one_div];linarith only [f]
  have an : 0≤A := sub_nonneg.mpr lower
  have bn : 0≤B := sub_nonneg.mpr second
  have bp := aq.trans_le lower
  have tp := bq.trans_le second
  have perpendicular := form t (-β)
  have hq : a*t^2+2*z*β*t+b*β^2≤0 := by
    dsimp only [a,b]
    have e : t*β+-β*t=0 := by ring
    rw [e] at perpendicular
    norm_num at perpendicular
    simp only [div_eq_mul_inv,one_mul] at perpendicular ⊢
    linarith only [perpendicular]
  have prod := mul_nonpos_of_nonneg_of_nonpos aq.le hq
  have det : a*b-z^2≤0 := by
    by_contra! gt
    nlinarith only [mul_pos gt bp,prod,sq_nonneg (a*t+z*β)]
  have identity : a*b-z^2=(1-(P-1)/r-z^2)/P := by dsimp only [a,b];field_simp;ring
  rw [identity] at det
  have sz : 1-(P-1)/r≤z^2 := by
    by_contra! small
    exact (div_pos (by linarith only [small]) pp).not_ge det
  have quad (x : ℝ) : 0≤A*(x*x)+(2*C)*x+B := by
    have f := form x 1
    norm_num at f
    dsimp only [A,B,C,a,b]
    simp only [div_eq_mul_inv,one_mul] at f ⊢
    linarith only [f]
  have disc := discrim_le_zero quad
  change (2*C)^2-4*A*B≤0 at disc
  have tight := mul_le_mul_of_nonneg_left (show B≤t^2 by dsimp only [B];linarith only [bq]) an
  have finish := mul_lt_mul_of_pos_right (show A < β^2 by dsimp only [A];linarith only [aq]) tp
  have sign : β*t*z < 0 := by dsimp only [C] at disc;nlinarith only [disc,tight,finish,sq_nonneg z]
  refine ⟨lower,second,sz,by dsimp only [b] at second;linarith only [second,gt],sign,?_⟩
  intro time
  have bound : 1/(P-1)≤P/r := by
    dsimp only [b] at second
    simp only [div_eq_mul_inv,one_mul] at sz second ⊢
    linarith only [sz,second,time]
  have bound' := (div_le_div_iff₀ gp rp).mp bound
  have large : P*1 < P*(P-1) := by linarith only [rg,bound']
  exact (by have f:=(mul_lt_mul_iff_right₀ pp).mp large;linarith only [f])

/-- On an aligned first finite axis both local jumps have fixed relative
sign, the time ratio strictly dominates the spatial ratio, and an inner
time square at most one forces the first outer residue above two. -/
theorem aligned_two_corner_bounds (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (aligned : (rodAt d 1).inv 2 2=0) :
    let P := upperWeight d 0
    let r := upperWeight d 1
    let z := firstSpatialJump d
    let t := firstInteriorTime d
    let β := d.L.upper.1
    1-1/P≤β^2 ∧ z^2+1/(P-1)-1/r≤t^2 ∧ 1-(P-1)/r≤z^2 ∧ z^2<t^2 ∧ β*t*z<0 ∧
      (t^2≤1 → 2 < P) := by
  have piv := first_pivots_ordered d h lat bal left right
  apply scalar_schur piv.1 piv.2
  intro u v
  simpa only [aligned,zero_mul,sub_zero] using two_corner_schur d h lat bal left right u v

/-- A transverse, nonunit-time first row is excluded by the integral
transverse winding once the smaller exterior time square is below one. -/
theorem first_alignment_of_short_time_nonempty (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (short : d.L.upper.1^2 < 1) : (rodAt d 1).inv 2 2=0 := by
  let a := (rodAt d 1).inv 2 2
  let P := upperWeight d 0
  obtain ⟨lu,ru⟩ := split_lattice_units d lat left right
  obtain ⟨lb,rb⟩ := extreme_balances d h bal left right
  obtain ⟨_,_,pg,_⟩ := split_pressure_squares d h left right lu ru lb rb
  have pp : 0 < P := zero_lt_one.trans pg
  have pos : 0 < P-1 := sub_pos.mpr pg
  have m := two_corner_schur_nonempty d h lat bal left right 1 0
  obtain ⟨ls,_,rows,_,_,_⟩ := lat
  obtain ⟨v,tail,order⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp (by omega : 0 < d.leftAxes.length))
  rw [order,List.map_cons] at rows
  cases ls with
  | nil => simp at rows
  | cons w rest =>
    have dir := congrFun (List.cons.inj rows).1 1
    have at1 : rodAt d 1=v := by simp [rodAt,rods,GeneralTransfer.Data.finite,order]
    have val : a=(w.second:ℝ) := by change (rodAt d 1).inv 2 2=_;rw [at1];exact dir
    change (1-firstSpatialJump d*0)^2+(0-a*(1-firstSpatialJump d*0))^2/(P-1)≤_ at m
    simp only [mul_zero,sub_zero,one_pow,mul_one,zero_sub,neg_sq,one_mul,zero_mul,add_zero,zero_pow (by decide : 2≠0),
      zero_div] at m
    have co : (w.second:ℝ)^2 < 1 := by
      have cap : a^2/(P-1) < 1/P := by linarith only [m,short]
      have cross := (div_lt_div_iff₀ pos pp).mp cap
      rw [val] at cross
      by_contra! high
      have prod := mul_le_mul_of_nonneg_right high pp.le
      linarith only [cross,prod]
    have int : w.second^2 < 1 := by exact_mod_cast co
    have zero : w.second=0 := by by_contra ne;have f:=sq_pos_of_ne_zero ne;omega
    change a=0;rw [val,zero];norm_num

theorem first_alignment_of_short_time (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (short : d.L.upper.1^2 < 1) : (rodAt d 1).inv 2 2=0 :=
  first_alignment_of_short_time_nonempty d h lat bal (by omega) right short

#print axioms first_alignment_of_short_time_nonempty
#print axioms first_pivots_ordered
#print axioms aligned_two_corner_bounds
#print axioms first_alignment_of_short_time
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
