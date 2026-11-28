import VacuumBlackHoles.RingFirstInteriorShiftCost

/-! The entire first-axis spin tail is read with the same native time
sign used in the removable square. No division by a tail mass or by a
spin occurs. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstInteriorShift
noncomputable section
open GeneralTransfer SameSide FirstTurn SpatialPeriod ProjectedSpin Spin ReturningRow Finset

private theorem tail_spin {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d)
    (alignment : (rodAt d 1).inv 2 2=0) :
    (∑i∈firstTailIndices d,(d.B-position d i)*upperWeight d i*upperCol d i 0 0*upperCol d i 1 2)=
      (rodAt d 1).inv 2 1*d.j1-(d.B-position d 1)*upperWeight d 1*firstInteriorTime d := by
  let S := range d.corners.length
  let I := firstTailIndices d
  let N := d.firstPart.length
  let f := fun i => (d.B-position d i)*upperWeight d i*upperCol d i 0 0*upperCol d i 1 2
  have bound : 1<d.corners.length := by rw [corner_count];omega
  have tot := (finite_spin_moment d h [] p.A (p.C::p.tail) (by simpa using p.order)).2
  rw [←p.positions.2.1] at tot
  simp only [momentum,alignment,zero_mul,add_zero] at tot
  have full : (∑i∈S,f i)=(rodAt d 1).inv 2 1*d.j1 := by
    rw [←tot]
    exact sum_congr rfl (fun i _ => by dsimp only [f,position,distance,List.length_nil,Nat.zero_add];ring)
  have member : 1∈S := mem_range.mpr bound
  have subset : I⊆S.erase 1 := by
    intro i hi; obtain ⟨mem,early,_⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨early.ne',mem_of_mem_erase mem⟩
  have reduce := sum_subset (f:=f) subset (by
    intro i hi absent
    have it := mem_range.mp (mem_of_mem_erase hi)
    have notOne := ne_of_mem_erase hi
    rcases Nat.eq_zero_or_pos i with rfl|pos
    · dsimp only [f];rw [upper_outside d 0 1 2 (by decide),mul_zero]
    have late : N< i := by
      by_contra! before
      exact absent (mem_filter.mpr ⟨mem_erase.mpr ⟨pos.ne',mem_range.mpr it⟩,by omega,before⟩)
    rcases (show N+1≤ i by omega).eq_or_lt with eq|after
    · subst i
      have ep : position d (N+1)=d.B := by dsimp only [position,N];rw [node_horizon_upper];rfl
      simp [f,ep]
    · simp [f,HorizonRow.later_time_zero d h it after])
  have head : f 1=(d.B-position d 1)*upperWeight d 1*firstInteriorTime d := by
    simp [f,firstInteriorTime,upper_own d h 1 bound]
  rw [←add_sum_erase _ _ member,←reduce,head] at full
  change (∑i∈I,f i)=_
  linarith only [full]

/-- Signed local Cauchy with every intervening ordinary and lower-horizon
time mass. The factor from the first rod orientation is retained. -/
theorem local_shifted_cauchy {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d)
    (unit : ((rodAt d 1).inv 2 1)^2=1) (alignment : (rodAt d 1).inv 2 2=0) :
    (firstTailMass d-firstInteriorTime d*(rodAt d 1).inv 2 1*(d.j1-firstSpinReading d))^2 ≤
      (d.A-position d 1)*firstTailMass d*cost d := by
  let I := firstTailIndices d
  let w := fun i => (d.B-position d i)*upperWeight d i
  let t := firstInteriorTime d
  let a := fun i => upperCol d i 0 0
  let b := fun i => upperCol d i 1 2
  let g := fun i => a i-t*b i
  let s := position d 1
  let l := d.A-s
  let c := (rodAt d 1).inv 2 1
  have wn (i : ℕ) (hi : i∈I) : 0≤w i := by
    obtain ⟨_,xa,wp⟩ := tail_positions d h hi
    have gap : d.A≤d.B := le_add_of_nonneg_right h.horizon.le
    exact mul_nonneg (sub_nonneg.mpr (xa.trans gap)) wp.le
  have mass : (∑i∈I,w i*(a i)^2)=firstTailMass d := rfl
  have mn := sum_nonneg (s:=I) (fun i hi => mul_nonneg (wn i hi) (sq_nonneg (a i)))
  rw [mass] at mn
  have spin := tail_spin p h alignment
  change (∑i∈I,w i*a i*b i)=c*d.j1-(d.B-s)*upperWeight d 1*t at spin
  have m : c*(d.j1-firstSpinReading d)=c*d.j1-(d.B-s)*upperWeight d 1*t := by
    change c*(d.j1-c*((d.B-s)*upperWeight d 1*t))=_
    linear_combination -((d.B-s)*upperWeight d 1*t)*unit
  have mix : (∑i∈I,w i*a i*g i)=firstTailMass d-t*c*(d.j1-firstSpinReading d) := by
    calc _=(∑i∈I,w i*(a i)^2)-t*(∑i∈I,w i*a i*b i) := by
              simp only [mul_sum,←sum_sub_distrib]
              exact sum_congr rfl (fun i _ => by dsimp only [g];ring)
         _ = _ := by rw [mass,spin,←m];ring
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (fun i hi => mul_nonneg (wn i hi) (sq_nonneg (a i)))
    (fun i hi => mul_nonneg (wn i hi) (sq_nonneg (g i)))
    (r:=fun i => w i*a i*g i) (fun i _ => le_of_eq (by ring))
  have norm : (∑i∈I,w i*(g i)^2) ≤ l*cost d := by
    unfold cost
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨si,xa,wp⟩ := tail_positions d h hi
    have den := sub_pos.mpr si
    have lim : position d i-s≤l := by dsimp only [l];linarith only [xa]
    have frac : (1:ℝ) ≤ l/(position d i-s) := (le_div_iff₀ den).mpr (by simpa only [one_mul] using lim)
    have add := le_mul_of_one_le_left (mul_nonneg (wn i hi) (sq_nonneg (g i))) frac
    refine add.trans_eq ?_
    dsimp only [w,g,t,a,b,square,s];ring
  rw [mass,mix] at cs
  exact cs.trans ((mul_le_mul_of_nonneg_left norm mn).trans_eq (by dsimp only [l,s];ring))

private theorem complete_square {X b A : ℝ} (xn : 0≤X) (bn : 0≤b) (bound : (X+A)^2≤X*b) :
    A≤b/4 := by
  rcases xn.eq_or_lt with h|hp
  · rw [←h] at bound
    norm_num at bound
    linarith only [bound,bn]
  · by_contra! large
    nlinarith only [bound,mul_pos hp (by linarith only [large] : 0<4*A-b),sq_nonneg (X-A)]

/-- Completing the local square bounds the error of the interior reading
for either generator orientation and either sign of the time ratio. -/
theorem first_shifted_reading {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d)
    (lat : AdmissibleLattice d) (bal : d.Balanced) (right : 0<d.rightAxes.length)
    (smaller : upperWeight d 0≤lowerWeight d (lastRightSite d)) (large : 1≤|firstInteriorTime d|) :
    |firstSpinReading d|-|d.j1| < |firstSpinReading d|^2/2 := by
  let s := position d 1
  let l := d.A-s
  let m := (d.B-s)*upperWeight d 1
  let r := upperWeight d 1
  let t := firstInteriorTime d
  let c := (rodAt d 1).inv 2 1
  let F := firstSpinReading d
  have left : 0<d.leftAxes.length := by have := p.size;omega
  have unit := left_lattice_unit d lat left
  have align := smaller_first_generator d h lat bal left right smaller
  have ⟨_,sA,prod,br⟩ := first_interior_pressure d h lat p.size
  obtain ⟨lr,rg⟩ := br bal
  rw [←lr,←sq] at prod
  have rpos : 0<r := zero_lt_one.trans rg
  have lp : 0<l := sub_pos.mpr sA
  have ab : d.A<d.B := lt_add_of_pos_right _ h.horizon
  have len : l<d.B-s := by dsimp only [l];linarith only [ab]
  have mp : 0<m := mul_pos (sub_pos.mpr (sA.trans ab)) rpos
  have tc : |c|=1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa only [sq_abs,one_pow] using unit
  have absF : |F|=m*|t| := by
    change |c*((d.B-s)*upperWeight d 1*t)|=_
    rw [abs_mul,tc,one_mul,abs_mul,abs_of_pos mp]
  have Fl : (t*c)*F=|t| *|F| := by
    rw [absF]
    change t*c*(c*(m*t))=_
    rw [show |t| *(m*|t|)=m*|t|^2 by ring,sq_abs]
    linear_combination (m*t^2)*unit
  have fm : m^2≤|F|^2 := by
    rw [absF];exact pow_le_pow_left₀ mp.le (le_mul_of_one_le_right mp.le large) 2
  have e : 1<l*r^2 := by
    have b := (pressures_lower d h l lp).2
    change r^2=leftPressure d l at prod
    rw [←prod] at b
    have w := mul_le_mul_of_nonneg_left b lp.le
    have eq : l*(1+1/l)=l+1 := by field_simp
    rw [eq] at w;linarith only [w,lp]
  have lr2 : l<(l*r)^2 := by nlinarith only [mul_lt_mul_of_pos_left e lp]
  have lrM : (l*r)^2≤m^2 := pow_le_pow_left₀ (mul_pos lp rpos).le
    (mul_le_mul_of_nonneg_right len.le rpos.le) 2
  have lv : l< |F|^2 := lr2.trans_le (lrM.trans fm)
  have scaled : t^2*(l*r)^2≤|F|^2 := by
    rw [absF,mul_pow m |t|,sq_abs]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left lrM (sq_nonneg t)
  have cap := mul_lt_mul_of_pos_left (cost_bound p h lat bal right smaller large) lp
  have short : l*cost d < 2*|F|^2 := by
    change l*cost d < l*(1+t^2*l*r^2) at cap
    nlinarith only [cap,scaled,lv]
  have cs := local_shifted_cauchy p h unit align
  have mn := (spin_reading_differences d h p.size right unit align).1
  have co : (t*c)*(F-d.j1)≤l*cost d/4 := by
    apply complete_square (X:=firstTailMass d) mn (mul_nonneg lp.le (cost_nonneg d h))
    change (firstTailMass d-t*c*(d.j1-F))^2≤l*firstTailMass d*cost d at cs
    linarith only [cs]
  have aj : t*c*d.j1≤|t| *|d.j1| := by simpa only [abs_mul,tc,mul_one] using le_abs_self (t*c*d.j1)
  rw [mul_sub,Fl] at co
  by_contra! high
  change |F|^2/2≤|F|-|d.j1| at high
  have nn : 0≤|F|-|d.j1| := (by positivity : 0≤|F|^2/2).trans high
  have inc := le_mul_of_one_le_left nn large
  nlinarith only [co,aj,high,short,inc]

#print axioms local_shifted_cauchy
#print axioms first_shifted_reading
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstInteriorShift
