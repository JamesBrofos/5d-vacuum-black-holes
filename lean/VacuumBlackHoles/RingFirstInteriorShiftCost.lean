import VacuumBlackHoles.RingFirstInteriorShiftValue
import VacuumBlackHoles.RingFirstTurnPressure
import VacuumBlackHoles.RingSmallerExteriorOrdering

/-! Distance-weighted shifted costs at the second ordinary node. Every
ordinary pole on the opposite side contributes its actual angular square. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.FirstInteriorShift
noncomputable section
open GeneralTransfer SameSide FirstTurn SpatialPeriod ProjectedSpin Spin ReturningRow Finset

def position (d : GeneralTransfer.Data) (i : ℕ) := (nodeAt d i).atY

def square (d : GeneralTransfer.Data) (i : ℕ) :=
  upperWeight d i*(upperCol d i 0 0-firstInteriorTime d*upperCol d i 1 2)^2

def cost (d : GeneralTransfer.Data) :=
  ∑ i∈firstTailIndices d, (d.B-position d i)/(position d i-position d 1)*square d i

def remote (d : GeneralTransfer.Data) :=
  ∑ i∈rightOrdinary d, (position d i-d.B)/(position d i-position d 1)*firstSquare d i

theorem tail_positions (d : GeneralTransfer.Data) (h : Signed d) {i : ℕ} (hi : i∈firstTailIndices d) :
    position d 1 < position d i ∧ position d i ≤ d.A ∧ 0 < upperWeight d i := by
  obtain ⟨member,ip,small⟩ := mem_filter.mp hi
  have it := mem_range.mp (mem_of_mem_erase member)
  have high := horizon_index_lt d
  refine ⟨ordered d h 1 i it ip,?_,ordinary_weight End.left d h i it (by change i≠d.firstPart.length+1; omega)⟩
  rcases small.lt_or_eq with early|eq
  · have strict := ordered d h i d.firstPart.length (by omega) early
    simpa only [position,node_horizon_lower,GeneralTransfer.Data.horizonLower] using strict.le
  · rw [eq,position,node_horizon_lower];rfl

theorem cost_nonneg (d : GeneralTransfer.Data) (h : Signed d) : 0≤cost d := by
  apply sum_nonneg
  intro i hi
  obtain ⟨small,early,wp⟩ := tail_positions d h hi
  have gap : d.A < d.B := lt_add_of_pos_right _ h.horizon
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr (early.trans gap.le)) (sub_nonneg.mpr small.le))
    (mul_nonneg wp.le (sq_nonneg _))

private theorem source_first (d : GeneralTransfer.Data) (h : Signed d) :
    shiftedSource d 0 0 0=lowerWeight d 0*(firstInteriorTime d)^2-upperWeight d 0*d.L.upper.1^2 := by
  have N : 0<d.corners.length := by rw [corner_count];omega
  rw [square_source,lower_outside d 0 0 0 (by decide),lower_own d h 0 N,
    upper_outside d 0 1 2 (by decide),(initial_shift d h).1]
  ring

private theorem source_later (d : GeneralTransfer.Data) (i : ℕ) (early : 1≤ i) :
    shiftedSource d i 0 0= -square d i := by
  rw [square_source,lower_outside d i 0 0 (Nat.zero_le _),lower_outside d i 1 2 early]
  simp [square]

private theorem source_zeroth {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d)
    (unit : ((rodAt d 1).inv 2 1)^2=1) (aligned : (rodAt d 1).inv 2 2=0) :
    (∑i∈range d.corners.length,shiftedSource d i 0 0)=1+(firstInteriorTime d)^2 := by
  let S := range d.corners.length
  let t := firstInteriorTime d
  let u := fun i => upperCol d i 0 0
  let a := fun i => upperCol d i 1 2
  let b := fun i => lowerCol d i 1 2
  have tt := (exterior_moments End.left d h).1
  change (∑ i∈S,upperWeight d i*(u i)^2)= -1 at tt
  have ta := (finite_spin_moment d h [] p.A (p.C::p.tail) (by simpa using p.order)).1
  change (∑i∈S,upperWeight d i*u i*a i)=0 at ta
  have ax := (first_axis_axial d h (by have k := p.size;omega))
  have norm := axial_pair_sum d h (a:=1) le_rfl (by rw [corner_count];omega) ax ax
  change (∑ i∈S, HorizonRow.pair d 1 1 i)=_ at norm
  simp only [HorizonRow.pair,←sq,sum_sub_distrib,unit,aligned,zero_pow (by decide : 2≠0),sub_zero] at norm
  change (∑i∈S,lowerWeight d i*(b i)^2)-(∑i∈S,upperWeight d i*(a i)^2)=1 at norm
  have parts : (∑i∈S,shiftedSource d i 0 0)=
      t^2*((∑i∈S,lowerWeight d i*(b i)^2)-(∑i∈S,upperWeight d i*(a i)^2))-
        (∑i∈S,upperWeight d i*(u i)^2)+2*t*(∑i∈S,upperWeight d i*u i*a i) := by
    simp only [mul_sub,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [square_source,lower_outside d i 0 0 (Nat.zero_le _)]
    dsimp only [u,a,b,t];ring
  rw [parts,norm,tt,ta];ring

/-- Eliminate the upper horizon residue between the finite value and
the zeroth moment. The two different initial pivots remain measured. -/
theorem cost_identity {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d)
    (unit : ((rodAt d 1).inv 2 1)^2=1) (alignment : (rodAt d 1).inv 2 2=0) :
    let s := position d 1
    let t := firstInteriorTime d
    cost d=1+t^2-d.B/s*(lowerWeight d 0*t^2-upperWeight d 0*d.L.upper.1^2)+
      (d.B-s)*(value d-1)+t^2*remote d := by
  let S := range d.corners.length
  let x := position d
  let s := x 1
  let t := firstInteriorTime d
  let v := fun i => shiftedSource d i 0 0
  let f := fun i => (d.B-x i)/(x i-s)*(-v i)
  have N : 1<d.corners.length := by rw [corner_count];omega
  have one : 1∈S := mem_range.mpr N
  have zero : 0∈S := mem_range.mpr (by omega)
  have v1 : v 1=0 := by dsimp only [v];rw [at_shift d h];rfl
  have val : value d=1+∑i∈S.erase 1,v i/(s-x i) := by
    unfold value regular
    rw [Matrix.add_apply,Matrix.sum_apply]
    simp only [Matrix.smul_apply,smul_eq_mul]
    change 1+_=1+_
    congr 1
    apply sum_congr rfl
    intro i _
    dsimp only [s,x,v,position];ring
  have sum : (∑i∈S,f i)=(d.B-s)*(value d-1)+(1+t^2) := by
    have keep := source_zeroth p h unit alignment
    change (∑i∈S,v i)=1+t^2 at keep
    rw [←keep,←add_sum_erase _ _ one,show f 1=0 by simp [f,v1],zero_add,val,add_sub_cancel_left,
      ←add_sum_erase S v one,v1,zero_add,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have ne := strictly_ordered d h (mem_range.mp (mem_of_mem_erase hi)) N (ne_of_mem_erase hi)
    change x i≠s at ne
    dsimp only [f]
    field_simp [sub_ne_zero.mpr ne,sub_ne_zero.mpr ne.symm];ring
  have I : firstTailIndices d=S.filter (fun i => 1< i ∧ i≤d.firstPart.length) := by
    ext i;simp only [firstTailIndices,mem_filter,mem_erase,mem_range,S];omega
  have D : rightOrdinary d=S.filter (d.firstPart.length+1<·) := rfl
  let near := fun i => (d.B-x i)/(x i-s)*square d i
  let distant := fun i => (x i-d.B)/(x i-s)*firstSquare d i
  have nears : (∑i∈S, if 1< i ∧ i≤d.firstPart.length then near i else 0)=cost d := by
    simp only [cost,I,sum_filter,near,x,s]
  have fars : (∑i∈S, if d.firstPart.length+1< i then distant i else 0)=remote d := by
    simp only [remote,D,sum_filter,distant,x,s]
  have split : (∑i∈S,f i)=d.B/s*v 0+cost d-t^2*remote d := by
    rw [←nears,←fars,←show (∑i∈S, if i=0 then d.B/s*v 0 else 0)=d.B/s*v 0 from by simp [zero],
      mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have it := mem_range.mp hi
    rcases Nat.eq_zero_or_pos i with rfl|ip
    · simp [f,x,position,(outer_positions d).1];ring
    rcases (show 1≤ i by omega).eq_or_lt with eq|later
    · subst i;simp [f,v1]
    by_cases small : i≤d.firstPart.length
    · have ne : ¬d.firstPart.length+1< i := by omega
      simp [f,v,source_later d i later.le,later,small,ne,ip.ne',near]
    · rcases (show d.firstPart.length+1≤ i by omega).eq_or_lt with eq|far
      · subst i
        have ep : x (d.firstPart.length+1)=d.B := by dsimp only [x,position];rw [node_horizon_upper];rfl
        simp [f,ep,small]
      · have time := HorizonRow.later_time_zero d h it far
        simp [f,v,source_later d i later.le,square,time,firstSquare,distant,small,far,ip.ne',t]
        ring
  have head : v 0=lowerWeight d 0*t^2-upperWeight d 0*d.L.upper.1^2 := source_first d h
  rw [head] at split
  change cost d=1+t^2-d.B/s*(lowerWeight d 0*t^2-upperWeight d 0*d.L.upper.1^2)+(d.B-s)*(value d-1)+t^2*remote d
  linarith only [sum,split]

private theorem remote_bound {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d)
    (lat : AdmissibleLattice d) (unit : ((rodAt d 1).inv 2 1)^2=1) (alignment : (rodAt d 1).inv 2 2=0)
    (right : 0<d.rightAxes.length) :
    remote d≤(d.Z-d.B)/(d.Z-position d 1)*(lowerWeight d 0-1) := by
  let s := position d 1
  let z := lastRightSite d
  have left : 0<d.leftAxes.length := by have := p.size;omega
  have sA := (first_interior_pressure d h lat p.size).2.1
  have ab : d.A<d.B := lt_add_of_pos_right _ h.horizon
  have zB := (split_locations d h left right).2.2.2
  rw [(outer_positions d).2] at zB
  have sz := (sA.trans ab).trans zB
  have coef : 0≤(d.Z-d.B)/(d.Z-s) := div_nonneg (sub_pos.mpr zB).le (sub_pos.mpr sz).le
  have norm := (opposite_angular_budgets d h left unit alignment).2
  have upper := mul_le_mul_of_nonneg_left norm coef
  apply le_trans _ upper
  unfold remote
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have ⟨member,late⟩ := mem_filter.mp hi
  have it := mem_range.mp member
  let x := position d i
  have xb : d.B<x := by
    have ord := ordered d h (d.firstPart.length+1) i it late
    simpa only [x,position,node_horizon_upper,GeneralTransfer.Data.horizonUpper] using ord
  have iz : i≤z := by dsimp only [z,lastRightSite];rw [corner_count] at it;omega
  have xz : x≤d.Z := by
    rcases iz.lt_or_eq with early|eq
    · have iz' : z<d.corners.length := by dsimp [z,lastRightSite];rw [corner_count];omega
      simpa only [x,position,z,(outer_positions d).2] using (ordered d h i z iz' early).le
    · change (nodeAt d i).atY≤d.Z
      rw [eq,(outer_positions d).2]
  have frac : (x-d.B)/(x-s)≤(d.Z-d.B)/(d.Z-s) := by
    apply (div_le_div_iff₀ (sub_pos.mpr ((sA.trans ab).trans xb)) (sub_pos.mpr sz)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr xz) (sub_nonneg.mpr (sA.trans ab).le)]
  have wp := ordinary_weight End.left d h i it (by change i≠d.firstPart.length+1;omega)
  exact mul_le_mul_of_nonneg_right frac (mul_nonneg wp.le (sq_nonneg _))

/-- The last time atom alone pays the upper bound for all remote angular
squares in the shifted norm, with arbitrary further poles on both sides. -/
theorem pressure_reserve {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d)
    (lat : AdmissibleLattice d) (bal : d.Balanced) (right : 0<d.rightAxes.length)
    (smaller : upperWeight d 0≤lowerWeight d (lastRightSite d)) :
    1+(d.Z-d.B)/(d.Z-position d 1)*(lowerWeight d 0-1) <
      (d.A-position d 1)*(upperWeight d 1)^2 := by
  let s := position d 1
  let z := lastRightSite d
  let Q := lowerWeight d z
  let alpha := d.right.lower.1
  have left : 0<d.leftAxes.length := by have := p.size;omega
  have ⟨_,sA,pr,b⟩ := first_interior_pressure d h lat p.size
  have ⟨lr,_⟩ := b bal
  rw [←lr,←sq] at pr
  have lb := (extreme_balances d h bal left right).1
  have bounds := smaller_exterior_bounds d h lat bal left right smaller
  have big : 1 < alpha^2 := by
    simpa only [one_pow,sq_abs] using (sq_lt_sq₀ zero_le_one (abs_nonneg _)).mpr bounds.2.2.2
  have qp : 0<Q := by have seven := bounds.2.2.1;change 7<Q at seven;linarith only [seven]
  have ab : d.A<d.B := lt_add_of_pos_right _ h.horizon
  have zB := (split_locations d h left right).2.2.2
  rw [(outer_positions d).2] at zB
  have zA := ab.trans zB
  have sz : s<d.Z := (sA.trans ab).trans zB
  have it : z<d.corners.length := by dsimp [z,lastRightSite];rw [corner_count];omega
  have zj : d.Z ∈ rightTimeNodes d := by
    have member := (node_parts d h _ _ _ (cutAt d z it)).1
    rw [(outer_positions d).2] at member
    exact mem_filter.mpr ⟨member,zA⟩
  have price := FirstTurn.pressure_read (d:=d) (x:=s) sA
  change (upperWeight d 1)^2=leftPressure d (d.A-s) at pr
  rw [←pr] at price
  have kept := single_le_sum (f:=fun y => FirstTurn.oppositeMass d y/(y-s))
    (fun y hy => div_nonneg (FirstTurn.opposite_mass_nonneg d h hy)
      (sub_nonneg.mpr (sA.trans (mem_filter.mp hy).2).le)) zj
  have part := (indexed_time_poles d h z it).2
  rw [(outer_positions d).2,terminal_time_column d h] at part
  have val : FirstTurn.oppositeMass d d.Z=(d.Z-d.A)*Q*alpha^2 := by
    unfold FirstTurn.oppositeMass;rw [part];dsimp only [Q,alpha,z];ring
  rw [val] at kept
  have pQ : lowerWeight d 0-1<Q := by rw [←lb];change upperWeight d 0≤Q at smaller;linarith only [smaller]
  have paid : (d.Z-d.B)*(lowerWeight d 0-1) < (d.Z-d.A)*Q*alpha^2 := by
    have near := mul_lt_mul_of_pos_left pQ (sub_pos.mpr zB)
    have far := mul_lt_mul_of_pos_right (by linarith only [ab] : d.Z-d.B<d.Z-d.A) qp
    exact (near.trans far).trans_le (le_mul_of_one_le_right (mul_pos (sub_pos.mpr zA) qp).le big.le)
  have divide := div_lt_div_of_pos_right paid (sub_pos.mpr sz)
  change s<d.A at sA
  change 1+(d.Z-d.B)/(d.Z-s)*(lowerWeight d 0-1)<(d.A-s)*(upperWeight d 1)^2
  rw [div_mul_eq_mul_div]
  linarith only [price,kept,divide,sA]

/-- If the inner time magnitude reaches one, its local shifted cost is
strictly smaller than the bare term plus its square times the next pressure. -/
theorem cost_bound {d : GeneralTransfer.Data} (p : Sites d) (h : Signed d)
    (lat : AdmissibleLattice d) (bal : d.Balanced) (right : 0<d.rightAxes.length)
    (smaller : upperWeight d 0≤lowerWeight d (lastRightSite d))
    (large : 1≤|firstInteriorTime d|) :
    cost d < 1+(firstInteriorTime d)^2*(d.A-position d 1)*(upperWeight d 1)^2 := by
  let s := position d 1
  let t := firstInteriorTime d
  let P := upperWeight d 0
  let r := upperWeight d 1
  have left : 0<d.leftAxes.length := by have := p.size;omega
  have unit := left_lattice_unit d lat left
  have aligned := smaller_first_generator d h lat bal left right smaller
  have ⟨sp,sA,_,b⟩ := first_interior_pressure d h lat p.size
  have rg := (b bal).2
  have rpos : 0<r := zero_lt_one.trans rg
  have lb := (extreme_balances d h bal left right).1
  have pg := (first_pivots_ordered d h lat bal p.size right).1
  have pp : 0<P := zero_lt_one.trans pg
  have ab : d.A<d.B := lt_add_of_pos_right _ h.horizon
  have bs := sA.trans ab
  have bp := (sp.trans sA).trans ab
  have disk := (smaller_exterior_bounds d h lat bal left right smaller).1
  have t2 : 1≤t^2 := by simpa only [sq_abs] using (one_le_sq_iff₀ (abs_nonneg _)).mpr large
  have zero : 0 < P*t^2-P*d.L.upper.1^2 := sub_pos.mpr (mul_lt_mul_of_pos_left (disk.trans_le t2) pp)
  have gap : value d<1 := by
    rw [balanced_shifted_value p h lat bal]
    exact (div_lt_one (sq_pos_of_pos rpos)).mpr ((one_lt_sq_iff₀ rpos.le).mpr rg)
  have rem := remote_bound p h lat unit aligned right
  have cash := pressure_reserve p h lat bal right smaller
  have paid : 1+remote d < (d.A-s)*r^2 := (add_le_add (le_refl 1) rem).trans_lt cash
  have keep := mul_lt_mul_of_pos_left paid (zero_lt_one.trans_le t2)
  have identity := cost_identity p h unit aligned
  rw [←lb] at identity
  change cost d=1+t^2-d.B/s*(P*t^2-P*d.L.upper.1^2)+(d.B-s)*(value d-1)+t^2*remote d at identity
  change 0<s at sp
  change s<d.B at bs
  change cost d<1+t^2*(d.A-s)*r^2
  linarith only [identity,keep,mul_pos (div_pos bp sp) zero,mul_neg_of_pos_of_neg (sub_pos.mpr bs) (sub_neg.mpr gap)]

#print axioms cost_identity
#print axioms pressure_reserve
#print axioms cost_bound
end
end VacuumBlackHoles.GeneralGram.Indexed.FirstInteriorShift
