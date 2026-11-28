import VacuumBlackHoles.RingReturnTailCosts

/-! The two signed readings of the repeated physical generator, with all
distance-weighted time and angular terms on both sides of the horizon. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Matrix Finset ProjectedSpin Spin

def firstTailIndices (d : GeneralTransfer.Data) :=
  ((range d.corners.length).erase 0).filter fun i => 1 < i ∧ i ≤ d.firstPart.length

def terminalTailIndices (d : GeneralTransfer.Data) :=
  ((range d.corners.length).erase 0).filter fun i => d.firstPart.length+1 ≤ i ∧ i < lastRightSite d

def firstTailMass (d : GeneralTransfer.Data) :=
  ∑ i∈firstTailIndices d, (d.B-(nodeAt d i).atY)*upperWeight d i*(upperCol d i 0 0)^2

def terminalTailMass (d : GeneralTransfer.Data) :=
  ∑ i∈terminalTailIndices d, ((nodeAt d i).atY-d.A)*lowerWeight d i*(lowerCol d i d.corners.length 0)^2

def firstSpinReading (d : GeneralTransfer.Data) :=
  (rodAt d 1).inv 2 1 * ((d.B-(nodeAt d 1).atY)*upperWeight d 1*upperCol d 1 0 0)

def terminalSpinReading (d : GeneralTransfer.Data) :=
  -(d.Z-d.A)*lowerWeight d (lastRightSite d)*lowerCol d (lastRightSite d) d.corners.length 0

private theorem weighted_cauchy (T : Finset ℕ) (w t a : ℕ → ℝ) (pos : ∀ i∈T, 0≤w i) :
    (∑ i∈T, w i*t i*a i)^2 ≤ (∑ i∈T, w i*(t i)^2)*(∑ i∈T, w i*(a i)^2) :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul T
    (fun i hi => mul_nonneg (pos i hi) (sq_nonneg (t i)))
    (fun i hi => mul_nonneg (pos i hi) (sq_nonneg (a i)))
    (r:=fun i => w i*t i*a i) (fun i _ => le_of_eq (by ring))

theorem first_cost_as_sum (d : GeneralTransfer.Data) (y : ℝ) :
    firstTailCost d y =
      ∑ i∈firstTailIndices d, (y-(nodeAt d i).atY)*upperWeight d i*(upperCol d i 1 2)^2 := by
  unfold firstTailCost firstTailIndices firstSquare
  rw [sum_filter]
  simp only [mul_assoc]

theorem terminal_cost_as_sum (d : GeneralTransfer.Data) (y : ℝ) :
    terminalTailCost d y =
      ∑ i∈terminalTailIndices d, ((nodeAt d i).atY-y)*lowerWeight d i*(lowerCol d i d.corners.length 2)^2 := by
  unfold terminalTailCost terminalTailIndices rightSquare
  rw [sum_filter]
  simp only [mul_assoc]

private theorem first_tail_positive (d : GeneralTransfer.Data) (h : Signed d) {i : ℕ}
    (hi : i∈firstTailIndices d) {y : ℝ} (low : d.A≤y) :
    0≤(y-(nodeAt d i).atY)*upperWeight d i := by
  obtain ⟨bound,_,le⟩ := mem_filter.mp hi
  have it := mem_range.mp (mem_of_mem_erase bound)
  have hx : (nodeAt d i).atY≤d.A := by
    rcases le.lt_or_eq with less|rfl
    · have ord := ordered d h i d.firstPart.length (by have t:=horizon_index_lt d;omega) less
      simpa only [node_horizon_lower,GeneralTransfer.Data.horizonLower] using ord.le
    · rw [node_horizon_lower];rfl
  exact mul_nonneg (sub_nonneg.mpr (hx.trans low))
    (ordinary_weight End.left d h i it (by change i≠d.firstPart.length+1;omega)).le

private theorem terminal_tail_positive (d : GeneralTransfer.Data) (h : Signed d) {i : ℕ}
    (hi : i∈terminalTailIndices d) {y : ℝ} (high : y≤d.B) :
    0≤((nodeAt d i).atY-y)*lowerWeight d i := by
  obtain ⟨bound,ge,_⟩ := mem_filter.mp hi
  have it := mem_range.mp (mem_of_mem_erase bound)
  have hx : d.B≤(nodeAt d i).atY := by
    rcases ge.lt_or_eq with greater|eq
    · have ord := ordered d h (d.firstPart.length+1) i it greater
      simpa only [node_horizon_upper,GeneralTransfer.Data.horizonUpper] using ord.le
    · rw [←eq,node_horizon_upper];rfl
  exact mul_nonneg (sub_nonneg.mpr (high.trans hx))
    (ordinary_weight End.right d h i it (by change i≠d.firstPart.length;omega)).le

theorem tail_costs_nonneg (d : GeneralTransfer.Data) (h : Signed d) {y : ℝ} (low : d.A≤y) (high : y≤d.B) :
    0≤firstTailCost d y ∧ 0≤terminalTailCost d y := by
  rw [first_cost_as_sum,terminal_cost_as_sum]
  exact ⟨sum_nonneg (fun i hi => mul_nonneg (first_tail_positive d h hi low) (sq_nonneg _)),
    sum_nonneg (fun i hi => mul_nonneg (terminal_tail_positive d h hi high) (sq_nonneg _))⟩

/-- These are undivided inequalities. Either horizon time mass may vanish,
and each internal node of a longer opposite list retains its own distance. -/
theorem spin_reading_differences (d : GeneralTransfer.Data) (h : Signed d)
    (left : 2≤d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (unit : ((rodAt d 1).inv 2 1)^2=1) (aligned : (rodAt d 1).inv 2 2=0) :
    0≤firstTailMass d ∧ 0≤terminalTailMass d ∧
    (d.j1-firstSpinReading d)^2 ≤ firstTailMass d*firstTailCost d d.B ∧
    (d.j1-terminalSpinReading d)^2 ≤ terminalTailMass d*terminalTailCost d d.A := by
  let n := d.firstPart.length
  let N := d.corners.length
  let z := lastRightSite d
  let x := fun i => (nodeAt d i).atY
  let S := range N
  let c := (rodAt d 1).inv 2 1
  have one : 1 < n := by dsimp only [n]; rw [firstPart_length];omega
  have far : n+1 < z := by dsimp only [n,z,lastRightSite];rw [firstPart_length];omega
  have last : z+1=N := by dsimp only [z,N];rw [lastRightSite,corner_count]
  have gap : d.A ≤ d.B := le_add_of_nonneg_right h.horizon.le
  let wl := fun i => (d.B-x i)*upperWeight d i
  let wr := fun i => (x i-d.A)*lowerWeight d i
  let tl := fun i => upperCol d i 0 0
  let tr := fun i => lowerCol d i N 0
  let al := fun i => upperCol d i 1 2
  let ar := fun i => lowerCol d i N 2
  let fl := fun i => wl i*tl i*al i
  let fr := fun i => wr i*tr i*ar i
  let I := firstTailIndices d
  let U := terminalTailIndices d
  have lp (i : ℕ) (hi : i∈I) : 0≤wl i := first_tail_positive d h hi gap
  have rp (i : ℕ) (hi : i∈U) : 0≤wr i := terminal_tail_positive d h hi gap
  refine ⟨sum_nonneg (fun i hi => mul_nonneg (lp i hi) (sq_nonneg _)),
    sum_nonneg (fun i hi => mul_nonneg (rp i hi) (sq_nonneg _)),?_,?_⟩
  · obtain ⟨a,rest,eq⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp (by omega : 0 < d.leftAxes.length))
    have at1 : rodAt d 1 = a := by simp [rodAt,rods,GeneralTransfer.Data.finite,eq]
    have spin := (finite_spin_moment d h [] a rest (by simpa using eq)).2
    have proj : momentum d a=c*d.j1 := by rw [←at1]; simp only [momentum,aligned,zero_mul,add_zero,c]
    have full : (∑ i∈S, fl i)=c*d.j1 := by
      rw [←proj,←spin]
      apply sum_congr rfl
      intro i _
      dsimp only [fl,wl,tl,al,x,List.length_nil,Nat.zero_add];ring
    have head : 1∈S := mem_range.mpr (by omega)
    have cover : I⊆S.erase 1 := by
      intro i hi
      obtain ⟨mem,low,_⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨low.ne',mem_of_mem_erase mem⟩
    have reduce := sum_subset (f:=fl) cover (by
      intro i hi off
      have it := mem_range.mp (mem_of_mem_erase hi)
      have neq := ne_of_mem_erase hi
      rcases Nat.eq_zero_or_pos i with rfl|pos
      · dsimp only [fl,al];rw [upper_outside d 0 1 2 (by decide)];ring
      · have late : n < i := by
          by_contra! small
          exact off (mem_filter.mpr ⟨mem_erase.mpr ⟨pos.ne',mem_range.mpr it⟩,by omega,small⟩)
        rcases (Nat.succ_le_of_lt late).lt_or_eq with later|eqn
        · dsimp only [fl,tl];rw [HorizonRow.later_time_zero d h it later];ring
        · rw [←eqn]
          have atB : x (n+1)=d.B := by dsimp only [x,n];rw [node_horizon_upper];rfl
          dsimp only [fl,wl];rw [atB,sub_self];ring)
    rw [←add_sum_erase _ _ head,←reduce] at full
    have own : al 1=1 := upper_own d h 1 (by omega)
    have val : c*(∑ i∈I,fl i)=d.j1-firstSpinReading d := by
      have dsc : (∑ i∈I,fl i)=c*d.j1-wl 1*tl 1 := by
        dsimp only [fl] at full
        rw [own,mul_one] at full; linarith only [full]
      rw [dsc,mul_sub,←mul_assoc,←sq,show c^2=1 from unit,one_mul]
      rfl
    have bound := weighted_cauchy I wl tl al lp
    rw [←val,mul_pow,show c^2=1 from unit,one_mul,first_cost_as_sum]
    exact bound
  · let f := fun i => lowerWeight d i*tr i*ar i
    have zer := (exterior_moments End.right d h).2.1
    change (∑ i∈S, f i)=0 at zer
    have spin := oriented_spin_moment End.right d h
    change (∑ i∈S,(d.Z-x i)*f i)=d.j1 at spin
    simp only [sub_mul,sum_sub_distrib,←mul_sum,zer,mul_zero,zero_sub] at spin
    have full : (∑ i∈S,fr i)= -d.j1 := by
      calc _ = ∑ i∈S,(x i-d.A)*f i := sum_congr rfl fun i _ => by dsimp only [fr,wr,f];ring
           _ = _ := by simp only [sub_mul,sum_sub_distrib,←mul_sum,zer,mul_zero,sub_zero];linarith only [spin]
    have head : z∈S := mem_range.mpr (by omega)
    have cover : U⊆S.erase z := by
      intro i hi
      obtain ⟨mem,_,low⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨low.ne,mem_of_mem_erase mem⟩
    have reduce := sum_subset (f:=fr) cover (by
      intro i hi off
      have it := mem_range.mp (mem_of_mem_erase hi)
      have neq := ne_of_mem_erase hi
      have early : i≤n := by
        by_contra! late
        exact off (mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,mem_range.mpr it⟩,by omega,by omega⟩)
      rcases early.lt_or_eq with less|rfl
      · dsimp only [fr,tr];rw [earlier_time_zero d h less];ring
      · have atA : x n=d.A := by dsimp only [x,n]; rw [node_horizon_lower];rfl
        dsimp only [fr,wr];rw [atA,sub_self];ring)
    rw [←add_sum_erase _ _ head,←reduce] at full
    have own : ar z=1 := by dsimp only [ar];rw [←last];exact lower_own d h z (by omega)
    have endx : x z=d.Z := (outer_positions d).2
    have val : (∑ i∈U,fr i)= -(d.j1-terminalSpinReading d) := by
      dsimp only [fr] at full
      rw [own,mul_one] at full
      dsimp only [wr] at full; rw [endx] at full
      change _= -(d.j1- -(d.Z-d.A)*lowerWeight d z*tr z)
      linarith only [full]
    have bound := weighted_cauchy U wr tr ar rp
    change (∑ i∈U,fr i)^2 ≤ _ at bound
    rw [val,neg_sq] at bound
    rw [terminal_cost_as_sum]
    exact bound

#print axioms spin_reading_differences
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
