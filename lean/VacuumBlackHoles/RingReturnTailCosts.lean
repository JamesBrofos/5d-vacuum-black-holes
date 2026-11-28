import VacuumBlackHoles.RingReturnAngularBudgets

/-! Two endpoint costs of the common angular generator. All ordinary poles
left between the first finite axis and the horizon, and right between the
horizon and the last finite axis, are retained in the native sums. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Matrix Finset ProjectedSpin Spin

/-- The lower endpoint of the horizon belongs to the first-axis angular tail. -/
def firstTailCost (d : GeneralTransfer.Data) (y : ℝ) :=
  ∑ i∈(range d.corners.length).erase 0,
    if (1 < i ∧ i ≤ d.firstPart.length) then (y-(nodeAt d i).atY)*firstSquare d i else 0

/-- The upper endpoint of the horizon belongs to the opposite exterior angular tail. -/
def terminalTailCost (d : GeneralTransfer.Data) (y : ℝ) :=
  ∑ i∈(range d.corners.length).erase 0,
    if (d.firstPart.length + 1 ≤ i ∧ i < lastRightSite d) then ((nodeAt d i).atY-y)*rightSquare d i else 0

private theorem debt_bound (S T : Finset ℕ) (f : ℕ → ℝ) {w : ℝ}
    (wp : 0 ≤ w) (pos : ∀ i∈T,0 ≤ f i) :
    (∑ i∈S, if i∈T then w*f i else 0) ≤ w*∑ i∈T,f i := by
  rw [←sum_filter,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ wp
  apply sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2)
  exact fun i hi _ => pos i hi

/-- At every point of the closed horizon the two positive angular tail
costs together fit below the first-node return. The intermediate and far
ordinary readings need only the two stated strict pivot inequalities. -/
theorem return_tail_cost (d : GeneralTransfer.Data) (h : Signed d)
    (left : 2 ≤ d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (unit : ((rodAt d 1).inv 2 1)^2=1) (aligned : (rodAt d 1).inv 2 2=0)
    (inner : 1 < upperWeight d 1) (outer : lowerWeight d 0-1 < lowerWeight d (lastRightSite d))
    {y : ℝ} (low : d.A ≤ y) (high : y ≤ d.B) :
    firstTailCost d y + terminalTailCost d y < y*(lowerWeight d 0-1)^2/lowerWeight d 0 := by
  let N := d.corners.length
  let n := d.firstPart.length
  let z := lastRightSite d
  let x := fun i => (nodeAt d i).atY
  let S := (range N).erase 0
  let A := firstSquare d
  let R := rightSquare d
  let L := leftOrdinary d
  let Q := rightOrdinary d
  let fc := fun i => if (1 < i ∧ i ≤ n) then (y-x i)*A i else 0
  let rc := fun i => if (n + 1 ≤ i ∧ i < z) then (x i-y)*R i else 0
  let F := fun i => (x i-y)*(R i-A i)
  let dl := fun i => if i∈L then (y-x 1)*R i else 0
  let dr := fun i => if i∈Q then (d.Z-y)*A i else 0
  have nl : 1 < n := by dsimp only [n];rw [firstPart_length];omega
  have nz : n+1 < z := by dsimp only [n,z,lastRightSite];rw [firstPart_length];omega
  have endZ : z+1=N := by dsimp only [z,N];rw [lastRightSite,corner_count]
  have top : n+1 < N := by omega
  have ns : x n=d.A := by dsimp only [x,n];rw [node_horizon_lower];rfl
  have ns' : x (n+1)=d.B := by dsimp only [x,n];rw [node_horizon_upper];rfl
  have last : x z=d.Z := (outer_positions d).2
  have y1 : 0 < y-x 1 := by
    have cmp := ordered d h 1 n (by omega) nl
    change x 1 < x n at cmp; rw [ns] at cmp
    exact sub_pos.mpr (cmp.trans_le low)
  have zy : 0 < d.Z-y := by
    have cmp := ordered d h (n+1) z (by omega) nz
    change x (n+1) < x z at cmp;rw [ns',last] at cmp
    exact sub_pos.mpr (high.trans_lt cmp)
  have lpos (i : ℕ) (hi : i∈L) : 0 ≤ R i := by
    have early : i < n := mem_range.mp hi
    exact mul_nonneg (ordinary_weight End.right d h i (by omega) early.ne).le (sq_nonneg _)
  have rpos (i : ℕ) (hi : i∈Q) : 0 ≤ A i := by
    have later : n+1 < i := (mem_filter.mp hi).2
    exact mul_nonneg (ordinary_weight End.left d h i (mem_range.mp (mem_filter.mp hi).1) later.ne').le (sq_nonneg _)
  have pq := opposite_angular_budgets d h (by omega) unit aligned
  have dlMass : (∑ i∈S,dl i) ≤ y-x 1 :=
    (debt_bound S L R y1.le lpos).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left pq.1 y1.le)
  have drMass : (∑ i∈S,dr i) ≤ (d.Z-y)*(lowerWeight d 0-1) :=
    (debt_bound S Q A zy.le rpos).trans (mul_le_mul_of_nonneg_left pq.2 zy.le)
  have tagL (i : ℕ) : i∈L ↔ i < n := mem_range
  have tagQ (i : ℕ) (it : i < N) : i∈Q ↔ n+1 < i := by
    change i∈(range N).filter _ ↔ _
    rw [mem_filter,mem_range]; simp only [it,true_and,n]
  have pointwise (i : ℕ) (hi : i∈S) :
      fc i + rc i + (if i=1 then (y-x 1)*A 1 else 0) +
        (if i=z then (d.Z-y)*R z else 0) ≤ F i + dl i + dr i := by
    have it : i < N := mem_range.mp (mem_of_mem_erase hi)
    have ip : 0 < i := Nat.pos_of_ne_zero (ne_of_mem_erase hi)
    have after1 : x 1 ≤ x i := by
      rcases (show 1=i ∨ 1 < i by omega) with eq|gt
      · rw [eq]
      · exact (ordered d h _ _ it gt).le
    have beforeZ : x i ≤ d.Z := by
      change (nodeAt d i).atY ≤ d.Z
      exact sub_nonneg.mp ((node_distances End.right d h).1 i it)
    rcases lt_trichotomy i n with early|eq|later
    · have notLate : ¬n+1 ≤ i := by omega
      have notZ : i≠z := by omega
      have good := lpos i ((tagL i).mpr early)
      have cover := mul_nonneg (sub_nonneg.mpr after1) good
      by_cases head : i=1
      · subst i
        simp [fc,rc,F,dl,dr,tagL,tagQ _ it,notZ,early,show n≠0 by omega,show ¬n+1 < 1 by omega]
        ring_nf; rfl
      · simp only [fc,rc,F,dl,dr,tagL,tagQ _ it,ite_eq_left early,ite_eq_right (show ¬n+1 < i by omega),
          ite_eq_left (show 1 < i ∧ i ≤ n by omega),ite_eq_right (show ¬(n+1 ≤ i ∧ i < z) by omega),ite_eq_right head,
          ite_eq_right notZ,add_zero]
        linarith only [cover]
    · subst i
      have weight := (weights_horizon_lower d).2
      have negative : R n ≤ 0 := by
        change lowerWeight d d.firstPart.length*_ ≤ 0
        rw [weight];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.lowerH.le) (sq_nonneg _)
      simp only [fc,rc,F,dl,dr,tagL,tagQ _ it,ite_eq_left (show 1 < n ∧ n ≤ n by omega),
        ite_eq_right (show ¬(n+1 ≤ n ∧ n < z) by omega),ite_eq_right (show n≠1 by omega),
        ite_eq_right (show n≠z by omega),ite_eq_right (lt_irrefl n),ite_eq_right (show ¬n+1 < n by omega),add_zero,ns]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr low) negative]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt later) with horizon|far
      · subst i
        have negative : A (n+1) ≤ 0 := by
          change upperWeight d (d.firstPart.length+1)*_ ≤ 0
          rw [(weights_horizon_upper d).1]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.upperH.le) (sq_nonneg _)
        simp only [fc,rc,F,dl,dr,tagL,tagQ _ it,ite_eq_right (show ¬(1 < n+1 ∧ n+1 ≤ n) by omega),
          ite_eq_left (show n+1 ≤ n+1 ∧ n+1 < z by omega),ite_eq_right (show n+1≠1 by omega),
          ite_eq_right (show n+1≠z by omega),ite_eq_right (show ¬n+1 < n by omega),ite_eq_right (lt_irrefl _),
          zero_add,add_zero,ns']
        linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr high) negative]
      · have good := rpos i ((tagQ i it).mpr far)
        have cover := mul_nonneg (sub_nonneg.mpr beforeZ) good
        by_cases finish : i=z
        · subst i
          simp only [fc,rc,F,dl,dr,tagL,tagQ _ it,ite_eq_right (show ¬(1 < z ∧ z ≤ n) by omega),
            ite_eq_right (show ¬(n+1 ≤ z ∧ z < z) by omega),ite_eq_right (show z≠1 by omega),ite_true,
            ite_eq_right (show ¬z < n by omega),ite_eq_left far,zero_add,add_zero,last]
          linarith
        · simp only [fc,rc,F,dl,dr,tagL,tagQ _ it,ite_eq_right (show ¬(1 < i ∧ i ≤ n) by omega),
            ite_eq_left (show n+1 ≤ i ∧ i < z by omega),ite_eq_right (show i≠1 by omega),ite_eq_right finish,
            ite_eq_right (show ¬i < n by omega),ite_eq_left far,zero_add,add_zero]
          linarith only [cover]
  have counted := sum_le_sum pointwise
  have s1 : 1∈S := mem_erase.mpr ⟨by decide,mem_range.mpr (by omega)⟩
  have sz : z∈S := mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  simp only [sum_add_distrib,sum_ite_eq',s1,sz,ite_true] at counted
  have first : A 1=upperWeight d 1 := by simp [A,firstSquare,upper_own d h 1 (by omega)]
  have final : R z=lowerWeight d z := by
    change lowerWeight d z*(lowerCol d z N 2)^2=lowerWeight d z
    rw [←endZ,lower_own d h z (by omega)]; ring
  have eq : (∑ i∈S,F i)=y*(lowerWeight d 0-1)^2/lowerWeight d 0 :=
    first_axis_return_moment d h (by omega) unit aligned y
  rw [first,final,eq] at counted
  have g1 := mul_lt_mul_of_pos_left inner y1
  have g2 := mul_lt_mul_of_pos_left outer zy
  change (∑ i∈S,fc i) + (∑ i∈S,rc i) < _
  linarith only [counted,dlMass,drMass,g1,g2]

#print axioms return_tail_cost
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
