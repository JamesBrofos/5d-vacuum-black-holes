import VacuumBlackHoles.RingNativeTimePartitions

/-! The full weighted lower angular norm on the right, including both its
horizon time pole and its terminal pole. The first smaller-side axis has the
same physical direction as the opposite exterior. -/

namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Spin ProjectedSpin Finset

def rightSpinSites (d : GeneralTransfer.Data) :=
  (range d.corners.length).filter (d.firstPart.length+1 ≤ ·)

def rightSpinAngularCost (d : GeneralTransfer.Data) :=
  ∑ i∈rightSpinSites d, ((nodeAt d i).atY-d.A)*rightSquare d i

private theorem restricted_bound (S T : Finset ℕ) (f : ℕ → ℝ) (w : ℝ)
    (wp : 0 ≤ w) (pos : ∀ i∈T, 0 ≤ f i) :
    (∑ i∈S, if i∈T then w*f i else 0) ≤ w*∑ i∈T,f i := by
  rw [←sum_filter,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ wp
  apply sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2)
  exact fun i hi _ => pos i hi

/-- The cost at the first upper pivot on the smaller side is retained.
All other ordinary left angular terms have the correct sign in the
distance-weighted return at the lower horizon endpoint. -/
theorem sharp_return_angular_cost (d : GeneralTransfer.Data) (h : Signed d)
    (left : 2 ≤ d.leftAxes.length) (unit : ((rodAt d 1).inv 2 1)^2=1)
    (aligned : (rodAt d 1).inv 2 2=0) :
    rightSpinAngularCost d ≤ d.A*(lowerWeight d 0-1)^2/lowerWeight d 0 -
      (d.A-(nodeAt d 1).atY)*upperWeight d 1+
      (d.A-(nodeAt d 1).atY)+(d.Z-d.A)*(lowerWeight d 0-1) := by
  let N := d.corners.length
  let n := d.firstPart.length
  let x := fun i => (nodeAt d i).atY
  let S := (range N).erase 0
  let A := firstSquare d
  let R := rightSquare d
  let L := leftOrdinary d
  let Q := rightOrdinary d
  let F := fun i => (x i-d.A)*(R i-A i)
  let cost := fun (i : ℕ) => if n+1 ≤ i then (x i-d.A)*R i else 0
  let payL := fun i => if i∈L then (d.A-x 1)*R i else 0
  let payR := fun i => if i∈Q then (d.Z-d.A)*A i else 0
  have nl : 1 < n := by dsimp only [n];rw [firstPart_length];omega
  have top : n+1 < N := horizon_index_lt d
  have atA : x n=d.A := by dsimp only [x,n];rw [node_horizon_lower];rfl
  have atB : x (n+1)=d.B := by dsimp only [x,n];rw [node_horizon_upper];rfl
  have after : x 1 < d.A := by
    rw [←atA];exact ordered d h 1 _ (by omega) nl
  have far : 0 ≤ d.Z-d.A := by
    have dist := (node_distances End.right d h).1 n (by omega)
    change 0 ≤ d.Z-x n at dist
    rwa [atA] at dist
  have tagL (i : ℕ) : i∈L ↔ i < n := mem_range
  have tagQ (i : ℕ) (it : i < N) : i∈Q ↔ n+1 < i := by
    change i∈(range N).filter _ ↔ _
    simp only [mem_filter,mem_range,it,n,true_and]
  have rp (i : ℕ) (hi : i∈L) : 0 ≤ R i := by
    have early := (tagL _).mp hi
    exact mul_nonneg (ordinary_weight End.right d h i (by omega) early.ne).le (sq_nonneg _)
  have ap (i : ℕ) (it : i < N) (hi : i≠n+1) : 0 ≤ A i :=
    mul_nonneg (ordinary_weight End.left d h i it hi).le (sq_nonneg _)
  have pq := opposite_angular_budgets d h (by omega) unit aligned
  have leftPay : (∑ i∈S,payL i) ≤ d.A-x 1 :=
    (restricted_bound S L R _ (sub_nonneg.mpr after.le) rp).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left pq.1 (sub_nonneg.mpr after.le))
  have rightPay : (∑ i∈S,payR i) ≤ (d.Z-d.A)*(lowerWeight d 0-1) := by
    apply (restricted_bound S Q A _ far ?_).trans (mul_le_mul_of_nonneg_left pq.2 far)
    intro i hi
    obtain ⟨it,later⟩ := mem_filter.mp hi
    exact ap i (mem_range.mp it) later.ne'
  have localBound (i : ℕ) (oi : i∈S) :
      cost i+(if i=1 then (d.A-x 1)*A 1 else 0) ≤ F i+payL i+payR i := by
    have it := mem_range.mp (mem_of_mem_erase oi)
    have ip := Nat.pos_of_ne_zero (ne_of_mem_erase oi)
    rcases lt_trichotomy i n with early|same|later
    · have ordered₁ : x 1 ≤ x i := by
        rcases (show 1=i ∨ 1 < i by omega) with eq|lt
        · rw [eq]
        · exact (ordered d h _ i it lt).le
      have ordered₂ : x i ≤ d.A := by rw [←atA];exact (ordered d h _ n (by omega) early).le
      have nr := rp i ((tagL i).mpr early)
      have na := ap i it (by omega)
      have debt := mul_nonneg (sub_nonneg.mpr ordered₁) nr
      have stay := mul_nonneg (sub_nonneg.mpr ordered₂) na
      by_cases head : i=1
      · subst i
        simp only [cost,F,payL,payR,tagL,tagQ _ it,ite_eq_left early,ite_eq_right (show ¬n+1 ≤ 1 by omega),
          ite_eq_right (show ¬n+1 < 1 by omega),ite_true,zero_add,add_zero]
        ring_nf
        rfl
      · simp only [cost,F,payL,payR,tagL,tagQ _ it,ite_eq_left early,ite_eq_right (show ¬n+1 ≤ i by omega),
          ite_eq_right (show ¬n+1 < i by omega),ite_eq_right head,add_zero]
        nlinarith only [debt,stay]
    · subst i
      simp only [cost,F,payL,payR,tagL,tagQ _ it,ite_eq_right (show ¬n+1 ≤ n by omega),
        ite_eq_right (show n≠1 by omega),ite_eq_right (lt_irrefl n),ite_eq_right (show ¬n+1 < n by omega),
        atA,sub_self,zero_mul,add_zero,le_refl]
    · rcases (Nat.succ_le_of_lt later).eq_or_lt with eq|farther
      · subst i
        have nonpos : A (n+1) ≤ 0 := by
          change upperWeight d (d.firstPart.length+1)*_ ≤ 0
          rw [(weights_horizon_upper d).1]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.upperH.le) (sq_nonneg _)
        simp only [cost,F,payL,payR,tagL,tagQ _ it,ite_eq_left (le_refl _),
          ite_eq_right (show n+1≠1 by omega),ite_eq_right (show ¬n+1 < n by omega),ite_eq_right (lt_irrefl _),add_zero,atB]
        have gap : 0 ≤ d.B-d.A := sub_nonneg.mpr (le_add_of_nonneg_right h.horizon.le)
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos gap nonpos]
      · have dist := (node_distances End.right d h).1 i it
        change 0 ≤ d.Z-x i at dist
        have na := ap i it farther.ne'
        simp only [cost,F,payL,payR,tagL,tagQ _ it,ite_eq_left farther.le,
          ite_eq_right (show i≠1 by omega),ite_eq_right (show ¬i < n by omega),ite_eq_left farther,add_zero]
        nlinarith only [mul_nonneg dist na]
  have all := sum_le_sum localBound
  have one : 1∈S := mem_erase.mpr ⟨by decide,mem_range.mpr (by omega)⟩
  simp only [sum_add_distrib,sum_ite_eq',one,ite_true] at all
  have equals : (∑i∈S,F i)=d.A*(lowerWeight d 0-1)^2/lowerWeight d 0 :=
    first_axis_return_moment d h (by omega) unit aligned d.A
  have head : A 1=upperWeight d 1 := by simp [A,firstSquare,upper_own d h 1 (by omega)]
  have set : S.filter (n+1≤·)=rightSpinSites d := by
    ext i; simp only [S,N,n,rightSpinSites,mem_filter,mem_erase,mem_range];omega
  have costEq : (∑i∈S,cost i)=rightSpinAngularCost d := by
    dsimp only [cost,rightSpinAngularCost]
    rw [←sum_filter,set]
  rw [equals,head,costEq] at all
  linarith only [all,leftPay,rightPay]

#print axioms sharp_return_angular_cost

/-- Full right exterior spin Cauchy on every time pole at and beyond the
upper horizon endpoint, with zero time weights retained in the sum. -/
theorem full_right_spin_angular (d : GeneralTransfer.Data) (h : Signed d) :
    d.j1^2 ≤ rightBudget d*rightSpinAngularCost d := by
  let N := d.corners.length
  let n := d.firstPart.length
  let S := range N
  let I := rightSpinSites d
  let x := fun i => (nodeAt d i).atY
  let t := fun i => lowerCol d i N 0
  let a := fun i => lowerCol d i N 2
  let w := fun i => (x i-d.A)*lowerWeight d i
  let f := fun i => lowerWeight d i*t i*a i
  have subset : I⊆S := filter_subset _ _
  have pos (i : ℕ) (hi : i∈I) : 0 ≤ w i := by
    obtain ⟨member,later⟩ := mem_filter.mp hi
    have it := mem_range.mp member
    have dist := (after_lower_iff d h it).mpr later
    have wt := ordinary_weight End.right d h i it (by change i≠d.firstPart.length;omega)
    exact mul_nonneg (sub_nonneg.mpr dist.le) wt.le
  have zer := (exterior_moments End.right d h).2.1
  change (∑i∈S,f i)=0 at zer
  have spin := oriented_spin_moment End.right d h
  change (∑i∈S,(d.Z-x i)*f i)=d.j1 at spin
  simp only [sub_mul,sum_sub_distrib,←mul_sum,zer,mul_zero,zero_sub] at spin
  have located : (∑i∈I,w i*t i*a i)= -d.j1 := by
    calc
      _ = ∑i∈S,w i*t i*a i := sum_subset subset (by
        intro i hi missing
        have earlier : i ≤ n := by
          by_contra! late
          exact missing (mem_filter.mpr ⟨hi,late⟩)
        rcases earlier.lt_or_eq with less|same
        · dsimp only [t]
          rw [earlier_time_zero d h less];ring
        · subst i
          have atA : x n=d.A := by dsimp only [x,n];rw [node_horizon_lower];rfl
          dsimp only [w];rw [atA];ring)
      _ = ∑i∈S,(x i-d.A)*f i := sum_congr rfl fun i _ => by dsimp only [w,f];ring
      _ = _ := by simp only [sub_mul,sum_sub_distrib,←mul_sum,zer,mul_zero,sub_zero];linarith only [spin]
  have bound := sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (fun i hi => mul_nonneg (pos i hi) (sq_nonneg (t i)))
    (fun i hi => mul_nonneg (pos i hi) (sq_nonneg (a i)))
    (r:=fun i => w i*t i*a i) (fun i _ => le_of_eq (by ring))
  rw [located,neg_sq] at bound
  rw [(indexed_budgets d h).2]
  simpa only [rightSpinAngularCost,I,rightSpinSites,w,t,a,N,x,rightTimeMassAt,rightSquare,mul_assoc] using bound

/-- The normalized unreversed smaller-side spin bound in the two-pressure
scalar interface. This estimate precedes balance of the three pivots. -/
theorem sharp_return_spin (d : GeneralTransfer.Data) (h : Signed d)
    (left : 2 ≤ d.leftAxes.length) (unit : ((rodAt d 1).inv 2 1)^2=1)
    (aligned : (rodAt d 1).inv 2 2=0) :
    let P := lowerWeight d 0
    let r := upperWeight d 1
    let l := d.A-(nodeAt d 1).atY
    d.j1^2 ≤ rightBudget d*((1-1/P+(d.Z-d.A)/d.A)*(d.A*(P-1))-l*(r-1)) := by
  have pos := (budgets_nonneg d h).2
  have cs := (full_right_spin_angular d h).trans
    (mul_le_mul_of_nonneg_left (sharp_return_angular_cost d h left unit aligned) pos)
  have n := firstPart_length d
  have before : (nodeAt d 0).atY < d.A := by
    have o := ordered d h 0 d.firstPart.length (by have k:=horizon_index_lt d;omega) (by omega)
    simpa only [node_horizon_lower,GeneralTransfer.Data.horizonLower] using o
  have dp : 0 < d.A := by simpa only [(outer_positions d).1] using before
  have pp : 0 < lowerWeight d 0 := ordinary_weight End.right d h 0
    (by rw [corner_count];omega) (by change 0≠d.firstPart.length;omega)
  apply cs.trans_eq
  congr 1
  field_simp
  ring

#print axioms full_right_spin_angular
#print axioms sharp_return_spin

end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
