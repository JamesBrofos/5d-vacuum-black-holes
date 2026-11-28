import VacuumBlackHoles.RingReturnSpinCosts
import VacuumBlackHoles.RingFirstInteriorPressure

/-! Partitions of the native left and right time measures, retaining the
first two ordinary left nodes and the terminal right node separately. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Finset ProjectedSpin Spin

def leftTimeMassAt (d : GeneralTransfer.Data) (i : ℕ) :=
  (d.B-(nodeAt d i).atY)*upperWeight d i*(upperCol d i 0 0)^2

def rightTimeMassAt (d : GeneralTransfer.Data) (i : ℕ) :=
  ((nodeAt d i).atY-d.A)*lowerWeight d i*(lowerCol d i d.corners.length 0)^2

theorem before_upper_iff (d : GeneralTransfer.Data) (h : Signed d) {i : ℕ} (it : i < d.corners.length) :
    (nodeAt d i).atY < d.B ↔ i ≤ d.firstPart.length := by
  have pos : (nodeAt d (d.firstPart.length+1)).atY=d.B := by rw [node_horizon_upper];rfl
  have top := horizon_index_lt d
  constructor
  · intro before
    by_contra! later
    rcases (Nat.succ_le_of_lt later).lt_or_eq with lt|eq
    · rw [←pos] at before; exact (ordered d h _ i it lt).not_gt before
    · rw [←eq,pos] at before; exact before.false
  · intro earlier
    rw [←pos]
    exact ordered d h i _ top (by omega)

theorem after_lower_iff (d : GeneralTransfer.Data) (h : Signed d) {i : ℕ} (it : i < d.corners.length) :
    d.A < (nodeAt d i).atY ↔ d.firstPart.length+1 ≤ i := by
  have pos : (nodeAt d d.firstPart.length).atY=d.A := by rw [node_horizon_lower];rfl
  have top := horizon_index_lt d
  constructor
  · intro later
    by_contra! earlier
    rcases (show i≤d.firstPart.length by omega).lt_or_eq with lt|eq
    · rw [←pos] at later; exact (ordered d h i _ (by omega) lt).not_gt later
    · rw [eq,pos] at later; exact later.false
  · intro later
    rw [←pos]
    exact ordered d h _ i it (by omega)

theorem indexed_budgets (d : GeneralTransfer.Data) (h : Signed d) :
    leftBudget d=∑ i∈range (d.firstPart.length+1), leftTimeMassAt d i ∧
    rightBudget d=∑ i∈(range d.corners.length).filter (d.firstPart.length+1 ≤ ·), rightTimeMassAt d i := by
  let N := d.corners.length
  let n := d.firstPart.length
  have t : n+1 < N := horizon_index_lt d
  have sel : (range N).filter (·≤n)=range (n+1) := by ext i;simp only [mem_filter,mem_range];omega
  constructor
  · unfold leftBudget leftTimeNodes
    rw [sum_filter,nodes_sum_to_range d h,←sel,sum_filter]
    apply sum_congr rfl
    intro i hi
    have it := mem_range.mp hi
    simp only [before_upper_iff d h it,(indexed_time_poles d h i it).1,leftTimeMassAt,mul_assoc,n]
  · unfold rightBudget rightTimeNodes
    rw [sum_filter,nodes_sum_to_range d h,sum_filter]
    apply sum_congr rfl
    intro i hi
    have it := mem_range.mp hi
    simp only [after_lower_iff d h it,(indexed_time_poles d h i it).2,rightTimeMassAt,mul_assoc]

theorem left_mass_at_zero (d : GeneralTransfer.Data) (h : Signed d) :
    leftTimeMassAt d 0=d.B*initialMass d := by
  simp only [leftTimeMassAt,initialMass,(outer_positions d).1,(initial_shift d h).1,sub_zero,mul_assoc]

/-- The complete left budget in the notation of the shifted left time
Cauchy inequality, also valid with an empty left ordinary list. -/
theorem left_budget_as_inner (d : GeneralTransfer.Data) (h : Signed d) :
    leftBudget d=d.B*initialMass d+innerMass d := by
  rw [(indexed_budgets d h).1,←add_sum_erase _ _ (show 0∈range (d.firstPart.length+1) by simp),left_mass_at_zero d h]
  simp only [innerMass,beforeUpper,leftTimeMassAt,timeWeight,distance,mul_assoc]

/-- Both partitions use the time-square measures extracted from the same original datum. -/
theorem split_time_partitions (d : GeneralTransfer.Data) (h : Signed d)
    (left : 2≤d.leftAxes.length) (right : 0 < d.rightAxes.length) :
    leftBudget d=d.B*initialMass d+leftTimeMassAt d 1+firstTailMass d ∧
    rightBudget d=rightTimeMassAt d (lastRightSite d)+terminalTailMass d ∧
    d.h*leftPressureWeight d d.B ≤ terminalTailMass d := by
  let N := d.corners.length
  let n := d.firstPart.length
  let z := lastRightSite d
  let L := range (n+1)
  let Q := (range N).filter (n+1 ≤ ·)
  have nl : 1 < n := by dsimp only [n];rw [firstPart_length];omega
  have nr : n+1 < z := by dsimp only [n,z,lastRightSite];rw [firstPart_length];omega
  have nz : z+1=N := by dsimp only [z,N];rw [lastRightSite,corner_count]
  have lc : (L.erase 0).erase 1=firstTailIndices d := by
    ext i
    simp only [L,firstTailIndices,mem_filter,mem_erase,mem_range]
    change (i≠1 ∧ i≠0 ∧ i < n+1) ↔ (i≠0 ∧ i < N) ∧ 1 < i ∧ i≤n
    omega
  have rc : Q.erase z=terminalTailIndices d := by
    ext i
    simp only [Q,terminalTailIndices,mem_filter,mem_erase,mem_range]
    change (i≠z ∧ i < N ∧ n+1≤ i) ↔ (i≠0 ∧ i < N) ∧ n+1≤ i ∧ i < z
    omega
  obtain ⟨bl,br⟩ := indexed_budgets d h
  change leftBudget d=∑ i∈L,leftTimeMassAt d i at bl
  change rightBudget d=∑ i∈Q,rightTimeMassAt d i at br
  have l0 : 0∈L := mem_range.mpr (by omega)
  have l1 : 1∈L.erase 0 := mem_erase.mpr ⟨by decide,mem_range.mpr (by omega)⟩
  have rq : z∈Q := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  rw [←add_sum_erase _ _ l0,←add_sum_erase _ _ l1,lc,left_mass_at_zero d h,←add_assoc] at bl
  rw [←add_sum_erase _ _ rq,rc] at br
  refine ⟨bl,br,?_⟩
  let H := n+1
  have mem : H∈terminalTailIndices d := mem_filter.mpr ⟨mem_erase.mpr ⟨by dsimp [H];omega,
    mem_range.mpr (by dsimp [H];omega)⟩,Nat.le_refl _,nr⟩
  have yp : (nodeAt d H).atY=d.B := by dsimp only [H,n];rw [node_horizon_upper];rfl
  have cap := single_le_sum (f:=rightTimeMassAt d) (s:=terminalTailIndices d) (fun i hx => by
    obtain ⟨bd,low,_⟩ := mem_filter.mp hx
    have it := mem_range.mp (mem_of_mem_erase bd)
    have early := (after_lower_iff d h it).2 low
    have wt := ordinary_weight End.right d h i it (by change i≠d.firstPart.length;omega)
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr early.le) wt.le) (sq_nonneg _)) mem
  refine le_trans (le_of_eq ?_) cap
  have pole := (indexed_time_poles d h H (by change H < N;dsimp [H];omega)).2
  rw [yp] at pole
  rw [rightTimeMassAt,yp,show d.B-d.A=d.h by simp [GeneralTransfer.Data.B],pole,mul_assoc]

theorem doubleton_horizon_mass (d : GeneralTransfer.Data) (h : Signed d) (two : d.leftAxes.length=2) :
    firstTailMass d=d.h*rightPressureWeight d d.A := by
  have n : d.firstPart.length=2 := (firstPart_length d).trans two
  have top := horizon_index_lt d
  have I : firstTailIndices d={2} := by
    ext i; simp only [firstTailIndices,mem_filter,mem_erase,mem_range,mem_singleton,n];omega
  have atA : (nodeAt d 2).atY=d.A := by rw [←n,node_horizon_lower];rfl
  have wt := (indexed_time_poles d h 2 (by omega)).1
  rw [atA] at wt
  simp only [firstTailMass,I,sum_singleton,atA,show d.B-d.A=d.h by simp [GeneralTransfer.Data.B],wt,mul_assoc]

#print axioms indexed_budgets
#print axioms split_time_partitions
#print axioms doubleton_horizon_mass
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
