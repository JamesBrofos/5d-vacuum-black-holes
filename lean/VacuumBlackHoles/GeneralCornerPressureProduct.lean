import VacuumBlackHoles.GeneralCornerPressure
import VacuumBlackHoles.GeneralRodStatement

/-! At any native ordinary corner, the physical residue product is the
square of the integral axial determinant times its normalized pressure. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix
open scoped Matrix

private theorem junctions_time (z : ℝ) (a : R) (xs : List R) (ha : a.basis 0 0=1)
    (hx : ∀b∈xs,b.basis 0 0=1) :
    ∀c∈junctions z a xs,c.left.basis 0 0=1 ∧ c.right.basis 0 0=1 := by
  induction xs generalizing a z with
  | nil => simp [junctions]
  | cons b xs ih =>
    have head := hx b (.head _)
    intro c hc
    rcases List.mem_cons.mp hc with rfl|rest
    · exact ⟨ha,head⟩
    · exact ih (z+b.length) b head (fun k hk => hx k (.tail _ hk)) c rest

theorem ordinary_time_frames (d : Data) (h : Signed d) :
    (∀c∈d.firstPart,c.left.basis 0 0=1 ∧ c.right.basis 0 0=1) ∧
    (∀c∈d.lastPart,c.left.basis 0 0=1 ∧ c.right.basis 0 0=1) := by
  constructor
  · exact junctions_time 0 d.L d.leftAxes (by simp [Data.L,leftRod]) (fun b hb => (h.axes b (List.mem_append_left _ hb)).time)
  · cases e : d.rightAxes with
    | nil => simp [Data.lastPart,Data.afterH,e,junctions]
    | cons a xs =>
      have head := (h.axes a (List.mem_append_right _ (e ▸ List.Mem.head _))).time
      have all (b : R) (hb : b∈xs++[d.right]) : b.basis 0 0=1 := by
        rcases List.mem_append.mp hb with mem|mem
        · exact (h.axes b (List.mem_append_right _ (e ▸ List.Mem.tail _ mem))).time
        · have eq : b=d.right := by simpa using mem
          simp [eq,Data.right]
      simpa [Data.lastPart,Data.afterH,e,junctions] using junctions_time (d.B+a.length) a (xs++[d.right]) head all

theorem right_corner_pressure (d : Data) (h : Signed d) (pre : List K) (c : K) (r : List K)
    (site : d.lastPart=pre++c::r) :
    let l := d.toUpper++d.horizonUpper::pre
    let s := c.atY-d.B
    let det := axisCross c.left.toFrame c.right.toFrame
    let U := -2*leftResidue l c r
    let L := 2*rightResidue l c r
    0<s ∧ U*L=det^2*rightPressure d s ∧ det^2*(1+1/s)≤U*L := by
  let l := d.toUpper++d.horizonUpper::pre
  have cut : d.corners=l++c::r := by simp [l,Data.toUpper,corners_horizon d,afterH_start d,site,List.append_assoc]
  have tail (k : K) (hk : k∈c::r) := (after_horizon_axial d h).2 k (site ▸ List.mem_append_right _ hk)
  have hc : c∈d.lastPart := site ▸ List.mem_append_right _ (.head _)
  have time := (ordinary_time_frames d h).2 c hc
  have ord := after_horizon d h hc
  have eq := corner_product_right d h l c r cut (tail c (.head _)) time.1 time.2 (fun k hk => tail k (.tail _ hk))
  rw [prefix_pressure d h l c r cut tail ord] at eq
  exact ⟨sub_pos.mpr ord,eq,eq ▸ mul_le_mul_of_nonneg_left (pressures_lower d h _ (sub_pos.mpr ord)).1 (sq_nonneg _)⟩

theorem left_corner_pressure (d : Data) (h : Signed d) (l : List K) (c : K) (post : List K)
    (site : d.firstPart=l++c::post) :
    let r := post++d.horizonLower::d.afterH
    let s := d.A-c.atY
    let det := axisCross c.left.toFrame c.right.toFrame
    let U := -2*leftResidue l c r
    let L := 2*rightResidue l c r
    0<s ∧ U*L=det^2*leftPressure d s ∧ det^2*(1+1/s)≤U*L := by
  let r := post++d.horizonLower::d.afterH
  have cut : d.corners=l++c::r := by simp [r,corners_horizon d,site,List.append_assoc]
  have head (k : K) (hk : k∈l++[c]) := (before_horizon_axial d h).2 k (site ▸
    (show k∈l++c::post from by simpa only [List.append_assoc,List.singleton_append] using List.mem_append_left post hk))
  have hc : c∈d.firstPart := site ▸ List.mem_append_right _ (.head _)
  have time := (ordinary_time_frames d h).1 c hc
  have ord := before_horizon d h hc
  have eq := corner_product_left d h l c r cut ((before_horizon_axial d h).2 c hc) time.1 time.2
    (fun k hk => head k (List.mem_append_left _ hk))
  rw [suffix_pressure d h l c r cut head ord] at eq
  exact ⟨sub_pos.mpr ord,eq,eq ▸ mul_le_mul_of_nonneg_left (pressures_lower d h _ (sub_pos.mpr ord)).2 (sq_nonneg _)⟩

theorem balanced_corner_magnitudes {u l p t : ℝ} (positive : 0<u) (balance : u=l)
    (smooth : t^2=1) (law : u*l=t^2*p) : u=Real.sqrt p ∧ l=Real.sqrt p := by
  rw [smooth,one_mul,←balance] at law
  have e := congrArg Real.sqrt law
  rw [Real.sqrt_mul_self positive.le] at e
  exact ⟨e,balance ▸ e⟩

theorem right_local_balanced_pressure (d : Data) (h : Signed d)
    (pre : List K) (c : K) (r : List K) (site : d.lastPart=pre++c::r)
    (balance : let l := d.toUpper++d.horizonUpper::pre
               leftResidue l c r+rightResidue l c r=0)
    (smooth : (axisCross c.left.toFrame c.right.toFrame)^2=1) :
    let l := d.toUpper++d.horizonUpper::pre
    (-2:ℝ)*leftResidue l c r=Real.sqrt (rightPressure d (c.atY-d.B)) ∧
      2*rightResidue l c r=Real.sqrt (rightPressure d (c.atY-d.B)) := by
  let l := d.toUpper++d.horizonUpper::pre
  have cut : d.corners=l++c::r := by simp [l,Data.toUpper,corners_horizon d,afterH_start d,site,List.append_assoc]
  have cp := right_corner_pressure d h pre c r site
  have ord : d.B<c.atY := sub_pos.mp cp.1
  change leftResidue l c r+rightResidue l c r=0 at balance
  exact balanced_corner_magnitudes (mul_pos_of_neg_of_neg (by norm_num) (h.upperAxis l c r cut ord.ne'))
    (by linarith only [balance]) smooth cp.2.1

theorem left_local_balanced_pressure (d : Data) (h : Signed d)
    (l : List K) (c : K) (post : List K) (site : d.firstPart=l++c::post)
    (balance : let r := post++d.horizonLower::d.afterH
               leftResidue l c r+rightResidue l c r=0)
    (smooth : (axisCross c.left.toFrame c.right.toFrame)^2=1) :
    let r := post++d.horizonLower::d.afterH
    (-2:ℝ)*leftResidue l c r=Real.sqrt (leftPressure d (d.A-c.atY)) ∧
      2*rightResidue l c r=Real.sqrt (leftPressure d (d.A-c.atY)) := by
  let r := post++d.horizonLower::d.afterH
  have cut : d.corners=l++c::r := by simp [r,corners_horizon d,site,List.append_assoc]
  have cp := left_corner_pressure d h l c post site
  have ord : c.atY<d.A := sub_pos.mp cp.1
  have ab : d.A<d.B := lt_add_of_pos_right _ h.horizon
  change leftResidue l c r+rightResidue l c r=0 at balance
  exact balanced_corner_magnitudes (mul_pos_of_neg_of_neg (by norm_num) (h.upperAxis l c r cut (ord.trans ab).ne))
    (by linarith only [balance]) smooth cp.2.1

theorem right_balanced_pressure (d : Data) (h : Signed d) (balance : d.Balanced)
    (pre : List K) (c : K) (r : List K) (site : d.lastPart=pre++c::r)
    (smooth : (axisCross c.left.toFrame c.right.toFrame)^2=1) :
    let l := d.toUpper++d.horizonUpper::pre
    (-2:ℝ)*leftResidue l c r=Real.sqrt (rightPressure d (c.atY-d.B)) ∧
      2*rightResidue l c r=Real.sqrt (rightPressure d (c.atY-d.B)) := by
  apply right_local_balanced_pressure d h pre c r site _ smooth
  have ord := after_horizon d h (site ▸ List.mem_append_right _ (.head _))
  have ab : d.A<d.B := lt_add_of_pos_right _ h.horizon
  exact balance _ c r (by simp [Data.toUpper,corners_horizon d,afterH_start d,site,List.append_assoc])
    (ab.trans ord).ne' ord.ne'

theorem left_balanced_pressure (d : Data) (h : Signed d) (balance : d.Balanced)
    (l : List K) (c : K) (post : List K) (site : d.firstPart=l++c::post)
    (smooth : (axisCross c.left.toFrame c.right.toFrame)^2=1) :
    let r := post++d.horizonLower::d.afterH
    (-2:ℝ)*leftResidue l c r=Real.sqrt (leftPressure d (d.A-c.atY)) ∧
      2*rightResidue l c r=Real.sqrt (leftPressure d (d.A-c.atY)) := by
  apply left_local_balanced_pressure d h l c post site _ smooth
  have ord := before_horizon d h (site ▸ List.mem_append_right _ (.head _))
  have ab : d.A<d.B := lt_add_of_pos_right _ h.horizon
  exact balance l c _ (by simp [corners_horizon d,site,List.append_assoc]) ord.ne (ord.trans ab).ne

#print axioms right_local_balanced_pressure
#print axioms left_local_balanced_pressure
#print axioms right_balanced_pressure
#print axioms left_balanced_pressure
#print axioms right_corner_pressure
#print axioms left_corner_pressure
#print axioms balanced_corner_magnitudes
end
end VacuumBlackHoles.GeneralTransfer
