import VacuumBlackHoles.SplitRingNative
import VacuumBlackHoles.SplitRingWitness

/-! Non-vacuity in the raw interface for the primitive split exclusion. -/
namespace VacuumBlackHoles.Split.NativeRingWitness
noncomputable section
open GeneralTransfer SameSide PublishedGeometry
open scoped Matrix

private abbrev D := staticSplitRing.asRod .D
private abbrev E := staticSplitRing.asRod .E
def data : GeneralTransfer.Data := ⟨0,0,0,0,[D],[E]⟩
private abbrev o := Order.ofData data D E

private theorem actual_order : o=staticSplitRing.order := by
  let p := staticSplitRing
  have norm : normalize data D E 1 1=p := by
    unfold normalize
    rw [(canonical_jumps staticSplitRing).1,(canonical_jumps staticSplitRing).2.1]
    norm_num [data,staticSplitRing,Data.asRod,p]
  have inputs := normalized_exteriors data D E 1 1 rfl rfl
  rw [norm] at inputs
  obtain ⟨L,H,R⟩ := inputs rfl rfl
  change (Order.mk _)=(Order.mk _)
  congr 1
  funext k
  cases k with
  | L => exact L
  | H => exact H
  | R => exact R
  | D => rfl
  | E => rfl

private theorem cut_shape (l : List K) (c : K) (r : List K) (cut : data.corners=l++c::r) :
    ∃ i : Corner,l=o.before i.lo ∧ c=o.node i ∧ r=o.after i.hi := by
  rw [Order.corners data D E rfl rfl] at cut
  change [o.node .LD,o.node .DH,o.node .HE,o.node .ER]=l++c::r at cut
  cases l with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj cut
    exact ⟨.LD,rfl,rfl,rfl⟩
  | cons x l =>
    obtain ⟨rfl,h₁⟩ := List.cons.inj cut
    cases l with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h₁
      exact ⟨.DH,rfl,rfl,rfl⟩
    | cons x l =>
      obtain ⟨rfl,h₂⟩ := List.cons.inj h₁
      cases l with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj h₂
        exact ⟨.HE,rfl,rfl,rfl⟩
      | cons x l =>
        obtain ⟨rfl,h₃⟩ := List.cons.inj h₂
        cases l with
        | nil =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj h₃
          exact ⟨.ER,rfl,rfl,rfl⟩
        | cons x l => simp at h₃

private theorem normals {a : GeneralTransfer.R} (ha : a=D ∨ a=E) : Chain.NormalAxis a := by
  rcases ha with rfl|rfl <;> refine ⟨?_,rfl,rfl,by norm_num [Data.asRod,staticSplitRing]⟩
  all_goals
    constructor
    all_goals first
      | exact (frame_cancel staticSplitRing _).1
      | exact (frame_cancel staticSplitRing _).2
      | norm_num [Data.asRod,Data.frame,staticSplitRing,lowerTimeZero,upperTimeZero,spatialDet]

private theorem same_reading (k i) : o.r k i=staticSplitRing.r k i := by
  rw [actual_order,chart_residue]

theorem signed : GeneralTransfer.Signed data := by
  have hs := staticSplitRing_signed
  have nodes := Order.corners data D E rfl rfl
  have ends := Order.horizon_nodes data D E rfl
  have align (i : Corner) := o.residues i
  obtain ⟨lower,upper⟩ := Order.horizon_readings data D E rfl rfl
  change data.Hminus = -2*o.r .H .DH at lower
  change data.Hplus = 2*o.r .H .HE at upper
  rw [same_reading] at upper lower
  refine ⟨by norm_num [GeneralTransfer.Data.h,GeneralTransfer.Data.charges,SameSide.Data.h,data],
    (fun a ha => normals (by simpa [GeneralTransfer.Data.axes,data] using ha)),?_,
    by linarith [hs.hp],by linarith [hs.hm],?_,?_⟩
  · intro y
    change (Split.C*forwardProduct data.corners y).IsSymm
    rw [nodes]
    change (o.spectral y).IsSymm
    rw [actual_order,chart_spectral]
    exact hs.symmetry y
  · intro l c r cut ex
    obtain ⟨i,rfl,rfl,rfl⟩ := cut_shape l c r cut
    rw [(align i).1,same_reading]
    cases i with
    | LD => exact hs.l
    | DH => exact hs.dp
    | HE => exact (ex ends.2.symm).elim
    | ER => exact hs.ep
  · intro l c r cut ex
    obtain ⟨i,rfl,rfl,rfl⟩ := cut_shape l c r cut
    rw [(align i).2,same_reading]
    cases i with
    | LD => exact hs.dm
    | DH => exact (ex ends.1.symm).elim
    | HE => exact hs.em
    | ER => exact hs.r

theorem admissible : GeneralTransfer.AdmissibleLattice data := by
  let v : PrimitiveAxis := ⟨1,1,by decide⟩
  refine ⟨[v],[v],?_,?_,by decide,by decide⟩ <;>
    simp [data,direction,v,PrimitiveAxis.vector,Data.asRod,Data.frame,staticSplitRing]

theorem control : GeneralTransfer.Signed data ∧ GeneralTransfer.AdmissibleLattice data ∧
    data.leftAxes.length=1 ∧ data.rightAxes.length=1 ∧ data.index=0 ∧ ¬ data.Balanced := by
  have zero : data.index=0 := by
    norm_num [GeneralTransfer.Data.index,GeneralTransfer.Data.leftNeighbor,GeneralTransfer.Data.rightNeighbor,
      Chain.lastRod,data,Data.asRod,Data.frame,staticSplitRing,direction,General.wedge]
  exact ⟨signed,admissible,rfl,rfl,zero,five_rod_split_ring_unbalanced data signed admissible rfl rfl zero⟩

#print axioms control
end
end VacuumBlackHoles.Split.NativeRingWitness
