import VacuumBlackHoles.RingOneSidedOriented
import VacuumBlackHoles.RingAxialOrientationData
import VacuumBlackHoles.RingEitherMomentumClassification

/-! All-count, two-spin classification of one-sided single-horizon ring
diagrams. Every generator comes from the input primitive angular lattice. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open Matrix SameSide PublishedGeometry
open scoped Matrix

theorem right_only_ring_unbalanced (d : Data) (h : Signed d) (lat : AdmissibleLattice d)
    (left : d.leftAxes=[]) (many : 2≤d.rightAxes.length) (ring : d.index=0) : ¬d.Balanced := by
  obtain ⟨a,b,rest,order⟩ : ∃ a b rest,d.rightAxes=a::b::rest :=by
    rcases eq:d.rightAxes with _|⟨a,_|⟨b,rs⟩⟩ <;> simp [eq] at many
    exact ⟨a,b,rs,rfl⟩
  obtain ⟨u,_,du,_,_⟩:=OneSided.first_two_labels d lat a b rest order
  have idx:=index_eq_int d 0 1 u.first u.second
    (by simp [Data.leftNeighbor,Data.L,leftRod,left,Chain.lastRod,direction])
    (by simpa [Data.rightNeighbor,order,PrimitiveAxis.vector] using du)
  rw [ring] at idx
  have zero : u.first=0:=by simpa using idx.symm
  have unit : u.second.natAbs=1:=by simpa [zero] using u.primitive
  have abs : |u.second|=1:=by simpa using (show (u.second.natAbs:ℤ)=1 by exact_mod_cast unit)
  have sm : |(u.second:ℝ)|=1:=by exact_mod_cast abs
  have ax : a.inv 2 1=0:=by have read:=congrFun du 0;change a.inv 2 1=(u.first:ℝ) at read;simpa [zero] using read
  have ay : a.inv 2 2=(u.second:ℝ):=congrFun du 1
  have normal:=h.axes a (by simp [Data.axes,order])
  have at0:=normal.frame.inv_lower.2
  have sg : (u.second:ℝ)=1 ∨ (u.second:ℝ)= -1:=(abs_eq (by norm_num : (0:ℝ)≤1)).mp sm
  rcases sg with up|down
  · have dir : a.inv 2=![0,0,1]:=by
      funext i;fin_cases i <;> simp [at0,ax,ay,up]
    exact OneSided.oriented_ring_unbalanced d h lat left many a (b::rest) order dir
  · intro bal
    let d':=AxialOrientation.other d
    let a':=AxialOrientation.changeRod a
    have l' : d'.leftAxes=[]:=by simp [d',AxialOrientation.other,left]
    have many' : 2≤d'.rightAxes.length:=by simpa [d',AxialOrientation.other] using many
    have r' : d'.rightAxes=a'::(b::rest).map AxialOrientation.changeRod :=by simp [d',AxialOrientation.other,order,a']
    have dir : a'.inv 2=![0,0,1]:=by
      change (AxialOrientation.changeRod a).inv 2=_
      rw [AxialOrientation.normal_change a normal]
      funext i;fin_cases i <;> simp [AxialOrientation.flip_row,at0,ax,ay,down]
    exact OneSided.oriented_ring_unbalanced d' (AxialOrientation.signed d h)
      (AxialOrientation.lattice_right d h lat left) l' many' a' _ r' dir (AxialOrientation.balanced d bal)

theorem reversal_index (d : Data) : (Reversal.mirror d).index=d.index:=by
  have ll : direction (Reversal.mirror d).leftNeighbor=Reversal.swapVector (direction d.rightNeighbor):=by
    cases eq:d.rightAxes with
    | nil=>simp [Reversal.mirror,Data.leftNeighbor,Data.rightNeighbor,eq,Chain.lastRod,
        direction,Reversal.swapVector,Data.L,leftRod,Data.right]
    | cons a rs=>
      simp only [Reversal.mirror,Data.leftNeighbor,Data.rightNeighbor,eq,List.reverse_cons,List.map_append,
        List.map_cons,List.map_nil,Chain.lastRod_append,Chain.lastRod,List.head?_cons,Option.getD_some,Reversal.axis_direction]
  have rr : direction (Reversal.mirror d).rightNeighbor=Reversal.swapVector (direction d.leftNeighbor):=by
    rcases List.eq_nil_or_concat' d.leftAxes with eq|⟨rs,a,eq⟩
    · simp [Reversal.mirror,Data.leftNeighbor,Data.rightNeighbor,eq,Chain.lastRod,
        direction,Reversal.swapVector,Data.L,leftRod,Data.right]
    · simp [Reversal.mirror,Data.leftNeighbor,Data.rightNeighbor,eq,Chain.lastRod_append,Chain.lastRod,Reversal.axis_direction]
  rw [Data.index,Data.index,ll,rr]
  simp [General.wedge,Reversal.swapVector,mul_comm]

theorem one_sided_balanced_ring (d : Data) (h : Signed d) (lat : AdmissibleLattice d) (bal : d.Balanced)
    (side : d.leftAxes=[] ∨ d.rightAxes=[]) (ring : d.index=0) : d.leftAxes.length+d.rightAxes.length=1 :=by
  have nonempty : d.leftAxes≠[] ∨ d.rightAxes≠[]:=by
    by_contra! bad
    norm_num [Data.index,Data.leftNeighbor,Data.rightNeighbor,bad.1,bad.2,Chain.lastRod,direction,
      General.wedge,Data.L,leftRod,Data.right] at ring
  rcases side with l|r
  · have few : ¬2≤d.rightAxes.length:=fun many=>right_only_ring_unbalanced d h lat l many ring bal
    have pos:=List.length_pos_iff.mpr (nonempty.resolve_left (by simp [l]))
    simp [l];omega
  · have old : (Reversal.mirror d).index=0:=(reversal_index d).trans ring
    have few : ¬2≤d.leftAxes.length:=by
      intro many
      apply right_only_ring_unbalanced (Reversal.mirror d) (Reversal.signed d h) (Reversal.lattice d lat)
        (by simp [Reversal.mirror,r]) (by simpa [Reversal.mirror] using many) old
      exact Reversal.balanced d h bal
    have pos:=List.length_pos_iff.mpr (nonempty.resolve_right (by simp [r]))
    simp [r];omega

theorem published_one_sided_balanced_ring {Q S : Type*} [TopologicalSpace Q]
    [TopologicalSpace S] {project : S→Q} {gram : Q→M} (i : PublishedGeometricInputs project gram)
    (side : i.orbitRods.rods.leftAxes=[] ∨ i.orbitRods.rods.rightAxes=[])
    (ring : i.orbitRods.rods.index=0) : i.orbitRods.rods.FourRodRing :=by
  obtain ⟨h,bal,lat⟩:=published_admissible i
  have eq : i.matrixForm.data.index=0:=by rw [i.matrixForm.index_eq,ring,Nat.cast_zero]
  have ll:=congrArg List.length i.matrixForm.leftVectors
  have rr:=congrArg List.length i.matrixForm.rightVectors
  simp only [List.length_map,RodDiagram.leftLabels,RodDiagram.rightLabels] at ll rr
  have native : i.matrixForm.data.leftAxes=[] ∨ i.matrixForm.data.rightAxes=[]:=by
    rcases side with l|r
    · exact Or.inl (List.length_eq_zero_iff.mp (by simpa [l] using ll))
    · exact Or.inr (List.length_eq_zero_iff.mp (by simpa [r] using rr))
  have count:=one_sided_balanced_ring _ h lat bal native eq
  exact fourRodRing_of_one_index_zero _ (by omega) ring

theorem balanced_one_sided_control :
    let d:=Witness.ringData
    Signed d ∧ AdmissibleLattice d ∧ d.Balanced ∧ d.index=0 ∧ d.leftAxes=[] ∧
      d.leftAxes.length+d.rightAxes.length=1 :=by
  dsimp only
  obtain ⟨h,b,idx⟩:=Witness.ring_witness
  have lat:=(published_admissible PublishedExamples.balancedRingInputs).2.2
  exact ⟨h,lat,b,idx,rfl,one_sided_balanced_ring _ h lat b (.inl rfl) idx⟩

theorem two_spin_one_sided_control :
    let d:=TwoSpinRing.data
    Signed d ∧ AdmissibleLattice d ∧ d.Balanced ∧ d.index=0 ∧
    d.j1≠0 ∧ d.j2≠0 ∧ d.leftAxes.length+d.rightAxes.length=1 :=by
  dsimp only
  obtain ⟨h,b,idx,j1,j2,_,_⟩:=TwoSpinRing.control
  exact ⟨h,ring_lattice,b,idx,j1,j2,one_sided_balanced_ring _ h ring_lattice b (.inl rfl) idx⟩

#print axioms two_spin_one_sided_control
#print axioms right_only_ring_unbalanced
#print axioms reversal_index
#print axioms one_sided_balanced_ring
#print axioms published_one_sided_balanced_ring
#print axioms balanced_one_sided_control
end
end VacuumBlackHoles.GeneralTransfer
