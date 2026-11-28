import VacuumBlackHoles.RingAdmissibleData

/-! At index zero the two primitive horizon neighbors agree up to sign,
including cases where a neighbor is itself a semi-infinite rod. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide PublishedGeometry

theorem horizon_labels (d : Data) (lattice : AdmissibleLattice d) :
    ∃ u v : PrimitiveAxis,direction d.leftNeighbor=u.vector ∧ direction d.rightNeighbor=v.vector :=by
  obtain ⟨ls,rs,l,r,_,_⟩:=lattice
  have read (a : R) (xs : List R) : direction (Chain.lastRod a xs)=(xs.map direction).getLastD (direction a):=by
    induction xs generalizing a with
    | nil=>rfl
    | cons b xs ih=>simpa only [Chain.lastRod,List.map_cons,List.getLastD_cons] using ih b
  refine ⟨ls.getLastD leftExterior,rs.headD rightExterior,?_,?_⟩
  · change direction (Chain.lastRod d.L d.leftAxes)=_
    rw [read,l,show direction d.L=leftExterior.vector by simp [direction,Data.L,leftRod,leftExterior,PrimitiveAxis.vector]]
    exact List.getLastD_map
  · have atHead : direction d.rightNeighbor=(d.rightAxes.map direction).headD (direction d.right):=by
      unfold Data.rightNeighbor;cases d.rightAxes <;> rfl
    rw [atHead,r,show direction d.right=rightExterior.vector by
        simp [direction,Data.right,rightExterior,PrimitiveAxis.vector]]
    exact List.headD_map

theorem primitive_parallel (u v : PrimitiveAxis) (det : u.determinant v=0) :
    (v.first=u.first ∧ v.second=u.second) ∨ (v.first= -u.first ∧ v.second= -u.second) :=by
  have bez (a : PrimitiveAxis) : ∃ s t : ℤ,s*a.first+t*a.second=1:=by
    refine ⟨a.first.gcdA a.second,a.first.gcdB a.second,?_⟩
    have eq:=Int.gcd_eq_gcd_ab a.first a.second
    rw [show a.first.gcd a.second=1 from a.primitive] at eq
    simpa [mul_comm] using eq.symm
  obtain ⟨a,b,bu⟩:=bez u
  obtain ⟨c,e,bv⟩:=bez v
  let k:=a*v.first+b*v.second
  change u.first*v.second-u.second*v.first=0 at det
  have x : k*u.first=v.first:=by dsimp [k];linear_combination v.first*bu+b*det
  have y : k*u.second=v.second:=by dsimp [k];linear_combination v.second*bu-a*det
  have div : k∣(1:ℤ):=⟨c*u.first+e*u.second,by rw [←bv,←x,←y];ring⟩
  have sign:=Int.isUnit_iff.mp (isUnit_of_dvd_one div)
  rcases sign with pos|neg
  · exact Or.inl ⟨by simpa [pos] using x.symm,by simpa [pos] using y.symm⟩
  · exact Or.inr ⟨by simpa [neg] using x.symm,by simpa [neg] using y.symm⟩

theorem horizon_directions_eq_or_neg (d : Data) (lat : AdmissibleLattice d) (ring : d.index=0) :
    direction d.rightNeighbor=direction d.leftNeighbor ∨
    direction d.rightNeighbor= -direction d.leftNeighbor :=by
  obtain ⟨u,v,l,r⟩:=horizon_labels d lat
  have det:=index_eq_int d u.first u.second v.first v.second l r
  rw [ring] at det
  have z : (|u.determinant v|:ℤ)=0:=by exact_mod_cast det.symm
  obtain pos|neg:=primitive_parallel u v (abs_eq_zero.mp z)
  · left;rw [l,r];simp [PrimitiveAxis.vector,pos.1,pos.2]
  · right;rw [l,r];funext i;fin_cases i <;> simp [PrimitiveAxis.vector,neg.1,neg.2]

#print axioms horizon_directions_eq_or_neg
end
end VacuumBlackHoles.GeneralTransfer
