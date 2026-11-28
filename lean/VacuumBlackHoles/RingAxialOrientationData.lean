import VacuumBlackHoles.RingAxialOrientation

/-! Transfer the entire signed and balanced native system under simultaneous
changes of representatives for finite axes. The exterior rods keep their
asymptotically fixed signs and neither angular momentum changes. -/
namespace VacuumBlackHoles.GeneralTransfer.AxialOrientation
noncomputable section
open Matrix SameSide PublishedGeometry
open scoped Matrix

def other (d : Data) : Data:={d with leftAxes:=d.leftAxes.map changeRod,rightAxes:=d.rightAxes.map changeRod}

theorem horizon_fixed (d : Data) : changeRod d.H=d.H:=by
  simp [changeRod,Data.H,Data.charges,SameSide.Data.horizon]
theorem exterior_fixed (d : Data) : changeRod d.L=d.L ∧ changeRod d.right=d.right:=by
  constructor <;> simp [changeRod,Data.L,leftRod,Data.right]
theorem finite_eq (d : Data) : (other d).finite=d.finite.map changeRod:=by
  change (d.leftAxes.map changeRod++d.H::d.rightAxes.map changeRod)=(d.leftAxes++d.H::d.rightAxes).map changeRod
  simp [horizon_fixed]

theorem total_eq (d : Data) : (other d).totalJump=d.totalJump:=by
  have law (a : R) : forwardJump (changeRod a)=forwardJump a:=by unfold changeRod;split;exact flip_jump a;rfl
  simp only [Data.totalJump,finite_eq,List.map_map]
  congr 2
  funext a;exact law a

theorem ends_eq (d : Data) : (other d).L=d.L ∧ (other d).right=d.right:=by
  simp [Data.L,Data.right,total_eq]
theorem lastY_eq (y : ℝ) (ls : List R) : Chain.lastY y (ls.map changeRod)=Chain.lastY y ls:=by
  induction ls generalizing y with
  | nil => rfl
  | cons a ls ih=>simp [Chain.lastY,length_change,ih]
theorem lastRod_eq (a : R) (rs : List R) : Chain.lastRod (changeRod a) (rs.map changeRod)=changeRod (Chain.lastRod a rs):=by
  induction rs generalizing a with
  | nil=>rfl
  | cons a rs ih=>simp [Chain.lastRod,ih]

theorem coords (d : Data) : (other d).A=d.A ∧ (other d).B=d.B:=by
  have a : (other d).A=d.A:=lastY_eq 0 d.leftAxes
  exact ⟨a,by rw [Data.B,Data.B,a];rfl⟩

theorem corner_groups (d : Data) :
    (other d).corners=d.corners.map changeNode ∧
    (other d).firstPart=d.firstPart.map changeNode ∧
    (other d).horizonLower=changeNode d.horizonLower ∧
    (other d).horizonUpper=changeNode d.horizonUpper ∧
    (other d).afterH=d.afterH.map changeNode ∧
    (other d).lastPart=d.lastPart.map changeNode :=by
  have ⟨l,r⟩:=ends_eq d
  have ⟨gl,gr⟩:=exterior_fixed d
  have ⟨aa,bb⟩:=coords d
  have H : (other d).H=changeRod d.H:=(horizon_fixed d).symm
  have le : (other d).leftNeighbor=changeRod d.leftNeighbor:=by
    unfold Data.leftNeighbor
    rw [l];simpa only [other,gl] using lastRod_eq d.L d.leftAxes
  have ri : (other d).rightNeighbor=changeRod d.rightNeighbor:=by
    unfold Data.rightNeighbor
    rw [r]
    change (d.rightAxes.map changeRod).head?.getD d.right=_
    cases d.rightAxes <;> simp [gr]
  have raw : (other d).afterH=d.afterH.map changeNode:=by
    unfold Data.afterH
    rw [bb,H,r];simpa only [other,List.map_append,List.map_cons,List.map_nil,gr] using junction_map d.B d.H (d.rightAxes++[d.right])
  refine ⟨?_,?_,?_,?_,raw,?_⟩
  · unfold Data.corners
    rw [l,finite_eq,r];simpa only [List.map_append,List.map_cons,List.map_nil,gl,gr] using junction_map 0 d.L (d.finite++[d.right])
  · unfold Data.firstPart;rw [l];simpa only [other,gl] using junction_map 0 d.L d.leftAxes
  · simp only [Data.horizonLower,changeNode,aa,le,H]
  · simp only [Data.horizonUpper,changeNode,bb,H,ri]
  · unfold Data.lastPart;rw [raw];cases d.afterH <;> rfl

private theorem recover (xs : List K) (l : List K) (n : K) (r : List K)
    (eq : xs.map changeNode=l++n::r) : ∃ ll c rr,xs=ll++c::rr ∧ l=ll.map changeNode ∧ n=changeNode c ∧ r=rr.map changeNode :=by
  induction l generalizing xs with
  | nil =>
    cases xs with
    | nil=>simp at eq
    | cons c xs=>
      have ⟨en,er⟩:=List.cons.inj eq
      exact ⟨[],c,xs,rfl,rfl,en.symm,er.symm⟩
  | cons k l ih=>
    cases xs with
    | nil=>simp at eq
    | cons b xs=>
      have ⟨ek,eq⟩:=List.cons.inj eq
      obtain ⟨ll,c,rr,orig,el,en,er⟩:=ih xs eq
      exact ⟨b::ll,c,rr,by simp [orig],by simp [el,ek],en,er⟩

theorem signed (d : Data) (h : Signed d) : Signed (other d) :=by
  obtain ⟨corn,first,lower,upper,after,last⟩:=corner_groups d
  have pre : (other d).firstPart++[(other d).horizonLower]=(d.firstPart++[d.horizonLower]).map changeNode:=by
    simp [first,lower]
  have hlower : (other d).Hminus=d.Hminus:=by
    unfold Data.Hminus;rw [first,lower,after,(residues _ _ _).2]
  have hupper : (other d).Hplus=d.Hplus:=by
    unfold Data.Hplus;rw [pre,upper,last,(residues _ _ _).1]
  refine ⟨h.horizon,?_,?_,by rw [hupper];exact h.upperH,by rw [hlower];exact h.lowerH,?_,?_⟩
  · intro a ha
    change a∈d.leftAxes.map changeRod++d.rightAxes.map changeRod at ha
    rw [←List.map_append] at ha
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    have norm:=h.axes b hb
    rw [normal_change b norm];exact flip_normal b norm
  · intro y
    rw [Data.spectral,corn,(products _ _).1];exact h.symmetry y
  · intro l k r eq ne
    obtain ⟨ll,c,rr,orig,rfl,rfl,rfl⟩:=recover d.corners l k r (corn.symm.trans eq)
    rw [(residues _ _ _).1]
    exact h.upperAxis _ _ _ orig ((coords d).2 ▸ ne)
  · intro l k r eq ne
    obtain ⟨ll,c,rr,orig,rfl,rfl,rfl⟩:=recover d.corners l k r (corn.symm.trans eq)
    rw [(residues _ _ _).2]
    exact h.lowerAxis _ _ _ orig ((coords d).1 ▸ ne)

theorem balanced (d : Data) (bal : d.Balanced) : (other d).Balanced:=by
  intro l k r eq na nb
  obtain ⟨ll,c,rr,orig,rfl,rfl,rfl⟩:=recover d.corners l k r ((corner_groups d).1.symm.trans eq)
  rw [(residues _ _ _).1,(residues _ _ _).2]
  exact bal _ _ _ orig ((coords d).1 ▸ na) ((coords d).2 ▸ nb)

def negPrimitive (v : PrimitiveAxis) : PrimitiveAxis:=⟨-v.first,-v.second,by simpa using v.primitive⟩

private theorem det_pair (u v : PrimitiveAxis) :
    ((negPrimitive u).determinant (negPrimitive v)).natAbs=(u.determinant v).natAbs ∧
    ((negPrimitive u).determinant v).natAbs=(u.determinant v).natAbs ∧
    (u.determinant (negPrimitive v)).natAbs=(u.determinant v).natAbs:=by
  have p : (negPrimitive u).determinant (negPrimitive v)=u.determinant v:=by simp [negPrimitive,PrimitiveAxis.determinant]
  have l : (negPrimitive u).determinant v= -(u.determinant v):=by simp [negPrimitive,PrimitiveAxis.determinant];ring
  have r : u.determinant (negPrimitive v)= -(u.determinant v):=by simp [negPrimitive,PrimitiveAxis.determinant];ring
  simp [p,l,r]

private theorem right_chain (rs : List PrimitiveAxis) (e : PrimitiveAxis)
    (old : (rs++[e]).IsChain (fun v w=>(v.determinant w).natAbs=1)) :
    (rs.map negPrimitive++[e]).IsChain (fun v w=>(v.determinant w).natAbs=1):=by
  induction rs with
  | nil=>simp
  | cons a rs ih=>
    cases rs with
    | nil=>simpa [(det_pair a e).2.1] using old
    | cons b rs=>
      obtain ⟨ab,rest⟩:=List.isChain_cons_cons.mp old
      exact List.isChain_cons_cons.mpr ⟨(det_pair a b).1 ▸ ab,ih rest⟩

theorem lattice_right (d : Data) (h : Signed d) (lattice : AdmissibleLattice d) (left : d.leftAxes=[]) :
    AdmissibleLattice (other d):=by
  obtain ⟨_,rs,_,r,_,ord⟩:=lattice
  refine ⟨[],rs.map negPrimitive,by simp [other,left],?_,by simp,right_chain rs rightExterior ord⟩
  have read (a : R) (ha : a∈d.rightAxes) : direction (changeRod a)= -direction a:=by
    rw [normal_change a (h.axes a (List.mem_append_right _ ha))]
    funext i;fin_cases i <;> simp [direction,flip_row]
  have labels (v : PrimitiveAxis) : (negPrimitive v).vector= -v.vector:=by
    funext i;fin_cases i <;> simp [PrimitiveAxis.vector,negPrimitive]
  calc
    _=(d.rightAxes.map direction).map Neg.neg :=by
      change (d.rightAxes.map changeRod).map direction=_
      simp only [List.map_map]
      exact List.map_congr_left read
    _=_ :=by rw [r];simp [List.map_map,Function.comp_def,labels]

#print axioms signed
#print axioms balanced
#print axioms lattice_right
end
end VacuumBlackHoles.GeneralTransfer.AxialOrientation
