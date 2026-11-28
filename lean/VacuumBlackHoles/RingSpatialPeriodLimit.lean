import VacuumBlackHoles.RingSpatialPeriodRows
import VacuumBlackHoles.RingExteriorSpinMoment

/-! At infinity the normalized exterior rows of a spatial period relation
retain a single first-order component on each side. Those two components
have different angular indices, so the contracted second coefficient vanishes. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer Matrix SameSide Filter Finset
open scoped Matrix Topology

/-- A real linear relation among genuine native axis generators. Either
exterior is allowed among its terms, and coefficients can vanish. -/
structure Relation (d : GeneralTransfer.Data) where
  count : ℕ
  pos : Fin count→ℕ
  coefficient : Fin count→ℝ
  bound : ∀i,pos i≤d.corners.length
  axial : ∀i,Axial (rodAt d (pos i)).toFrame
  first : (∑i,coefficient i*(rodAt d (pos i)).inv 2 1)=0
  second : (∑i,coefficient i*(rodAt d (pos i)).inv 2 2)=0

def Relation.read {d : GeneralTransfer.Data} (a : Relation d) (f : ℕ→ℝ) :=
  ∑i,a.coefficient i*f (a.pos i)

theorem Relation.read_add {d : GeneralTransfer.Data} (a : Relation d) (f g : ℕ→ℝ) :
    a.read (fun p=>f p+g p)=a.read f+a.read g:=by simp [Relation.read,mul_add,sum_add_distrib]
theorem Relation.read_sub {d : GeneralTransfer.Data} (a : Relation d) (f g : ℕ→ℝ) :
    a.read (fun p=>f p-g p)=a.read f-a.read g:=by simp [Relation.read,mul_sub,sum_sub_distrib]
theorem Relation.read_scale {d : GeneralTransfer.Data} (a : Relation d) (c : ℝ) (f : ℕ→ℝ) :
    a.read (fun p=>c*f p)=c*a.read f:=by simp [Relation.read,mul_sum,mul_left_comm]
theorem Relation.read_scale_right {d : GeneralTransfer.Data} (a : Relation d) (c : ℝ) (f : ℕ→ℝ) :
    a.read (fun p=>f p*c)=a.read f*c:=by simp [Relation.read,sum_mul,mul_assoc]

def leftRowSum (d : GeneralTransfer.Data) (a : Relation d) (y : ℝ) (j : Fin 3) :=
  a.read (fun p=>L d p y j)
def rightRowSum (d : GeneralTransfer.Data) (a : Relation d) (y : ℝ) (j : Fin 3) :=
  a.read (fun p=>Rr d p y j)

private theorem relation_limit {d : GeneralTransfer.Data} (a : Relation d) (f : ℕ→ℝ→ℝ) (c v : ℕ→ℝ)
    (moment : a.read c=0) (lim : ∀i,Tendsto (fun y=>y*(f (a.pos i) y-c (a.pos i))) atTop (𝓝 (v (a.pos i)))) :
    Tendsto (fun y=>y*a.read (fun p=>f p y)) atTop (𝓝 (a.read v)):=by
  have bound:=tendsto_finsetSum univ fun i _=>(lim i).const_mul (a.coefficient i)
  apply bound.congr
  intro y
  change (∑i,a.coefficient i*(y*(f (a.pos i) y-c (a.pos i))))=y*a.read (fun p=>f p y)
  calc _ = a.read (fun p=>y*(f p y-c p)):=rfl
       _ = _:=by rw [a.read_scale,a.read_sub,moment,sub_zero]

theorem row_limits (d : GeneralTransfer.Data) (h : Signed d) (a : Relation d) :
    ∃ l r : ℝ,
      Tendsto (fun y=>y*leftRowSum d a y 0) atTop (𝓝 0) ∧
      Tendsto (fun y=>y*leftRowSum d a y 1) atTop (𝓝 0) ∧
      Tendsto (fun y=>y*leftRowSum d a y 2) atTop (𝓝 l) ∧
      Tendsto (fun y=>y*rightRowSum d a y 0) atTop (𝓝 0) ∧
      Tendsto (fun y=>y*rightRowSum d a y 1) atTop (𝓝 r) ∧
      Tendsto (fun y=>y*rightRowSum d a y 2) atTop (𝓝 0):=by
  classical
  let v:=fun p=> (rodAt d p).inv 2 1
  let w:=fun p=> (rodAt d p).inv 2 2
  have first : a.read v=0:=a.first
  have second : a.read w=0:=a.second
  have zero : a.read (fun _=>0)=0:=by simp [Relation.read]
  have minus (f : ℕ→ℝ) (z : a.read f=0) : a.read (fun p=> -f p)=0:=by
    rw [show a.read (fun p=> -f p)= -a.read f by simp [Relation.read,mul_neg,sum_neg_distrib],z,neg_zero]
  have lt (i : Fin a.count) := axial_left_limit d h (a.bound i) (a.axial i)
  have rt (i : Fin a.count) := axial_right_limit d h (a.bound i) (a.axial i)
  have extend (p : ℕ) : ∃ l r : ℝ,∀ i : Fin a.count,a.pos i=p →
      Tendsto (fun y=>y*(L d p y 2-w p)) atTop (𝓝 l) ∧
      Tendsto (fun y=>y*(Rr d p y 1-v p)) atTop (𝓝 r):=by
    by_cases present : ∃ i : Fin a.count,a.pos i=p
    · obtain ⟨i,rfl⟩:=present
      obtain ⟨⟨l,lh⟩,⟨r,rh⟩⟩:=corrections d h _ (a.bound i) (a.axial i)
      exact ⟨l,r,fun _ _=>⟨lh,rh⟩⟩
    · exact ⟨0,0,fun i hi=>(present ⟨i,hi⟩).elim⟩
  choose l r lr using extend
  refine ⟨a.read l,a.read r,?_,?_,?_,?_,?_,?_⟩
  · simpa only [leftRowSum,zero] using relation_limit a (fun p y=>L d p y 0) _ (fun _=>0) zero
      (fun i=>by simpa only [sub_zero, L] using (lt i).time)
  · simpa only [leftRowSum,minus v first] using relation_limit a (fun p y=>L d p y 1) _ (fun p=> -v p) zero
      (fun i=>by simpa only [sub_zero, L, v] using (lt i).first)
  · exact relation_limit a _ _ _ second (fun i=>(lr _ i rfl).1)
  · simpa only [rightRowSum,zero] using relation_limit a (fun p y=>Rr d p y 0) _ (fun _=>0) zero
      (fun i=>by simpa only [sub_zero, Rr] using (rt i).time)
  · exact relation_limit a _ _ _ first (fun i=>(lr _ i rfl).2)
  · simpa only [rightRowSum,minus w second] using relation_limit a (fun p y=>Rr d p y 2) _ (fun p=> -w p) zero
      (fun i=>by simpa only [sub_zero, Rr, w] using (rt i).second)

def crossSum (d : GeneralTransfer.Data) (a b : Relation d) (y : ℝ) :=
  a.read (fun p=>b.read (fun q=>cross d p q y 2 2))

theorem crossSum_eq (d : GeneralTransfer.Data) (a b : Relation d) (y : ℝ) :
    crossSum d a b y=leftRowSum d a y 0*rightRowSum d b y 0-
      leftRowSum d a y 1*rightRowSum d b y 1+leftRowSum d a y 2*rightRowSum d b y 2:=by
  have inner (p : ℕ) : b.read (fun q=>cross d p q y 2 2)=
      L d p y 0*rightRowSum d b y 0-L d p y 1*rightRowSum d b y 1+L d p y 2*rightRowSum d b y 2:=by
    simp only [cross,mixed_row_entry,L,Rr,b.read_add,b.read_sub,b.read_scale,rightRowSum]
  simp only [crossSum,inner,a.read_add,a.read_sub,a.read_scale_right,leftRowSum]

theorem relation_decay (d : GeneralTransfer.Data) (h : Signed d) (a b : Relation d) :
    Tendsto (fun y=>y^2*crossSum d a b y) atTop (𝓝 0):=by
  obtain ⟨l,_,l0,l1,l2,_⟩:=row_limits d h a
  obtain ⟨_,r,_,_,_,r0,r1,r2⟩:=row_limits d h b
  have lim:=((l0.mul r0).sub (l1.mul r1)).add (l2.mul r2)
  simp only [zero_mul,mul_zero,sub_zero,add_zero] at lim
  apply lim.congr
  intro y
  rw [crossSum_eq];ring

#print axioms row_limits
#print axioms relation_decay
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
