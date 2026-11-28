import VacuumBlackHoles.RingSplitShiftedTime
import VacuumBlackHoles.RingProjectedSpinMass

/-! The signed mixed first moment restricted to the populated left chain,
its weighted Cauchy bound, and the retained lower-horizon time contribution.
The right ordinary nodes are indexed from their own exterior. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
noncomputable section
open Matrix SameSide GeneralTransfer HorizonRow Spin Finset
open scoped Matrix

def beforeUpper (d : GeneralTransfer.Data) := (range (d.firstPart.length+1)).erase 0
def distance (d : GeneralTransfer.Data) (i : ℕ) := d.B-(nodeAt d i).atY
def timeWeight (d : GeneralTransfer.Data) (i : ℕ) := upperWeight d i*(upperCol d i 0 0)^2
def initialMass (d : GeneralTransfer.Data) := upperWeight d 0*d.L.upper.1^2
def innerMass (d : GeneralTransfer.Data) := ∑i∈beforeUpper d,distance d i*timeWeight d i
def shiftedCost (d : GeneralTransfer.Data) := ∑i∈beforeUpper d,
  distance d i/(nodeAt d i).atY*timeSquare d i

theorem split_sum (d : GeneralTransfer.Data) (f : ℕ→ℝ) :
    (∑i∈range d.corners.length,f i) = f 0+(∑i∈beforeUpper d,f i)+f (d.firstPart.length+1)+
      ∑j : Fin d.rightAxes.length,f (rightSite d j.castSucc):=by
  let n:=d.firstPart.length
  let r:=d.rightAxes.length
  have size : d.corners.length=(n+2)+r:=by rw [corner_count];dsimp [n,r];rw [firstPart_length];omega
  rw [size,sum_range_add,sum_range_succ,←add_sum_erase (range (n+1)) f (mem_range.mpr (Nat.zero_lt_succ n))]
  congr 1
  change (∑j∈range r,f (n+2+j))=∑j : Fin r,f (d.leftAxes.length+r+1-j.val)
  rw [Fin.sum_univ_eq_sum_range (fun j=>f (d.leftAxes.length+r+1-j)),
    ←sum_range_reflect (fun j=>f (n+2+j)) r]
  apply sum_congr rfl
  intro j hj
  have :=mem_range.mp hj
  dsimp [n];rw [firstPart_length];congr 1;omega

theorem near_positions (d : GeneralTransfer.Data) (h : Signed d) {i : ℕ} (hi : i∈beforeUpper d) :
    0<(nodeAt d i).atY ∧ (nodeAt d i).atY≤d.A ∧ 0<upperWeight d i :=by
  have b:=mem_range.mp (mem_of_mem_erase hi)
  have z:=ne_of_mem_erase hi
  have top:=horizon_index_lt d
  have positive:=ordered d h 0 i (by omega) (by omega)
  rw [(outer_positions d).1] at positive
  refine ⟨positive,?_,ordinary_weight End.left d h i (by omega) (by change i≠d.firstPart.length+1;omega)⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ b) with early|eq
  · have order:=ordered d h _ _ (Nat.lt_of_succ_lt top) early
    simpa only [node_horizon_lower,GeneralTransfer.Data.horizonLower] using order.le
  · rw [eq,node_horizon_lower];rfl

theorem remote_positions (d : GeneralTransfer.Data) (h : Signed d) (j : Fin d.rightAxes.length) :
    d.B<(nodeAt d (rightSite d j.castSucc)).atY ∧ 0<upperWeight d (rightSite d j.castSucc) ∧
      upperCol d (rightSite d j.castSucc) 0 0=0:=by
  have top:=rightSite_lt d j.castSucc
  have z : d.firstPart.length+1<rightSite d j.castSucc:=by
    change d.firstPart.length+1<d.leftAxes.length+d.rightAxes.length+1-j.val
    rw [firstPart_length];omega
  have val:=ordered d h _ _ top z
  exact ⟨by simpa only [node_horizon_upper,GeneralTransfer.Data.horizonUpper] using val,
    right_upper_pos d h j,later_time_zero d h top z⟩

theorem spin_mixed_inner (d : GeneralTransfer.Data) (h : Signed d) :
    let P:=upperWeight d 0
    let β:=d.L.upper.1
    d.j2=d.B*P*β+∑i∈beforeUpper d,distance d i*(upperWeight d i*upperCol d i 0 0*upperCol d i 0 2):=by
  let f:=fun i=>upperWeight d i*upperCol d i 0 0*upperCol d i 0 2
  have mixed:=(exterior_moments End.left d h).2.1
  change (∑i∈range d.corners.length,f i)=0 at mixed
  have spin:=oriented_spin_moment End.left d h
  change (∑i∈range d.corners.length,(nodeAt d i).atY*f i)= -d.j2 at spin
  have eq : (∑i∈range d.corners.length,distance d i*f i)=d.j2:=by
    simp only [distance,sub_mul,sum_sub_distrib,←mul_sum,mixed,spin];ring
  rw [split_sum d] at eq
  have empty : (∑j : Fin d.rightAxes.length,distance d (rightSite d j.castSucc)*f (rightSite d j.castSucc))=0:=
    sum_eq_zero fun j _=>by simp [f,(remote_positions d h j).2.2]
  rw [empty,add_zero] at eq
  obtain ⟨t,a,_⟩:=initial_shift d h
  simpa only [distance,f,(outer_positions d).1,sub_zero,node_horizon_upper,GeneralTransfer.Data.horizonUpper,
    sub_self,zero_mul,add_zero,t,a,mul_one,mul_assoc] using eq.symm

theorem inner_cauchy (d : GeneralTransfer.Data) (h : Signed d) :
    0 ≤ innerMass d ∧ 0≤shiftedCost d ∧
    (d.B*initialMass d+innerMass d-d.L.upper.1*d.j2)^2≤d.A*innerMass d*shiftedCost d:=by
  let S:=beforeUpper d
  let a:=fun i=>distance d i*timeWeight d i
  let b:=fun i=>distance d i*timeSquare d i
  let f:=fun i=>distance d i*upperWeight d i*upperCol d i 0 0*shiftedComponent d i
  have non (i : ℕ) (hi : i∈S) : 0≤a i ∧ 0≤b i ∧ 0≤distance d i/(nodeAt d i).atY*timeSquare d i:=by
    obtain ⟨y,le,w⟩:=near_positions d h hi
    have p : 0≤distance d i:=sub_nonneg.mpr (le.trans (le_add_of_nonneg_right h.horizon.le))
    dsimp [a,b,timeWeight,timeSquare];exact ⟨by positivity,by positivity,by positivity⟩
  have c:=sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i hi=>(non i hi).1) (fun i hi=>(non i hi).2.1)
    (r:=f) (fun i _=>by dsimp [a,b,f,timeWeight,timeSquare];exact le_of_eq (by ring))
  have sz : (∑i∈S,b i)≤d.A*shiftedCost d:=by
    unfold shiftedCost;rw [mul_sum]
    apply sum_le_sum;intro i hi
    obtain ⟨y,ord,_⟩:=near_positions d h hi
    have e:=mul_le_mul_of_nonneg_right ord (non i hi).2.2
    convert e using 1
    dsimp [b];field_simp [y.ne']
  have am : 0 ≤ innerMass d:=sum_nonneg (fun i hi=>(non i hi).1)
  have G : 0≤shiftedCost d:=sum_nonneg (fun i hi=>(non i hi).2.2)
  have total : (∑i∈S,f i)=d.B*initialMass d+innerMass d-d.L.upper.1*d.j2:=by
    rw [spin_mixed_inner d h]
    simp only [initialMass,mul_add,mul_sum,innerMass]
    rw [show ∀ x y z w : ℝ,x+y-(z+w)=(x-z)+(y-w) by intros;ring,
      show d.B*(upperWeight d 0*d.L.upper.1^2)-d.L.upper.1*(d.B*upperWeight d 0*d.L.upper.1)=0 by ring,
      zero_add,←sum_sub_distrib]
    exact sum_congr rfl fun i _=>by dsimp [f,timeWeight,shiftedComponent];ring
  rw [total] at c
  have result:=c.trans (mul_le_mul_of_nonneg_left sz am)
  change _≤ innerMass d*(d.A*shiftedCost d) at result
  exact ⟨am,G,by simpa only [mul_left_comm,mul_assoc,mul_comm] using result⟩

#print axioms spin_mixed_inner
#print axioms inner_cauchy
end
end VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
