import VacuumBlackHoles.RingSixReturningSites
import VacuumBlackHoles.RingReturningHorizonBound

/-! Contract the native middle-axis kernel with the last finite axis.
The horizon and ordinary contributions are separated before balance, so
the two middle weights and the terminal weight keep their original signs. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ReturningSix
noncomputable section
open Matrix SameSide GeneralTransfer Finset HorizonRow
open scoped Matrix

def lastContraction (d : GeneralTransfer.Data) (c : Chart d) (i : ℕ) :=
  -c.A.length*pair d 2 4 i+c.D.length*c.t*pair d 3 4 i+
    (c.A.length+c.D.length)*pair d 4 4 i

def defect (d : GeneralTransfer.Data) (c : Chart d) :=
  c.D.length*(1+c.t)+c.A.length*lowerWeight d 2*c.t^2+
    (c.A.length+c.D.length)*lowerWeight d 3-
    (c.A.length+c.D.length+c.E.length)*upperWeight d 4*(1-c.m)

theorem first_direction (d : GeneralTransfer.Data) (c : Chart d) :
    GeneralTransfer.direction d.rightNeighbor=![0,1] := by
  simp [GeneralTransfer.Data.rightNeighbor,c.right,GeneralTransfer.direction,c.first]

theorem contraction_total (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d) :
    (∑i∈range d.corners.length,lastContraction d c i)= -c.D.length*(1+c.t) := by
  obtain ⟨pa,pd,pe⟩ := c.positions
  obtain ⟨an,dn,en⟩ := c.normals h
  have info : 4≤d.corners.length := by rw [c.count];decide
  have a := ReturningRow.axial_pair_sum d h (a:=2) (b:=4) (by decide) info (pa ▸ an.frame) (pe ▸ en.frame)
  have b := ReturningRow.axial_pair_sum d h (a:=3) (b:=4) (by decide) info (pd ▸ dn.frame) (pe ▸ en.frame)
  have e := ReturningRow.axial_pair_sum d h (a:=4) (b:=4) (by decide) info (pe ▸ en.frame) (pe ▸ en.frame)
  simp [pa,pd,pe,c.first,c.mid,c.last] at a b e
  simp only [lastContraction,sum_add_distrib,←mul_sum,a,b,e]
  ring

theorem contraction_ordinary (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d) :
    lastContraction d c 2=c.A.length*lowerWeight d 2*c.t^2 ∧
    lastContraction d c 3=(c.A.length+c.D.length)*lowerWeight d 3 ∧
    lastContraction d c 4= -(c.A.length+c.D.length+c.E.length)*upperWeight d 4*(1-c.m) := by
  obtain ⟨l,_,g,m⟩ := ordinary_columns d h c
  have len (i : ℕ) (hi : i<5) : i<d.corners.length := by rwa [c.count]
  have x := lower_own d h 2 (len _ (by decide))
  have y := lower_own d h 3 (len _ (by decide))
  have u := upper_own d h 4 (len _ (by decide))
  have gj : c.m*(c.D.length+c.E.length)=c.E.length-c.D.length*(1-c.z)*c.t := by
    obtain ⟨_,dn,en⟩ := c.normals h
    exact (div_mul_cancel₀ _ (add_pos dn.positive en.positive).ne')
  constructor
  · simp only [lastContraction,pair,upper_outside d 2 4 2 (by decide),lower_outside d 2 2 2 (by decide),x,l]
    ring
  constructor
  · simp only [lastContraction,pair,upper_outside d 3 4 2 (by decide),lower_outside d 3 2 2 (by decide),
      lower_outside d 3 3 2 (by decide),y]
    ring
  · simp only [lastContraction,pair,lower_outside d 4 4 2 (by decide),u,m,g]
    linear_combination -upperWeight d 4*gj

theorem horizon_kernels (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d) :
    let F := fun i=> -c.A.length*lowerCol d i 2 2+
      c.D.length*c.t*lowerCol d i 3 2+(c.A.length+c.D.length)*lowerCol d i 4 2
    F 0=d.h*(lowerCol d 0 2 2-lowerCol d 0 4 2) ∧ F 1=0 := by
  obtain ⟨n0,nh,nx,ny,_⟩ := c.sites
  have hc : 2+1<d.corners.length := by rw [c.count];decide
  have input (i : ℕ) (small : i<2) := ReturningRow.earlier_dependence d h small hc nx ny
    (c.last.trans c.first.symm) (c.normals h).2.1.gauge
  have u := input 0 (by decide)
  have v := input 1 (by decide)
  obtain ⟨_,a,b,_⟩ := HorizonRow.head_sites d c.left
  simp [n0,nh,GeneralTransfer.Data.horizonLower,GeneralTransfer.Data.horizonUpper,a,b,
    Chart.X,c.first,dotProduct,Fin.sum_univ_three,(c.jump_readings h).1] at u v
  dsimp only
  constructor <;> linarith only [u,v]

theorem contraction_horizon (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d) :
    lastContraction d c 0+lastContraction d c 1 =
      -d.Hminus*lowerCol d 0 4 2*(d.h*(lowerCol d 0 2 2-lowerCol d 0 4 2)) := by
  obtain ⟨k0,k1⟩ := horizon_kernels d h c
  dsimp only at k0 k1
  have n := (HorizonRow.head_sites d c.left).1
  have w : lowerWeight d 0= -d.Hminus := by simpa [n] using (weights_horizon_lower d).2
  have read (i : ℕ) (inner : i<2) :
      lastContraction d c i=lowerWeight d i*lowerCol d i 4 2*
        (-c.A.length*lowerCol d i 2 2+c.D.length*c.t*lowerCol d i 3 2+
        (c.A.length+c.D.length)*lowerCol d i 4 2) := by
    simp only [lastContraction,pair,upper_outside d i 4 2 (by omega)]
    ring
  rw [read 0 (by decide),read 1 (by decide),w,k0,k1,mul_zero,add_zero]

/-- The unbalanced native endpoint bound. Under full balance the three
ordinary weights take the values p, r and q of the pressure formula. -/
theorem middle_horizon_barrier (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d) :
    4*d.h*defect d c≤d.Hminus*d.j2^2 := by
  have total := contraction_total d h c
  rw [c.count] at total
  simp only [sum_range_succ,sum_range_zero,zero_add] at total
  obtain ⟨x,y,z⟩ := contraction_ordinary d h c
  rw [contraction_horizon d h c,x,y,z] at total
  have bound := ReturningRow.horizon_defect_bound d h c.left (first_direction d c) (lowerCol d 0 4 2)
  have eq : defect d c=d.Hminus*lowerCol d 0 4 2*(d.h*(lowerCol d 0 2 2-lowerCol d 0 4 2)) := by
    unfold defect;linarith only [total]
  rwa [eq]

#print axioms middle_horizon_barrier
end
end VacuumBlackHoles.GeneralGram.Indexed.ReturningSix
