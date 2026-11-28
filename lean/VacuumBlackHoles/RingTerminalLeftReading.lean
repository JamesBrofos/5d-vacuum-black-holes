import VacuumBlackHoles.RingReturningHorizonBound
import VacuumBlackHoles.RingSixMiddleMoment

/-! At a returning terminal pair the penultimate upper reading of the
left exterior axis is fixed by the physical terminal angular jump alone.
The finite axes between the left exterior and that terminal pair are free. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ReturningRow
noncomputable section
open Matrix SameSide GeneralTransfer TerminalAngular Finset HorizonRow
open scoped Matrix

theorem last_two_left_readings (d : GeneralTransfer.Data) (h : Signed d) (s : LastSites d)
    (finite : 0<d.rightAxes.length) (dn : Chain.NormalAxis s.D) (en : Chain.NormalAxis s.E)
    (mid : s.D.inv 2=![0,1,1]) (last : s.E.inv 2=![0,0,1]) :
    let z := -Chain.TimeJump.column s.E 1/s.E.length
    upperWeight d (s.i+1)*upperCol d (s.i+1) 0 2=1 ∧
    upperWeight d s.i*upperCol d s.i 0 2=z := by
  have total := corner_count d
  have count := s.count
  have tag : lastRightSite d=s.i+1 := by unfold lastRightSite;omega
  obtain ⟨p,q,_⟩ := s.positions
  have term := terminal_mixed_weight d h finite
  rw [tag,q,last] at term
  change upperWeight d (s.i+1)*upperCol d (s.i+1) 0 2=1 at term
  have lft : Axial (rodAt d 0).toFrame := by
    change Axial d.L.toFrame
    constructor <;> norm_num [GeneralTransfer.Data.L,leftRod,lowerTimeZero,upperTimeZero,spatialDet]
  have moment := axial_pair_sum d h (a:=0) (b:=s.i) (Nat.zero_le _) (by omega) lft (p ▸ dn.frame)
  have lim : (rodAt d 0).inv 2 1*(rodAt d s.i).inv 2 1-(rodAt d 0).inv 2 2*(rodAt d s.i).inv 2 2= -1 := by
    simp [rodAt_left,p,mid,GeneralTransfer.Data.L,leftRod]
  rw [lim,count,sum_range_succ,sum_range_succ,
    sum_eq_zero (fun i hi=>by simp [pair,lower_outside d i 0 2 (Nat.zero_le _),
      upper_outside d i s.i 2 (mem_range.mp hi)]),zero_add] at moment
  have c2 := Chain.TimeJump.axial_pairing s.E en
  simp [Chain.TimeJump.generator,last,dotProduct,Fin.sum_univ_three] at c2
  obtain ⟨_,read⟩ := local_terminal_columns d h s dn en
  simp [mid,c2] at read
  have own := upper_own d h s.i (by omega)
  simp only [pair,lower_outside d _ 0 2 (Nat.zero_le _),zero_mul,mul_zero,zero_sub,own,mul_one,
    read,←mul_assoc,term,one_mul] at moment
  refine ⟨term,?_⟩
  field_simp [en.positive.ne'] at moment ⊢
  linarith only [moment]

end
end VacuumBlackHoles.GeneralGram.Indexed.ReturningRow

namespace VacuumBlackHoles.GeneralGram.Indexed.ReturningSix
noncomputable section
open Matrix SameSide GeneralTransfer TerminalAngular HorizonRow

theorem penultimate_shifted_readout (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d) :
    let r := upperWeight d 3
    let g := upperCol d 3 0 2
    let s := c.A.length+c.D.length
    r*g=c.z ∧
    -s*c.z*c.t=(s+d.h+d.w2*d.j2)*(r*g^2)+d.j2*c.z*shifted d 3 ∧
    r*shifted d 3^2<1-d.w1^2 := by
  obtain ⟨_,_,_,ny,nz⟩ := c.sites
  obtain ⟨_,dn,en⟩ := c.normals h
  let sites : LastSites d := ⟨3,c.count,c.Y,c.D,c.E,ny,nz⟩
  have finite : 0<d.rightAxes.length := by simp [c.right]
  obtain ⟨_,weight⟩ := ReturningRow.last_two_left_readings d h sites finite dn en c.mid c.last
  change upperWeight d 3*upperCol d 3 0 2=c.z at weight
  have top : 3<d.corners.length := by rw [c.count];decide
  have ord : 3∈ordinary d := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr top,by decide⟩
  have read := shifted_ordinary_readout d h c.left (first_direction d c) (i:=3) (by decide) top
  dsimp only at read ⊢
  have coord : (nodeAt d 3).atY-d.h=c.A.length+c.D.length := by rw [ny]; dsimp [Chart.Y,Chart.X];ring
  rw [coord,(ordinary_columns d h c).2.1,weight] at read
  refine ⟨weight,?_,shifted_component_bound d h c.left ord⟩
  unfold shifted
  linear_combination read

#print axioms ReturningRow.last_two_left_readings
#print axioms penultimate_shifted_readout
end
end VacuumBlackHoles.GeneralGram.Indexed.ReturningSix
