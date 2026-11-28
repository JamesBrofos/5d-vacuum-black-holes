import VacuumBlackHoles.RingWeightedAngularFactor
import VacuumBlackHoles.RingShiftedExteriorMass
import VacuumBlackHoles.RingTerminalDualMass

/-! The mixed first moment and the two scalar Cauchy factors on the
ordinary poles strictly before the penultimate node. -/
namespace VacuumBlackHoles.GeneralTransfer.TerminalAngular
noncomputable section
open Matrix SameSide SameSide.Chain GeneralGram GeneralGram.Indexed HorizonRow ExteriorDual Spin Finset
open scoped Matrix

def interiorOrdinary {d : GeneralTransfer.Data} (s : LastSites d) := (range s.i).filter (fun j=>1<j)

theorem decompose_prefix (d : GeneralTransfer.Data) (s : LastSites d) (many : 2≤d.rightAxes.length) (f : ℕ→ℝ) :
    (∑j∈range s.i,f j)=f 0+f 1+∑j∈interiorOrdinary s,f j := by
  have sites := s.count.symm.trans (corner_count d)
  have top : 1<s.i := by omega
  let S:=range s.i
  have h0 : 0∈S:=mem_range.mpr (by omega)
  have h1 : 1∈S.erase 0:=mem_erase.mpr ⟨by decide,mem_range.mpr top⟩
  have ord : (S.erase 0).erase 1=interiorOrdinary s := by ext j;simp [interiorOrdinary,S];omega
  rw [←add_sum_erase S f h0,←add_sum_erase _ f h1,ord,add_assoc]

theorem decompose_ordinary (d : GeneralTransfer.Data) (s : LastSites d) (many : 2≤d.rightAxes.length) (f : ℕ→ℝ) :
    (∑j∈ordinary d,f j)=(∑j∈interiorOrdinary s,f j)+f s.i+f (s.i+1) := by
  have total:=partition d f (by rw [s.count];omega)
  rw [s.count,sum_range_succ,sum_range_succ,decompose_prefix d s many f] at total
  linarith only [total]

def weightedMixed (d : GeneralTransfer.Data) (s : LastSites d) (j : ℕ) :=
  lowerWeight d j*shiftedColumn d j*tailReading d s j

def lastMass (d : GeneralTransfer.Data) (s : LastSites d) :=
  lowerWeight d (s.i+1)*(1+d.w1*d.right.lower.1)

theorem terminal_projection (d : GeneralTransfer.Data) (h : Signed d) (s : LastSites d) :
    shiftedColumn d (s.i+1)=1+d.w1*d.right.lower.1 ∧
    tailReading d s (s.i+1)=s.E.length := by
  have top : s.i+1<d.corners.length:=by rw [s.count];omega
  have col := ReturningRow.lower_own_vector d h (s.i+1) top
  have pos : s.i+1+1=d.corners.length:=s.count.symm
  rw [pos,s.eNode] at col
  have col0:=congrFun col 0
  have col2:=congrFun col 2
  change lowerCol d (s.i+1) d.corners.length 0=d.right.lower.1 at col0
  change lowerCol d (s.i+1) d.corners.length 2=1 at col2
  simp [shiftedColumn,tailReading,lower_outside d (s.i+1) _ 2 (le_refl _),s.count.symm,col0,col2]

theorem terminal_square_mass (d : GeneralTransfer.Data) (h : Signed d) (s : LastSites d)
    (right : 0<lowerWeight d (s.i+1)) :
    shiftedWeight d (s.i+1)=(lastMass d s)^2/lowerWeight d (s.i+1) := by
  change lowerWeight d (s.i+1)*(shiftedColumn d (s.i+1))^2=_
  rw [(terminal_projection d h s).1,lastMass]
  field_simp [right.ne']

theorem prefix_mixed_identity (d : GeneralTransfer.Data) (h : Signed d) (s : LastSites d)
    (left : d.leftAxes=[]) (a : R) (rest : List R) (order : d.rightAxes=a::rest)
    (dir : a.inv 2=![0,0,1]) (spin : d.j2≠0) (many : 2≤d.rightAxes.length)
    (dn : NormalAxis s.D) (en : NormalAxis s.E) (ez : s.E.inv 2 1=0) :
    (∑j∈interiorOrdinary s,weightedMixed d s j)=s.E.length*(1-lastMass d s) := by
  let g:=weightedSlots d many
  have p:=weighted_positions d s many
  have pp1 : position d (g 1)=s.i+1:=congrFun p 1
  have pp2 : position d (g 2)=s.i+2:=congrFun p 2
  have pe:=spatial_mixed_sum d h (s:=g 1) (Spatial.right _)
  have pr:=spatial_mixed_sum d h (s:=g 2) (Spatial.right _)
  rw [pp1,s.positions.2.1,ez] at pe
  rw [pp2,s.positions.2.2] at pr
  change (∑j∈range d.corners.length,lowerWeight d j*lowerCol d j (s.i+2) 2*shiftedColumn d j)=1 at pr
  have total : (∑j∈range d.corners.length,weightedMixed d s j)=s.E.length := by
    calc
      _= -TimeJump.column s.E 1*(∑j∈range d.corners.length,lowerWeight d j*lowerCol d j (s.i+1) 2*shiftedColumn d j)+
          s.E.length*(∑j∈range d.corners.length,lowerWeight d j*lowerCol d j (s.i+2) 2*shiftedColumn d j) := by
        simp only [mul_sum,←sum_add_distrib]
        exact sum_congr rfl (fun j _=>by unfold weightedMixed tailReading;ring)
      _=_ := by rw [pe,pr];ring
  have ⟨s0,s1⟩:=horizon_columns_zero d h left a rest order dir spin
  have y : tailReading d s s.i=0 := by
    rw [tailReading,lower_own d h _ (by rw [s.count];omega),(local_terminal_columns d h s dn en).1]
    field_simp [en.positive.ne'];ring
  rw [s.count,sum_range_succ,sum_range_succ,decompose_prefix d s many] at total
  simp only [weightedMixed,s0,s1,mul_zero,zero_mul,zero_add,y,add_zero,
    (terminal_projection d h s).1,(terminal_projection d h s).2] at total
  unfold lastMass weightedMixed
  linarith only [total]

#print axioms prefix_mixed_identity
end
end VacuumBlackHoles.GeneralTransfer.TerminalAngular
