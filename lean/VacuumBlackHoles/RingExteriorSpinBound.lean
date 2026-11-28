import VacuumBlackHoles.RingExteriorSpinCoefficients
import VacuumBlackHoles.RingExteriorSpinSupport
import VacuumBlackHoles.RingExteriorSpinNodes

/-! Exterior pole magnitudes are bounded by the corresponding original
angular momentum divided by the distance to the opposite horizon node. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.Spin
noncomputable section
open Matrix SameSide GeneralTransfer Finset
open scoped Matrix

def End.signedSpin (e : End) (d : GeneralTransfer.Data) := match e with | .left => -d.j2 | .right => d.j1

theorem oriented_spin_moment (e : End) (d : GeneralTransfer.Data) (h : Signed d) :
    (∑i∈range d.corners.length,e.distance d i*(e.weight d i*e.col d i 0*e.col d i 2))=e.signedSpin d := by
  obtain ⟨L,R⟩ := exterior_spin_first_moments d h
  rw [nodes_sum_to_range d h] at L R
  cases e with
  | left =>
    have source (i : ℕ) (hi : i∈range d.corners.length) :
        nodeResidue d.nodes (fun y=>(leftSpinPoly d).eval y) (nodeAt d i).atY=
          -(upperWeight d i*upperCol d i 0 0*upperCol d i 0 2) := by
      have eq := entry_source d h (a:=0) (b:=0) le_rfl (mem_range.mp hi) 0 2
      simp only [lower_outside d i 0 _ (Nat.zero_le i),mul_zero,zero_sub] at eq
      simpa [entryResidue,entryNumerator,leftSpinPoly,beforeAt,between,rodAt_left,mul_assoc] using eq
    have eq (i : ℕ) (hi : i∈range d.corners.length) :
        (nodeAt d i).atY*nodeResidue d.nodes (fun y=>(leftSpinPoly d).eval y) (nodeAt d i).atY=
          -((nodeAt d i).atY*(upperWeight d i*upperCol d i 0 0*upperCol d i 0 2)) := by rw [source i hi,mul_neg]
    rw [sum_congr rfl eq,sum_neg_distrib] at L
    exact neg_eq_iff_eq_neg.mp L
  | right =>
    have source (i : ℕ) (hi : i∈range d.corners.length) :
        nodeResidue d.nodes (fun y=>(rightSpinPoly d).eval y) (nodeAt d i).atY=
          lowerWeight d i*lowerCol d i d.corners.length 0*lowerCol d i d.corners.length 2 := by
      have eq := entry_source d h (a:=d.corners.length) (b:=d.corners.length) le_rfl (mem_range.mp hi) 2 0
      simp only [upper_outside d i d.corners.length _ (mem_range.mp hi),mul_zero,sub_zero] at eq
      simpa [entryResidue,entryNumerator,rightSpinPoly,beforeAt,between,rodAt_end,mul_assoc,mul_left_comm,mul_comm] using eq
    have eq (i : ℕ) (hi : i∈range d.corners.length) :
        (nodeAt d i).atY*nodeResidue d.nodes (fun y=>(rightSpinPoly d).eval y) (nodeAt d i).atY=
        (nodeAt d i).atY*(lowerWeight d i*lowerCol d i d.corners.length 0*lowerCol d i d.corners.length 2) := by
      rw [source i hi]
    rw [sum_congr rfl eq] at R
    obtain ⟨_,mixed,_⟩ := exterior_moments End.right d h
    change (∑i∈range d.corners.length,(d.Z-(nodeAt d i).atY)*
        (lowerWeight d i*lowerCol d i d.corners.length 0*lowerCol d i d.corners.length 2))=d.j1
    simp only [sub_mul,sum_sub_distrib,←mul_sum]
    change d.Z*(∑i∈range d.corners.length,End.right.weight d i*End.right.col d i 0*End.right.col d i 2)-_=_
    rw [mixed,R];ring

theorem exterior_spin_bound (e : End) (d : GeneralTransfer.Data) (h : Signed d) :
    e.weight d (e.outer d)≤1+(e.signedSpin d/e.extent d)^2 := by
  obtain ⟨hH,ho,diff⟩ := exceptional_lt e d
  obtain ⟨nonneg,pos,atH,atO,axis⟩ := node_distances e d h
  obtain ⟨tt,ta,aa⟩ := exterior_moments e d h
  exact ExteriorSpin.coordinate_moment_bound (range d.corners.length) (e.horizon d) (e.outer d) (e.weight d)
    (fun i=>e.col d i 0) (fun i=>e.col d i 2) (e.distance d) (e.extent d) (e.signedSpin d)
    (mem_range.mpr hH) (mem_range.mpr ho) diff
    (fun i hi ne=>(ordinary_weight e d h i (mem_range.mp hi) ne).le)
    (fun i hi=>nonneg i (mem_range.mp hi)) pos atH atO (fun i hi=>remote_mixed_zero e d h i (mem_range.mp hi))
    (by rw [axis,one_pow]) tt ta aa (oriented_spin_moment e d h)

/-- Both exterior estimates use the physical asymptotic generator orientation
of the original datum, before any spin or rod sign convention is chosen. -/
theorem exterior_spin_bounds (d : GeneralTransfer.Data) (h : Signed d) :
    upperWeight d 0≤1+(d.j2/d.B)^2 ∧ lowerWeight d (lastRightSite d)≤1+(d.j1/(d.Z-d.A))^2 := by
  obtain ⟨L,R⟩ := And.intro (exterior_spin_bound End.left d h) (exterior_spin_bound End.right d h)
  exact ⟨by simpa only [End.outer,End.weight,End.signedSpin,End.extent,neg_div,neg_sq] using L,R⟩

#print axioms exterior_spin_bounds
end
end VacuumBlackHoles.GeneralGram.Indexed.Spin
