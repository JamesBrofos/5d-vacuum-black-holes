import VacuumBlackHoles.CanonicalExteriors

/-! Exact controls for independent local signs, physical spin signs and Weyl order. -/
namespace VacuumBlackHoles.PublishedGeometry.CanonicalControls
noncomputable section

def signedValue (reverse : Bool) (v : ℝ) := if reverse then -v else v

def twoSpin (first second : Bool) (side : RingAxisSide) (reverse : Bool) : DoublySpinningRingParameter :=
  { ω := signedValue first (2/3), lower := by cases first <;> norm_num [signedValue],
    upper := by cases first <;> norm_num [signedValue], side := side, reversedGenerator := reverse,
    t := 17/9, ω₂ := signedValue second (17/12),
    inner := by cases first <;> norm_num [signedValue], outer := by cases first <;> norm_num [signedValue],
    secondNonzero := by cases second <;> norm_num [signedValue],
    secondSquare := by cases first <;> cases second <;> norm_num [signedValue] }

def oneSpin (first : Bool) (side : RingAxisSide) (reverse : Bool) : EmparanReallParameter :=
  ⟨signedValue first (1/2),by cases first <;> norm_num [signedValue],
    by cases first <;> norm_num [signedValue],side,reverse⟩

def expected (side : RingAxisSide) (M : PositiveMass) (axis horizon j₁ j₂ : ℝ) : PhysicalExteriorData :=
  let l := physicalScale M * axis / 2
  let h := physicalScale M * horizon / 2
  match side with
  | .right => ⟨[],h,[(leftExterior,l)],(j₁ / momentumScale M, j₂ / momentumScale M)⟩
  | .left => ⟨[(rightExterior,l)],h,[],(j₂ / momentumScale M, j₁ / momentumScale M)⟩

/-- One regular two-spin chart point in every spin-sign chamber, both Weyl orders,
and both choices of raw finite generator, at every positive physical mass. -/
theorem two_spin (first second : Bool) (side : RingAxisSide) (rev : Bool) (M : PositiveMass) :
    ((twoSpin first second side rev).physicalData M).canonical =
      expected side M (15/28) (5/28) (signedValue first (13/14)) (signedValue second (1/7)) := by
  have data := (PomeranskySenkovParameter.double (twoSpin first second side rev)).unmarked_data M
  change _ = ((twoSpin first second side rev).physicalData M).canonical at data
  rw [← data]
  cases first <;> cases second <;> cases side <;>
    norm_num [PomeranskySenkovParameter.unmarked, PomeranskySenkovParameter.physicalData, twoSpin,
      DoublySpinningRingParameter.physicalData, DoublySpinningRingParameter.angular,
      DoublySpinningRingParameter.spin₁,DoublySpinningRingParameter.spin₂,
      DoublySpinningRingParameter.horizonLength,DoublySpinningRingParameter.axisLength,
      EmparanReallParameter.generator,expected,signedValue]

/-- Exact singly spinning edge data, with either sign of the nonzero spin. -/
theorem single_spin (first : Bool) (side : RingAxisSide) (rev : Bool) (M : PositiveMass) :
    ((oneSpin first side rev).physicalData M).canonical =
      expected side M (9/7) (3/7) (signedValue first (8/7)) 0 := by
  have data := (PomeranskySenkovParameter.single (oneSpin first side rev)).unmarked_data M
  change _ = ((oneSpin first side rev).physicalData M).canonical at data
  rw [← data]
  cases first <;> cases side <;>
    norm_num [PomeranskySenkovParameter.unmarked, PomeranskySenkovParameter.physicalData, oneSpin,
      EmparanReallParameter.physicalData, EmparanReallParameter.angular, EmparanReallParameter.spin,
      EmparanReallParameter.horizonLength,EmparanReallParameter.axisLength,
      EmparanReallParameter.generator,expected,signedValue]

/-- Canonical comparison continues to distinguish the two Weyl orders, even when
the physical intervals and spins have identical magnitudes. -/
theorem distinct_orders (f s : Bool) (M : PositiveMass) :
    ((twoSpin f s .left true).physicalData M).canonical ≠
      ((twoSpin f s .right false).physicalData M).canonical := by
  rw [two_spin,two_spin]
  intro e
  have := congrArg PhysicalExteriorData.left e
  simp [expected] at this

/-- Reversing a physical spin changes the measured record on the singly spinning
edge even if the finite generator is also reversed. -/
theorem distinct_momenta (M : PositiveMass) :
    ((oneSpin false .right false).physicalData M).canonical ≠
      ((oneSpin true .right true).physicalData M).canonical := by
  rw [single_spin,single_spin]
  intro e
  have angular := congrArg (fun d : PhysicalExteriorData => d.angular.1) e
  have scale := momentumScale_pos M
  norm_num [expected,signedValue] at angular
  grind

/-- Myers–Perry physical data retain every ordered signed pair, including either
single-spin edge and the static origin. -/
theorem myers_perry {E : Type*} {r : Setoid E} {physical : E → CanonicalPhysicalData}
    {mp : {l : ℝ // 0 < l} → ℝ × ℝ → E}
    (h : PublishedExteriorUniqueness r (fun e => (physical e).val) mp)
    (length : {l : ℝ // 0 < l}) (J : ℝ × ℝ) :
    physical (mp length J) = (threeIntervalData length.val J).unmarked := by
  apply Subtype.ext
  exact h.myersPerryData length J

#print axioms two_spin
#print axioms single_spin
#print axioms myers_perry
end
end VacuumBlackHoles.PublishedGeometry.CanonicalControls
