import BlackLens.FiveRodExtremalFractions
import BlackLens.FiveRodExtremalLeading
import BlackLens.FiveRodExtremalExteriorWitness

/-! Reconstruction of a winding-one solution of the original matrix equations
on either individual balance surface from its seven chart equations. -/
namespace BlackLens.FiveRod.Extremal.Chart
noncomputable section
open Filter
open scoped Topology
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev input (k : Surface) (a : Point ℝ) := Taylor.shifted center (firstJet k) a
abbrev data (k : Surface) (a : Point ℝ) := (physicalInput (input k a)).data

theorem Reading.original_formula (k : Surface) (r : Reading) (a : Point ℝ)
    (hs : 0<a.1) (hb : 0<(input k a).2 6) (hj : 0<(physicalInput (input k a)).j) :
    (observable k r).original (data k a) = a.1^r.exponent*unit k r a := by
  rw [fraction (observable k r) (input k a) hs hb hj,factored_numerator,Reading.order]
  simp only [zpow_sub₀ hs.ne',zpow_natCast,pow_add,unit,div_eq_mul_inv,mul_inv_rev]
  change a.1^_*(a.1^_*_)*(_*(a.1^_)⁻¹)=_
  ring

/-- Positive rod lengths, full spectral symmetry, all eight endpoint signs
and the chosen original matrix balance equation. -/
structure SignedSurface (k : Surface) (p : Data) : Prop extends SignedCorners 1 p where
  leftPlus : residue 1 p .L .LH<0
  horizonMinus : residue 1 p .H .LH<0
  horizonPlus : 0<residue 1 p .H .HD
  innerMinus : 0<residue 1 p .D .HD
  balanced : k.gap.original p=0

theorem SignedSurface.gauges {k : Surface} {p : Data} (h : SignedSurface k p) (r : FiniteRod) :
    gaugeEntry 1 p r.lo 0=0 ∧ gaugeEntry 1 p r.lo 1=0 :=
  lower_gauges h.horizon h.inner h.outer h.symmetry r

theorem signed_surface_of_rows (k : Surface) (p : Data)
    (hh : 0<p.h) (hd : 0<p.lamD) (he : 0<p.e)
    (eq : ∀ i, (k.obs i).original p=0)
    (signs : ∀ r : Reading, 0<(r.coefficient:ℝ)*(Reading.observable k r).original p) :
    SignedSurface k p := by
  have pos (r : Reading) (hn : 0<(r.coefficient:ℝ)) :
      0<(Reading.observable k r).original p := (mul_pos_iff_of_pos_left hn).mp (signs r)
  have neg (r : Reading) (hn : (r.coefficient:ℝ)<0) :
      (Reading.observable k r).original p<0 := ((mul_pos_iff.mp (signs r)).resolve_left (fun h => (not_lt_of_gt hn) h.1)).2
  have nonzero {x y : ℝ} (hz : x/y≠0) : x≠0 := by
    intro h
    simp [h] at hz
  have symm := spectral_of_six 1 p hh hd he (eq 0) (eq 1) (eq 2) (eq 3)
    (eq 4) (eq 5)
    (nonzero (pos .leftPivot (by norm_num [Reading.coefficient])).ne')
    (nonzero (neg .horizonPivot (by norm_num [Reading.coefficient])).ne)
    (nonzero (pos .innerPivot (by norm_num [Reading.coefficient])).ne')
    (nonzero (pos .outerPivot (by norm_num [Reading.coefficient])).ne')
  have sc : SignedCorners 1 p :=
    ⟨hh,hd,he,symm,
     neg .innerPlus (by norm_num [Reading.coefficient]),
     pos .outerMinus (by norm_num [Reading.coefficient]),
     neg .outerPlus (by norm_num [Reading.coefficient]),
     pos .rightMinus (by norm_num [Reading.coefficient])⟩
  exact ⟨sc,neg .leftPlus (by norm_num [Reading.coefficient]),
    neg .horizonMinus (by norm_num [Reading.coefficient]),
    pos .horizonPlus (by norm_num [Reading.coefficient]),
    pos .innerMinus (by norm_num [Reading.coefficient]),eq 6⟩

theorem signed_surface (k : Surface) (a : Point ℝ) (hs : 0<a.1)
    (hb : 0<(input k a).2 6) (hj : 0<(physicalInput (input k a)).j)
    (equations : ∀ i, (numerator (k.obs i)).eval (input k a)=0)
    (units : ∀ r : Reading, 0<(r.coefficient:ℝ)*Reading.unit k r a) :
    SignedSurface k (data k a) := by
  let q := physicalInput (input k a)
  have hh : 0<q.h := by change 0<3*a.1^2; positivity
  have hd : 0<q.d := by change 0<a.1^2; positivity
  have he : 0<q.e := by change 0<(input k a).2 6*a.1^3; positivity
  have hh' : 0<(data k a).h := by change 0<q.data.h; rw [phys_h q hj.ne']; exact hh
  have eq (i : Fin 7) : (k.obs i).original (data k a)=0 := by
    rw [fraction (k.obs i) (input k a) hs hb hj,equations]
    simp
  have signs (r : Reading) : 0<(r.coefficient:ℝ)*(Reading.observable k r).original (data k a) := by
    rw [Reading.original_formula k r a hs hb hj,mul_left_comm]
    exact mul_pos (zpow_pos hs _) (units r)
  exact signed_surface_of_rows k _ hh' hd he eq signs

theorem eventually_units {ι : Type*} {l : Filter ι} (k : Surface) {s : ι→ℝ} {y : ι→Vec ℝ}
    (hs : Tendsto s l (𝓝 0)) (hy : Tendsto y l (𝓝 (fun j => (secondJet k j:ℝ)))) :
    ∀ᶠ i in l, ∀ r : Reading, 0<(r.coefficient:ℝ)*Reading.unit k r (s i,y i) := by
  apply eventually_all.mpr
  intro r
  have h := (tendsto_const_nhds (x:=(r.coefficient:ℝ))).mul (Reading.unit_tendsto k r hs hy)
  apply h.eventually (eventually_gt_nhds ?_)
  cases r <;> norm_num [Reading.coefficient]

#print axioms signed_surface
end
end BlackLens.FiveRod.Extremal.Chart
