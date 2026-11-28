import VacuumBlackHoles.RingOppositeListPressures
import VacuumBlackHoles.RingSplitWindingSign

/-! The pressure at the next ordinary node of a primitive populated left
list, together with the native time-mass bound at its outer node. -/
namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open GeneralTransfer SameSide PublishedGeometry Spin ProjectedSpin Finset

private theorem consecutive_left_unit (d : GeneralTransfer.Data) (lat : AdmissibleLattice d)
    (a b : R) (tail : List R) (order : d.leftAxes=a::b::tail) :
    (axisCross a.toFrame b.toFrame)^2=1 := by
  obtain ⟨ls,_,rows,_,chain,_⟩ := lat
  rw [order] at rows
  rcases ls with _|⟨u,_|⟨v,ls⟩⟩ <;> try simp at rows
  have pair := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).1
  have one : (u.determinant v).natAbs=1 := pair
  have lhs : direction a = u.vector := rows.1
  have rhs : direction b = v.vector := rows.2.1
  have det : axisCross a.toFrame b.toFrame=(u.determinant v:ℝ) := by
    change a.inv 2 1*b.inv 2 2-a.inv 2 2*b.inv 2 1=_
    rw [show a.inv 2 1=(u.first:ℝ) from congrFun lhs 0,show a.inv 2 2=(u.second:ℝ) from congrFun lhs 1,
      show b.inv 2 1=(v.first:ℝ) from congrFun rhs 0,show b.inv 2 2=(v.second:ℝ) from congrFun rhs 1]
    simp [PrimitiveAxis.determinant]
  rw [det]
  rcases Int.natAbs_eq_natAbs_iff.mp (show (u.determinant v).natAbs=(1:ℤ).natAbs from one) with eq|eq <;>
    norm_num [eq]

/-- The first ordinary interior residue has the native pressure product.
Full balance equates the two measured pivots and forces their common value above one. -/
theorem first_interior_pressure (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (left : 2≤d.leftAxes.length) :
    let x := (nodeAt d 1).atY
    0 < x ∧ x < d.A ∧ upperWeight d 1*lowerWeight d 1=leftPressure d (d.A-x) ∧
    (d.Balanced → upperWeight d 1=lowerWeight d 1 ∧ 1 < upperWeight d 1) := by
  obtain ⟨a,b,tail,order⟩ : ∃ a b tail, d.leftAxes=a::b::tail := by
    rcases eq:d.leftAxes with _|⟨a,_|⟨b,tail⟩⟩ <;> simp [eq] at left
    exact ⟨a,b,tail,rfl⟩
  let c₀ : K := ⟨0,d.L,a⟩
  let c₁ : K := ⟨a.length,a,b⟩
  let after := junctions (a.length+b.length) b tail
  let tailR := after++d.horizonLower::d.afterH
  have parts : d.firstPart=[c₀]++c₁::after := by simp [GeneralTransfer.Data.firstPart,order,junctions,c₀,c₁,after]
  have nodes : d.corners=c₀::c₁::tailR := by rw [corners_horizon,parts];rfl
  have node : nodeAt d 1=c₁ := by simp [nodeAt,nodes]
  have up : upperWeight d 1= -2*leftResidue [c₀] c₁ tailR := by simp [upperWeight,beforeAt,afterAt,node,nodes]
  have lo : lowerWeight d 1=2*rightResidue [c₀] c₁ tailR := by simp [lowerWeight,beforeAt,afterAt,node,nodes]
  have cr := consecutive_left_unit d lat a b tail order
  have press := left_corner_pressure d h [c₀] c₁ after parts
  change 0 < d.A-c₁.atY ∧ _ at press
  have prod : upperWeight d 1*lowerWeight d 1=leftPressure d (d.A-c₁.atY) := by
    rw [up,lo]
    have eq := press.2.1
    change _= (axisCross a.toFrame b.toFrame)^2*_ at eq
    rwa [cr,one_mul] at eq
  have xp := (h.axes a (by simp [GeneralTransfer.Data.axes,order])).positive
  have before := sub_pos.mp press.1
  rw [node]
  refine ⟨xp,before,prod,?_⟩
  intro bal
  have gap : d.A < d.B := lt_add_of_pos_right _ h.horizon
  have eq := bal [c₀] c₁ tailR nodes before.ne (before.trans gap).ne
  have lb : upperWeight d 1=lowerWeight d 1 := by rw [up,lo];linarith only [eq]
  have wp : 0 < upperWeight d 1 :=
    ordinary_weight End.left d h 1 (by rw [corner_count];omega)
      (by change 1≠d.firstPart.length+1;rw [firstPart_length];omega)
  have bound := (pressures_lower d h _ press.1).2
  rw [←prod,←lb] at bound
  refine ⟨lb,?_⟩
  by_contra! small
  nlinarith only [bound,one_div_pos.mpr press.1,mul_nonneg (sub_nonneg.mpr small) (show 0≤1+upperWeight d 1 by positivity)]

/-- The complete weighted return at either horizon endpoint costs less than
the initial time mass on a balanced primitive split. -/
theorem return_below_initial_mass (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    {y : ℝ} (high : y≤d.B) :
    y*(lowerWeight d 0-1)^2/lowerWeight d 0 < d.B*initialMass d := by
  let P := upperWeight d 0
  let Q := lowerWeight d (lastRightSite d)
  obtain ⟨lu,ru⟩ := split_lattice_units d lat left right
  obtain ⟨lb,rb⟩ := extreme_balances d h bal left right
  obtain ⟨_,_,pg,qg⟩ := split_pressure_squares d h left right lu ru lb rb
  have pp : 0 < P := zero_lt_one.trans pg
  have b := (boundary_time_weights d h left right lu ru lb rb pg qg).1
  rw [(initial_shift d h).1] at b
  have c := div_nonneg pp.le (sub_pos.mpr qg).le
  have mass : P-1 ≤ initialMass d := by
    change P-1 ≤ P*d.L.upper.1^2
    change P-1+P/(Q-1) ≤ P*d.L.upper.1^2 at b
    linarith only [b,c]
  have one : (P-1)^2/P < P-1 := (div_lt_iff₀ pp).mpr (by nlinarith only [pg])
  have bpos := (node_distances End.left d h).2.1
  change 0 < d.B at bpos
  rw [←lb,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right high (div_nonneg (sq_nonneg _) pp.le)).trans_lt
    (mul_lt_mul_of_pos_left (one.trans_le mass) bpos)

#print axioms first_interior_pressure
#print axioms return_below_initial_mass
end
end VacuumBlackHoles.GeneralGram.Indexed
