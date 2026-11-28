import VacuumBlackHoles.GeneralGramNativeBounds
import VacuumBlackHoles.GeneralRodStatement
import VacuumBlackHoles.GeneralIndex

/-! The normalized ordinary corner gaps and the physically indexed
horizon bound, in terms of the original arbitrary-list rod data. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide General GeneralGram.Indexed

def leftCorners (d : Data) (h : Signed d) (i : Fin d.leftAxes.length) : AxisCorner :=
  ⟨upperWeight d i,lowerWeight d i,left_upper_pos d h i.castSucc,left_lower_pos d h i⟩

def rightCorners (d : Data) (h : Signed d) (i : Fin d.rightAxes.length) : AxisCorner :=
  ⟨lowerWeight d (rightSite d i.castSucc),upperWeight d (rightSite d i.castSucc),
    right_lower_pos d h i.castSucc,right_upper_pos d h i⟩

theorem ordinary_balance (d : Data) (h : Signed d) (b : d.Balanced) :
    (∀ i, (leftCorners d h i).outerSide=(leftCorners d h i).horizonSide) ∧
    (∀ i, (rightCorners d h i).outerSide=(rightCorners d h i).horizonSide) := by
  have ab : d.A<d.B := lt_add_of_pos_right _ h.horizon
  have weight (i : ℕ) (hi : i<d.corners.length) (ha : (nodeAt d i).atY ≠ d.A)
      (hb : (nodeAt d i).atY ≠ d.B) : upperWeight d i=lowerWeight d i := by
    unfold upperWeight lowerWeight
    linarith only [b _ _ _ (cutAt d i hi) ha hb]
  constructor
  · intro i
    have lt : i.val<d.firstPart.length := (firstPart_length d).symm ▸ i.isLt
    have endlt : d.firstPart.length<d.corners.length := by have := horizon_index_lt d; omega
    have e := ordered d h _ _ endlt lt
    rw [node_horizon_lower] at e
    exact weight i (lt.trans endlt) e.ne (e.trans ab).ne
  · intro i
    have lt : d.firstPart.length+1<rightSite d i.castSucc := by
      rw [firstPart_length]; unfold rightSite; simp; omega
    have hi := rightSite_lt d i.castSucc
    have e := ordered d h _ _ hi lt
    rw [node_horizon_upper] at e
    exact (weight _ hi (ab.trans e).ne' e.ne').symm

/-- Combine the original indexed residue moment with the original horizon
determinant estimate. Both hypotheses are algebraic identities or estimates
for the same signed rod list. -/
theorem native_index_from_estimates (d : Data) (h : Signed d)
    (moment : (rodSources d).poleMoment)
    (horizon : (wedge (direction d.leftNeighbor) (direction d.rightNeighbor))^2 ≤
      (d.Dplus*d.Hminus)*(d.Rminus*d.Hplus)) :
    d.index^2 ≤ 1/(leftRatios d*rightRatios d) := by
  rw [Data.index,sq_abs]
  have ⟨l,r⟩ := principal_bounds_of_native_moment d h moment
  have pos := adjacent_positive d h
  exact corner_product_bound (leftCorners d h) (rightCorners d h) _ _ _ _ _ _
    ⟨pos.1,h.lowerH,h.upperH,pos.2⟩ l r horizon

theorem native_balance_from_estimates (d : Data) (h : Signed d) (b : d.Balanced)
    (idx : d.index^2 ≤ 1/(leftRatios d*rightRatios d)) : d.index ≤ 1 := by
  change d.index^2 ≤ 1/(sideRatio (leftCorners d h)*sideRatio (rightCorners d h)) at idx
  have ⟨l,r⟩ := ordinary_balance d h b
  exact balanced_index (leftCorners d h) (rightCorners d h) _ _
    (by simpa only [Data.index,sq_abs] using idx) l r

#print axioms ordinary_balance
#print axioms native_index_from_estimates
#print axioms native_balance_from_estimates
end
end VacuumBlackHoles.GeneralTransfer
