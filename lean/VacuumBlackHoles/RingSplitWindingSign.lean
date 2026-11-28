import VacuumBlackHoles.RingSplitSpinCancellation

/-! For an integral spin combination shorter in absolute value than either
constituent spin, the contributions of the two primitive windings have
opposite signs. In particular each horizon winding is nonzero. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
noncomputable section
open SameSide GeneralTransfer PublishedGeometry

private theorem oppose (u : PrimitiveAxis) (x y : ℝ)
    (smaller : |(u.first:ℝ)*x+(u.second:ℝ)*y| < min |x| |y|) :
    ((u.first:ℝ)*x)*((u.second:ℝ)*y)<0:=by
  have weighted (k : ℤ) (s : ℝ) (ne : k≠0) : s^2≤((k:ℝ)*s)^2:=by
    have pos : (0:ℤ)<k^2:=sq_pos_of_ne_zero ne
    have unit : (1:ℤ)≤k^2:=by omega
    have real : (1:ℝ)≤(k:ℝ)^2:=by exact_mod_cast unit
    simpa only [one_mul,mul_pow] using mul_le_mul_of_nonneg_right real (sq_nonneg s)
  have nz : u.first≠0 ∨ u.second≠0:=by
    by_contra! zero
    have pr:=u.primitive
    simp [zero.1,zero.2] at pr
  by_contra! positive
  obtain ⟨l,r⟩:=lt_min_iff.mp smaller
  rcases nz with left|right
  · have strict:=(sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr l
    simp only [sq_abs] at strict
    nlinarith only [strict,weighted u.first x left,positive,sq_nonneg ((u.second:ℝ)*y)]
  · have strict:=(sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr r
    simp only [sq_abs] at strict
    nlinarith only [strict,weighted u.second y right,positive,sq_nonneg ((u.first:ℝ)*x)]

/-- Strict sign excludes both coordinate-axis horizon directions and either
vanishing exterior spin, including all layouts with finite axes on both sides. -/
theorem split_opposite_winding_spins (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (ring : d.index=0) (l : 0<d.leftAxes.length) (r : 0<d.rightAxes.length) :
    (d.leftNeighbor.inv 2 1*d.j1)*(d.leftNeighbor.inv 2 2*d.j2)<0 ∧
    (d.rightNeighbor.inv 2 1*d.j1)*(d.rightNeighbor.inv 2 2*d.j2)<0:=by
  obtain ⟨u,v,lu,rv⟩:=horizon_labels d lat
  obtain ⟨left,right⟩:=split_spin_cancellation d h lat bal ring l r
  have one (a : R) (w : PrimitiveAxis) (label : direction a=w.vector)
      (bound : |momentum d a| < min |d.j1| |d.j2|) :
      (a.inv 2 1*d.j1)*(a.inv 2 2*d.j2)<0:=by
    have e:=congrFun label 0
    have f:=congrFun label 1
    change a.inv 2 1=(w.first:ℝ) at e
    change a.inv 2 2=(w.second:ℝ) at f
    unfold momentum at bound
    rw [e,f] at bound ⊢
    exact oppose w d.j1 d.j2 bound
  exact ⟨one _ _ lu left,one _ _ rv right⟩

/-- If the right chain has one finite rod, its unit second winding confines
the spin ratio to an explicit interval without dividing by a physical spin. -/
theorem solitary_right_spin_interval (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (ring : d.index=0) (l : 0<d.leftAxes.length) (r : d.rightAxes.length=1) :
    let b:=d.rightNeighbor.inv 2 1
    (|b|-1)* |d.j1| < |d.j2| ∧ |d.j2| < (|b|+1)* |d.j1| ∧ |b| * |d.j1| < 2* |d.j2|:=by
  let a:=d.rightNeighbor
  let x:=a.inv 2 1*d.j1
  let y:=a.inv 2 2*d.j2
  have right : 0<d.rightAxes.length:=by omega
  have one:=(split_lattice_units d lat l right).2
  have atEnd : lastRightSite d=d.firstPart.length+1+1:=by simp [lastRightSite,firstPart_length,r]
  rw [atEnd,←right_node_part d _ (horizon_index_lt d),node_horizon_upper] at one
  change (a.inv 2 2)^2=1 at one
  have unit : |a.inv 2 2|=1:=(sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs,one_pow] using one)
  have ey : |y| = |d.j2|:=by simp only [y,abs_mul,unit,one_mul]
  have ex : |x| = |a.inv 2 1| * |d.j1|:=abs_mul _ _
  obtain ⟨L,R⟩:=lt_min_iff.mp (split_spin_cancellation d h lat bal ring l right).2
  change |x+y| < |d.j1| at L
  change |x+y| < |d.j2| at R
  have tx:=abs_add_le (x+y) (-y)
  have ty:=abs_add_le (x+y) (-x)
  rw [show x+y+ -y=x by ring,abs_neg,ey,ex] at tx
  rw [show x+y+ -x=y by ring,abs_neg,ey,ex] at ty
  change (|a.inv 2 1|-1)* |d.j1| < |d.j2| ∧ |d.j2| < (|a.inv 2 1|+1)* |d.j1| ∧ |a.inv 2 1| * |d.j1| < 2* |d.j2|
  exact ⟨by linarith only [tx,L],by linarith only [ty,L],by linarith only [tx,R]⟩

#print axioms solitary_right_spin_interval
#print axioms split_opposite_winding_spins
end
end VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
