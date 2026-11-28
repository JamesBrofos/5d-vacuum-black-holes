import VacuumBlackHoles.RingSpatialPeriodLimit

/-! Both moments of the native signed angular residue vanish on any pair
of real spatial period relations, without the balance or lattice assumptions. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Matrix Finset Polynomial Filter
open scoped Matrix Topology

private def orderPoly (d : GeneralTransfer.Data) (p q : ℕ) : ℝ[X] :=
  if p≤q then entryNumerator d p q 2 2 else entryNumerator d q p 2 2

private theorem order_eval (d : GeneralTransfer.Data) (h : Signed d) (p q : ℕ) {y : ℝ} (off : y∉d.nodes) :
    fraction d.nodes (orderPoly d p q) y=cross d p q y 2 2:=by
  by_cases le : p≤q
  · rw [orderPoly,ite_eq_left le];exact outside_mixed d h _ _ _ _ _ _ _ (full_path d le) off
  · rw [orderPoly,ite_eq_right le]
    have mirror:=congrFun (congrFun (cross_symmetry d h off q p) 2) 2
    exact (outside_mixed d h _ _ _ _ _ _ _ (full_path d (le_of_not_ge le)) off).trans mirror

private theorem order_residue (d : GeneralTransfer.Data) (h : Signed d) (p q i : ℕ) (hi : i<d.corners.length) :
    nodeResidue d.nodes (fun y=>(orderPoly d p q).eval y) (nodeAt d i).atY=HorizonRow.pair d p q i:=by
  by_cases le : p≤q
  · rw [orderPoly,ite_eq_left le];exact entry_source d h le hi 2 2
  · rw [orderPoly,ite_eq_right le]
    exact (entry_source d h (le_of_not_ge le) hi 2 2).trans (by dsimp [HorizonRow.pair];ring)

def residue (d : GeneralTransfer.Data) (a b : Relation d) (i : ℕ) :=
  a.read (fun p=>b.read (fun q=>HorizonRow.pair d p q i))

theorem residue_eq (d : GeneralTransfer.Data) (a b : Relation d) (i : ℕ) :
    residue d a b i=lowerWeight d i*a.read (fun p=>lowerCol d i p 2)*b.read (fun p=>lowerCol d i p 2)-
      upperWeight d i*a.read (fun p=>upperCol d i p 2)*b.read (fun p=>upperCol d i p 2):=by
  have inner (p : ℕ) : b.read (fun q=>HorizonRow.pair d p q i)=
      (lowerWeight d i*lowerCol d i p 2)*b.read (fun q=>lowerCol d i q 2)-
      (upperWeight d i*upperCol d i p 2)*b.read (fun q=>upperCol d i q 2):=by
    simp only [HorizonRow.pair,←mul_assoc,b.read_sub,b.read_scale]
  simp only [residue,inner,a.read_sub,a.read_scale_right,a.read_scale]

private def periodPoly (d : GeneralTransfer.Data) (a b : Relation d) : ℝ[X] :=
  ∑i,Polynomial.C (a.coefficient i)* ∑j,Polynomial.C (b.coefficient j)*orderPoly d (a.pos i) (b.pos j)

private theorem evaluate_linear (d : GeneralTransfer.Data) (a b : Relation d) (y v : ℝ) :
    (periodPoly d a b).eval y/v=
      a.read (fun p=>b.read (fun q=>(orderPoly d p q).eval y/v)):=by
  simp only [periodPoly,eval_finsetSum,eval_mul,eval_C,Relation.read,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

theorem angular_period_moments (d : GeneralTransfer.Data) (h : Signed d) (a b : Relation d) :
    (∑i∈range d.corners.length,residue d a b i)=0 ∧
    (∑i∈range d.corners.length,(nodeAt d i).atY*residue d a b i)=0:=by
  let P:=periodPoly d a b
  have eq (y : ℝ) (off : y∉d.nodes) : fraction d.nodes P y=crossSum d a b y:=by
    dsimp only [fraction,P]
    rw [evaluate_linear]
    change a.read (fun p=>b.read (fun q=>fraction d.nodes (orderPoly d p q) y))=_
    simp only [crossSum,order_eval d h _ _ off]
  have decay : Tendsto (fun y=>y^2*fraction d.nodes P y) atTop (𝓝 0):=by
    apply (relation_decay d h a b).congr'
    filter_upwards [eventually_outside d.nodes] with y hy
    rw [eq y hy]
  obtain ⟨zero,first⟩:=second_moment_of_decay d.nodes P 0 decay
  have read (i : ℕ) (hi : i∈range d.corners.length) :
      nodeResidue d.nodes (fun y=>P.eval y) (nodeAt d i).atY=residue d a b i:=by
    dsimp only [nodeResidue,P]
    rw [evaluate_linear]
    change a.read (fun p=>b.read (fun q=>nodeResidue d.nodes (fun y=>(orderPoly d p q).eval y) _))=_
    simp only [residue,order_residue d h _ _ i (mem_range.mp hi)]
  rw [nodes_sum_to_range d h,sum_congr rfl read] at zero
  rw [nodes_sum_to_range d h,sum_congr rfl (fun i hi=>by rw [read i hi])] at first
  exact ⟨zero,first⟩

/-- In particular, the signed projected square at either horizon endpoint is
prescribed by the weighted ordinary terms. The formula permits every real pivot. -/
theorem weighted_period_moment (d : GeneralTransfer.Data) (h : Signed d) (a b : Relation d) (y : ℝ) :
    (∑i∈range d.corners.length,((nodeAt d i).atY-y)*residue d a b i)=0:=by
  obtain ⟨zero,first⟩:=angular_period_moments d h a b
  simp only [sub_mul,sum_sub_distrib,←mul_sum,first,zero,mul_zero,sub_zero]

#print axioms angular_period_moments
#print axioms weighted_period_moment
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
