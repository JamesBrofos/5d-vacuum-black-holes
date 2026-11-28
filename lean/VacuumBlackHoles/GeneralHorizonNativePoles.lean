import VacuumBlackHoles.GeneralHorizonNativeLimits
import VacuumBlackHoles.GeneralTransferHorizonPoles

/-! Primary and inverse signed residues from the original horizon pairing
at every exterior node. The lower and upper axis choices are kept distinct. -/
namespace VacuumBlackHoles.GeneralHorizonNative
noncomputable section
open Matrix Polynomial Finset Filter General GeneralTransfer SameSide
open scoped Matrix Topology

structure PoleData (d : D) (x : ℝ) where
  weight : ℝ
  inverseWeight : ℝ
  column : V
  inverseColumn : V
  positiveLeft : x∈exterior d → x<d.A → 0≤weight ∧ inverseWeight≤0
  positiveRight : x∈exterior d → d.B<x → weight≤0 ∧ 0 ≤ inverseWeight
  primary : x∈exterior d → squareLimit (native d) x weight column
  inverse : x∈exterior d → squareLimit (fun y => (native d y)⁻¹) x inverseWeight inverseColumn

def physicalPole (d : D) (h : Signed d) (x : ℝ) : PoleData d x := Classical.choice (show Nonempty (PoleData d x) from by
  by_cases hx : x∈exterior d
  · rcases List.mem_append.mp (List.mem_toFinset.mp hx) with hl|hr
    · obtain ⟨k,t,v,w,pk,nt,pr,iv⟩ := horizon_left_sources d h hl
      obtain ⟨c,mem,eq⟩ := List.mem_map.mp hl
      have ord : x<d.A := eq ▸ before_horizon d h mem
      exact ⟨⟨k,t,v,w,fun _ _ => ⟨pk.le,nt.le⟩,fun _ z => False.elim (z.not_ge (ord.trans (ordered d h)).le),
        fun _ => pr,fun _ => iv⟩⟩
    · obtain ⟨k,t,v,w,nk,pt,pr,iv⟩ := horizon_right_sources d h hr
      obtain ⟨c,mem,eq⟩ := List.mem_map.mp hr
      have ord : d.B<x := eq ▸ after_horizon d h mem
      exact ⟨⟨k,t,v,w,fun _ z => False.elim (z.not_ge ((ordered d h).trans ord).le),fun _ _ => ⟨nk.le,pt.le⟩,
        fun _ => pr,fun _ => iv⟩⟩
  · exact ⟨⟨0,0,0,0,fun f => (hx f).elim,fun f => (hx f).elim,fun f => (hx f).elim,fun f => (hx f).elim⟩⟩)

def angularColumn (d : D) (h : Signed d) (x : ℝ) := shifted (spins d) (parameter d x) *ᵥ (physicalPole d h x).column

theorem weighted_residue (d : D) (h : Signed d) {x : ℝ} (hx : x∈exterior d) :
    angularResidue d h x=(physicalPole d h x).weight • outer (angularColumn d h x) :=
  angular_residue_source d h hx _ _ ((physicalPole d h x).primary hx)

theorem angular_partial (d : D) (h : Signed d) : ∃ C : Form,∀ y∉exterior d,
    angularValue d h y=C+y • projectedLead d+
      ∑ x∈exterior d,((physicalPole d h x).weight/(y-x)) • outer (angularColumn d h x) := by
  classical
  choose c eq using fun i j => affine_partial (exterior d) (reduced_top d h i j)
  refine ⟨c,fun y hy => ?_⟩
  ext i j
  have v := eq i j y hy
  have s := Finset.sum_congr rfl (fun x hx => congrArg (fun f : Form => f i j/(y-x)) (weighted_residue d h hx))
  change (∑ x∈exterior d,angularResidue d h x i j/(y-x))=_ at s
  change _ = c i j+y*(projectedLead d i j)+(∑ x∈exterior d,angularResidue d h x i j/(y-x)) at v
  rw [s] at v
  change _ = c i j+y*projectedLead d i j+
    (∑ x∈exterior d,((physicalPole d h x).weight/(y-x)) • outer (angularColumn d h x)) i j
  simpa [angularValue,evaluate,Matrix.sum_apply,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using v

theorem determinant_at (F : PolyForm) (y : ℝ) : F.det.eval y=(evaluate y F).det := by
  simp [Matrix.det_fin_two,evaluate]

theorem rank_one_det (u : Vec) : (outer u).det=0 := by simp [outer,Matrix.det_fin_two,Matrix.vecMulVec];ring

theorem zero_at_poles (d : D) (h : Signed d) {x : ℝ} (hx : x∈exterior d) :
    (reduced d h).det.eval x=0 := by
  let t := ∏ z∈(exterior d).erase x,(x-z)
  have nt : t≠0 := Finset.prod_ne_zero_iff.mpr (fun z hz => sub_ne_zero.mpr (Finset.mem_erase.mp hz).1.symm)
  have val : evaluate x (reduced d h)=t • angularResidue d h x := by
    ext i j
    change (reduced d h i j).eval x=t*((reduced d h i j).eval x/t)
    field_simp
  rw [determinant_at,val,weighted_residue d h hx,Matrix.det_smul,Matrix.det_smul,rank_one_det,mul_zero,mul_zero]

theorem zero_at_endpoint (d : D) (h : Signed d) {x : ℝ} (hx : x∉exterior d) (k : ℝ) (v : Vec)
    (endpoint : -angularValue d h x=k • outer (perp v)) : (reduced d h).det.eval x=0 := by
  have den := nodal_nonzero _ hx
  have val : evaluate x (reduced d h)=(nodeProduct (exterior d)).eval x • angularValue d h x := by
    simp [angularValue,smul_smul,den]
  have neg := congrArg Neg.neg endpoint
  rw [neg_neg] at neg
  rw [determinant_at,val,neg,Matrix.det_smul,Matrix.det_neg,Matrix.det_smul,rank_one_det]
  simp

theorem det_from_polynomial (d : D) (h : Signed d) {q : Poly}
    (poly : (reduced d h).det=(X-C d.A)*(C d.B-X)*nodeProduct (exterior d)*q) {y : ℝ} (hy : y∉exterior d) :
    (angularValue d h y).det=(y-d.A)*(d.B-y)*fraction (exterior d) q y := by
  have nz := nodal_nonzero _ hy
  have e := congrArg (fun f : Poly => f.eval y) poly
  simp only [determinant_at,eval_mul,eval_sub,eval_X,eval_C] at e
  rw [angularValue,Matrix.det_smul,e]
  simp only [Fintype.card_fin,fraction]
  field_simp

theorem dual_signs (d : D) (h : Signed d) {x : ℝ} (hx : x∈exterior d) (q : Poly)
    (eq : ∀ y∉d.nodes,(angularValue d h y).det=(y-d.A)*(d.B-y)*fraction (exterior d) q y) :
    (x<d.A → nodeResidue (exterior d) (fun u => q.eval u) x≤0) ∧
    (d.B<x → 0≤nodeResidue (exterior d) (fun u => q.eval u) x) := by
  let p := physicalPole d h x
  have e := dual_residue_source d h hx q eq p.inverseWeight p.inverseColumn (p.inverse hx)
  have ab := ordered d h
  rw [e]
  constructor
  · intro left
    have den : (x-d.A)*(d.B-x)<0 := mul_neg_of_neg_of_pos (sub_neg.mpr left) (sub_pos.mpr (left.trans ab))
    exact div_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (p.positiveLeft hx left).2 (sq_nonneg _))) den.le
  · intro right
    have den : (x-d.A)*(d.B-x)<0 := mul_neg_of_pos_of_neg (sub_pos.mpr (ab.trans right)) (sub_neg.mpr right)
    exact div_nonneg_of_nonpos (neg_nonpos.mpr (mul_nonneg (p.positiveRight hx right).2 (sq_nonneg _))) den.le

#print axioms weighted_residue
#print axioms angular_partial
#print axioms dual_signs
end
end VacuumBlackHoles.GeneralHorizonNative
