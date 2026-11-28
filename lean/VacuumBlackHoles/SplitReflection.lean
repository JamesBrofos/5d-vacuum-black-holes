import VacuumBlackHoles.SplitReflectionFrames

/-! Original spectral symmetry, signed residues and their angle-exchange reversal. -/
namespace VacuumBlackHoles.Split
noncomputable section
open Matrix Filter
open scoped Matrix Topology

private def raw (p : Data) (i : Rod) (y : ℝ) :=
  product (fun j => p.step j y false) (fun j => p.step j y true) i

def Data.back (p : Data) (y : ℝ) :=
  p.step .ER y true*p.step .HE y true*p.step .DH y true*p.step .LD y true

private theorem flip_products (p : Data) (y : ℝ) :
    p.reflect.fwd (p.Z-y)=p.toStar .R*p.back y*p.fromStar .L ∧
    ∀ i, raw p.reflect i.flip (p.Z-y)=p.toStar i*(raw p i y)ᵀ*(p.toStar i)ᵀ := by
  have a := flip_steps p .LD y
  have b := flip_steps p .DH y
  have c := flip_steps p .HE y
  have d := flip_steps p .ER y
  simp only [Corner.flip,Corner.lo,Corner.hi] at a b c d
  have normal (i : Rod) (M : Mat) : p.fromStar i*(p.toStar i*M)=M := by
    rw [←Matrix.mul_assoc,gauge_cancel,Matrix.one_mul]
  have trans (i : Rod) (M : Mat) : (p.toStar i)ᵀ*((p.fromStar i)ᵀ*M)=M := by
    rw [←Matrix.mul_assoc,←Matrix.transpose_mul,gauge_cancel,Matrix.transpose_one,Matrix.one_mul]
  constructor
  · simp only [Data.fwd,Data.back,a.1,b.1,c.1,d.1,Matrix.neg_mul,Matrix.mul_neg,neg_neg,
      Matrix.mul_assoc,normal]
  intro i
  cases i <;> simp only [raw,product,Rod.flip,a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,
    Matrix.transpose_neg,Matrix.transpose_mul,Matrix.transpose_transpose,(exteriors p).2.2,
    Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_assoc,normal,trans,(outside_edges p).1,←Matrix.mul_assoc C (p.fromStar .L)ᵀ,
    (outside_edges p).2]

private theorem physical_flip (p : Data) (i : Rod) (y : ℝ) :
    p.reflect.num i.flip (p.Z-y) 2 2=p.num i y 2 2 := by
  change ((p.reflect.frame i.flip).inv*raw p.reflect i.flip (p.Z-y)*(p.reflect.frame i.flip).invᵀ)
    2 2=((p.frame i).inv*raw p i y*(p.frame i).invᵀ) 2 2
  rw [(flip_products p y).2 i]
  generalize raw p i y=M
  cases i <;> simp [Rod.flip,Data.reflect,Data.toStar,Data.fluxGauge,Data.jumpPair,Data.frame,
    flipCore,swap,Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_three] <;> ring

theorem reflected_residue (p : Data) (i : Rod) (j : Corner) :
    p.reflect.r i.flip j.flip= -p.r i j := by
  simp [Data.r,Data.pole,reflected_endpoint,reflected_other,physical_flip];ring

private theorem step_nonsingular (p : Data) (i : Corner) (y : ℝ) (hn : y-p.atY i≠0) :
    ((y-p.atY i)⁻¹ • p.step i y false)*((y-p.atY i)⁻¹ • p.step i y true)=1 := by
  let x := y-p.atY i
  have a := (block_cancel p i.hi (p.lower i.hi) x).1
  have b := (block_cancel p i.lo (p.upper i.lo) x).2
  simp only [Data.step,Bool.false_eq_true,↓reduceIte,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  change x⁻¹ • x⁻¹ • ((p.frame i.lo).adj (p.upper i.lo) x *
    ((p.frame i.hi).block (p.lower i.hi) x *
    ((p.frame i.hi).adj (p.lower i.hi) x*(p.frame i.lo).block (p.upper i.lo) x)))=1
  rw [←Matrix.mul_assoc _ _ ((p.frame i.lo).block _ _),a,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,b,smul_smul,smul_smul,smul_smul,
    show x⁻¹*x⁻¹*x*x=1 by field_simp [show x≠0 from hn],one_smul]

private theorem continuous_step (p : Data) (i : Corner) (r : Bool) :
    Continuous (fun y => p.step i y r) := by
  have fc (b : ℝ×ℝ) (t : ℝ) : Continuous (fun y => SameSide.core b (y-t)) := by
    apply continuous_matrix;intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id.sub continuous_const
  have ac (b : ℝ×ℝ) (t : ℝ) : Continuous (fun y => SameSide.adjCore b (y-t)) := by
    apply continuous_matrix;intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact (continuous_id.sub continuous_const).neg
  have B (f : Frame) (b : ℝ×ℝ) (t : ℝ) : Continuous (fun y => f.block b (y-t)) :=
    (continuous_const.mul (fc b t)).mul continuous_const
  have A (f : Frame) (b : ℝ×ℝ) (t : ℝ) : Continuous (fun y => f.adj b (y-t)) :=
    (continuous_const.mul (ac b t)).mul continuous_const
  cases r <;> exact (A _ _ _).mul (B _ _ _)

/-- The unscaled matrix CQ away from the four endpoints. -/
def Data.spectralMatrix (p : Data) (y : ℝ) :=
  ((y-p.atY .LD)*(y-p.atY .DH)*(y-p.atY .HE)*(y-p.atY .ER))⁻¹ • p.spectral y

/-- Including the endpoints of the cleared polynomial imposes precisely the
original nonpole spectral condition. -/
theorem symmetric_iff_nonpole (p : Data) : SymmetricData p ↔
    ∀ y,(∀ i,y-p.atY i≠0) → (p.spectralMatrix y).IsSymm := by
  constructor
  · intro h y _
    exact (h y).smul _
  intro hs y
  have near (i : Corner) : ∀ᶠ x in 𝓝[≠] y, x-p.atY i≠0 := by
    by_cases eq : y=p.atY i
    · subst y
      have mem : ∀ᶠ x in 𝓝[≠] (p.atY i), x≠p.atY i := self_mem_nhdsWithin
      exact mem.mono (fun _ hx => sub_ne_zero.mpr hx)
    · simpa only [sub_ne_zero] using (eventually_ne_nhdsWithin eq :
        ∀ᶠ x in 𝓝[≠] y, x≠p.atY i)
  have ss : ∀ᶠ x in 𝓝[≠] y, (p.spectral x).IsSymm := by
    filter_upwards [near .LD,near .DH,near .HE,near .ER] with x a b c d
    have hj (i : Corner) : x-p.atY i≠0 := by cases i <;> assumption
    have den := inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero a b) c) d)
    ext i j
    have eq := congrFun (congrFun (hs x hj).eq i) j
    simpa only [Data.spectralMatrix,Matrix.transpose_smul,Matrix.smul_apply,smul_eq_mul,
      mul_right_inj' den] using eq
  have ct : Continuous (fun x => p.spectral x) :=
    continuous_const.mul ((((continuous_step p .LD false).mul (continuous_step p .DH false)).mul
      (continuous_step p .HE false)).mul (continuous_step p .ER false))
  ext i j
  exact tendsto_nhds_unique ((ct.matrix_elem j i).continuousAt.continuousWithinAt.tendsto)
    (((ct.matrix_elem i j).continuousAt.continuousWithinAt.tendsto).congr' (ss.mono fun _ h =>
      (congrFun (congrFun h.eq i) j).symm))

private theorem back_symmetric (p : Data) (hs : SymmetricData p) (y : ℝ) :
    (C*p.back y).IsSymm := by
  have regular (x : ℝ) (hn : ∀ i, x-p.atY i≠0) : (C*p.back x).IsSymm := by
    let f := fun i => (x-p.atY i)⁻¹ • p.step i x false
    let g := fun i => (x-p.atY i)⁻¹ • p.step i x true
    let P := f .LD*f .DH*f .HE*f .ER
    let G := g .ER*g .HE*g .DH*g .LD
    let t := (x-p.atY .LD)⁻¹*((x-p.atY .DH)⁻¹*((x-p.atY .HE)⁻¹*(x-p.atY .ER)⁻¹))
    have tn : t≠0 := by
      dsimp [t]
      exact mul_ne_zero (inv_ne_zero (hn _))
        (mul_ne_zero (inv_ne_zero (hn _)) (mul_ne_zero (inv_ne_zero (hn _)) (inv_ne_zero (hn _))))
    have ff : P=t • p.fwd x := by
      simp [P,f,t,Data.fwd,smul_smul,mul_comm,mul_assoc,mul_left_comm]
    have gg : G=t • p.back x := by
      simp [G,g,t,Data.back,smul_smul,mul_comm,mul_assoc]
    have inv : ∀ i, f i*g i=1 := fun i => step_nonsingular p i x (hn i)
    have act (i : Corner) (M : Mat) : f i*(g i*M)=M := by rw [←Matrix.mul_assoc,inv,Matrix.one_mul]
    have pg : P*G=1 := by simp only [P,G,Matrix.mul_assoc,act,inv]
    have sym : (C*P)ᵀ=C*P := by
      rw [ff,Matrix.mul_smul,Matrix.transpose_smul];exact congrArg (fun M : Mat => t • M) (hs x).eq
    have cc := (exteriors p).2.2
    rw [Matrix.transpose_mul,cc] at sym
    have trans : Gᵀ*Pᵀ=1 := by rw [←Matrix.transpose_mul,pg,Matrix.transpose_one]
    have ys : Gᵀ*C=C*G := by
      calc _=Gᵀ*(C*P)*G := by simp only [Matrix.mul_assoc,pg,Matrix.mul_one]
           _=Gᵀ*(Pᵀ*C)*G := by rw [sym]
           _=_ := by simp only [←Matrix.mul_assoc,trans,Matrix.one_mul]
    rw [gg,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul] at ys
    ext i j
    have z := congrFun (congrFun ys i) j
    rw [Matrix.transpose_mul,cc]
    simpa only [Matrix.smul_apply,smul_eq_mul,mul_right_inj' tn] using z
  have near (i : Corner) : ∀ᶠ x in 𝓝[≠] y, x-p.atY i≠0 := by
    by_cases eq : y=p.atY i
    · subst y
      have mem : ∀ᶠ x in 𝓝[≠] (p.atY i), x≠p.atY i := self_mem_nhdsWithin
      exact mem.mono (fun _ hx => sub_ne_zero.mpr hx)
    · simpa only [sub_ne_zero] using (eventually_ne_nhdsWithin eq :
        ∀ᶠ x in 𝓝[≠] y, x≠p.atY i)
  have ss : ∀ᶠ x in 𝓝[≠] y, (C*p.back x).IsSymm := by
    filter_upwards [near .LD,near .DH,near .HE,near .ER] with x a b c d
    apply regular x;intro i;cases i <;> assumption
  have ct : Continuous (fun x => C*p.back x) :=
    continuous_const.mul ((((continuous_step p .ER true).mul (continuous_step p .HE true)).mul
      (continuous_step p .DH true)).mul (continuous_step p .LD true))
  ext i j
  exact tendsto_nhds_unique ((ct.matrix_elem j i).continuousAt.continuousWithinAt.tendsto)
    (((ct.matrix_elem i j).continuousAt.continuousWithinAt.tendsto).congr' (ss.mono fun _ h =>
      (congrFun (congrFun h.eq i) j).symm))

theorem reflected_symmetric (p : Data) (hs : SymmetricData p) : SymmetricData p.reflect := by
  intro y
  let x := p.Z-y
  have yy : y=p.Z-x := by dsimp [x];ring
  change (C*p.reflect.fwd y).IsSymm
  rw [yy,(flip_products p x).1,←Matrix.mul_assoc C,←Matrix.mul_assoc C,(exteriors p).2.1]
  let V := p.fromStar .L
  have sym : (Vᵀ*(C*p.back x)*V).IsSymm := by
    change (Vᵀ*(C*p.back x)*V)ᵀ=_
    calc
      _=Vᵀ*(C*p.back x)ᵀ*V := by
        simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
      _=_ := by rw [(back_symmetric p hs x).eq]
  simpa only [V,Matrix.mul_assoc] using sym

theorem reflected_signed (p : Data) (h : Signed p) : Signed p.reflect := by
  have hh : p.reflect.h=p.h := by simp [Data.h,Data.reflect];ring
  have l := reflected_residue p .R .ER
  have d := reflected_residue p .E .ER
  have e := reflected_residue p .E .HE
  have hp := reflected_residue p .H .HE
  have hm := reflected_residue p .H .DH
  have dp := reflected_residue p .D .DH
  have dm := reflected_residue p .D .LD
  have r := reflected_residue p .L .LD
  simp only [Rod.flip,Corner.flip] at l d e hp hm dp dm r
  refine ⟨h.e,by simpa [hh] using h.horizon,h.d,reflected_symmetric _ h.symmetry,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals linarith [h.l,h.dm,h.dp,h.hm,h.hp,h.em,h.ep,h.r]

#print axioms reflected_residue
#print axioms reflected_signed
end
end VacuumBlackHoles.Split
