import VacuumBlackHoles.RingRetainedTimePole

/-! The penultimate native pole forces a short horizon on a balanced one-sided
chain with at least two finite axes and a smooth zero-slope terminal axis. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix Finset
open scoped Matrix

def Data.beforePenultimate (p : Data) := junctions 0 p.L p.preRods
def Data.penultimate (p : Data) : K := ⟨p.Y,lastRod p.L p.preRods,p.last⟩
def Data.penultimateLower (p : Data) := 2*rightResidue p.beforePenultimate p.penultimate [p.terminal]

theorem before_penultimate (p : Data) : p.before=p.beforePenultimate++[p.penultimate] := by
  rw [Data.before,finite_append,junctions_append]
  rfl

theorem penultimate_cut (p : Data) : p.corners=p.beforePenultimate++p.penultimate::[p.terminal] := by
  rw [Data.corners,before_penultimate,List.append_assoc]; rfl

theorem penultimate_angular (p : Data) (h : Signed p) :
    p.gramPole p.Y 2 2 = p.penultimateLower := by
  have den := denominator_split p h _ _ _ (penultimate_cut p)
  have nz := poleFactors_ne den.2
  have diag := (diagonals p h p.Y).2
  have denom : p.den p.Y = poleFactors (p.beforePenultimate++[p.terminal]) p.Y := den.1
  change p.gramPole p.Y 2 2 = 2 * rightResidue p.beforePenultimate p.penultimate [p.terminal]
  rw [Data.gramPole,denom,Data.gram]
  simp only [Matrix.smul_apply,Matrix.diagonal_mul,smul_eq_mul,Data.regularGram]
  change _ * (1 * p.lastDiagonal p.Y (p.short p.Y)) = _
  rw [one_mul,←diag,Data.lastNum,before_penultimate,rightResidue]
  change _ * _ = 2 * (_ / (2 * poleFactors (p.beforePenultimate++[p.terminal]) p.Y))
  field_simp [show poleFactors (p.beforePenultimate++[p.terminal]) p.Y ≠ 0 from nz]
  rfl

theorem penultimate_comparison (p : Data) (h : Signed p) (zero : p.m=0) (unit : p.t^2=1) :
    1+p.Y/p.Z*p.penultimateLower < p.q := by
  have my : p.Y ∈ p.earlier := by
    simp [Data.earlier,before_penultimate,Data.penultimate]
  have pos := (canonical_positive p h).2.2
  have lower : 0 < p.penultimateLower := by
    have loc : p.penultimate.atY ≠ 0 := pos.ne'
    have lh := h.axialLower p.beforePenultimate p.penultimate [] (before_penultimate p) loc
    exact mul_pos (by norm_num : (0:ℝ)<2) lh
  simpa only [penultimate_angular p h] using retained_angular_bound p h my pos zero unit
    ((penultimate_angular p h).symm ▸ lower)

private theorem scalar_horizon (h s S γ q r : ℝ)
    (hh : 0<h) (hs : 0<s) (ord : s<S) (sg : 0≤γ) (qr : 0<q) (rr : 0<r)
    (qP : q^2=1+1/S+γ/(S*(h+S))) (rP : r^2=1+1/s+γ/(s*(h+s)))
    (compare : 1+(h+s)/(h+S)*r<q) : h<1/16 := by
  have hS := hs.trans ord
  have Y := add_pos hh hs
  have Z := add_pos hh hS
  let c := (h+s)*r
  have cp : 0<c := mul_pos Y rr
  have cmp : h+S+c < (h+S)*q := by
    have mul := mul_lt_mul_of_pos_left compare Z
    field_simp [Z.ne'] at mul
    dsimp [c]; linarith only [mul]
  have final : 0 < (h+S)^2*q^2-(h+S+c)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr cmp) (add_pos (mul_pos Z qr) (add_pos Z cp))]
  have initial : (h+s)^2*r^2-(h+s+c)^2 < 0 := by
    have ident : (h+s)^2*r^2=c^2 := by dsimp [c]; ring
    rw [ident]; nlinarith only [mul_pos Y (add_pos Y (add_pos cp cp))]
  have difference :
      ((h+S)^2*q^2-(h+S+c)^2) - ((h+s)^2*r^2-(h+s+c)^2) =
      (S-s)*(1-2*c-h*(h+γ)/(s*S)) := by
    rw [qP,rP]
    field_simp [hS.ne',hs.ne',Y.ne',Z.ne']
    ring
  have small : c < 1/2 := by
    have gain : 0 < (S-s)*(1-2*c-h*(h+γ)/(s*S)) := difference ▸ sub_pos.mpr (initial.trans final)
    have factor := pos_of_mul_pos_right gain (sub_pos.mpr ord).le
    linarith [div_nonneg (mul_nonneg hh.le (add_nonneg hh.le sg)) (mul_pos hs hS).le]
  have base : (h+s)^2*(1+1/s)-4*h = (h+s)^2+(h-s)^2/s := by
    field_simp [hs.ne']; ring
  have rbound : 1+1/s ≤ r^2 := by rw [rP]; linarith [div_nonneg sg (mul_pos hs Y).le]
  have major := mul_le_mul_of_nonneg_left rbound (sq_nonneg (h+s))
  have ident : (h+s)^2*r^2=c^2 := by dsimp [c];ring
  rw [ident] at major
  nlinarith only [major,base,sq_pos_of_pos Y,div_nonneg (sq_nonneg (h-s)) hs.le,
    mul_pos (sub_pos.mpr small) (add_pos (show (0:ℝ)<1/2 by norm_num) cp)]

private theorem last_normal (a : R) (rs : List R) (ha : NormalAxis a) (hn : ∀ x ∈ rs, NormalAxis x) :
    NormalAxis (lastRod a rs) := by
  induction rs generalizing a with
  | nil => exact ha
  | cons b rs ih =>
    exact ih b (hn b (.head _)) (fun x hx => hn x (.tail _ hx))

theorem penultimate_product (p : Data) (h : Signed p) (nonempty : p.inner ≠ []) :
    (-2*leftResidue p.beforePenultimate p.penultimate [p.terminal])*p.penultimateLower =
      (axisCross p.penultimate.left.toFrame p.last.toFrame)^2 *
      pressure p.charges p.Beta (p.Y-p.h) := by
  cases eq : p.inner with
  | nil => exact (nonempty eq).elim
  | cons a rs =>
    let mid := junctions (p.h+a.length) a rs
    let c := p.penultimate
    have ha : NormalAxis a := signed_inner p h (eq ▸ .head _)
    have hn (x : R) (hx : x∈rs) : NormalAxis x := signed_inner p h (eq ▸ .tail _ hx)
    have hm : ∀ k ∈ mid, axialCorner k := junctions_axial _ _ _ ha.frame (fun x hx => (hn x hx).frame)
    have hc : axialCorner c := by
      refine ⟨?_,(signed_last p h).frame⟩
      change Axial (lastRod p.L p.preRods).toFrame
      simpa [Data.preRods,eq,lastRod] using (last_normal a rs ha hn).frame
    have ht : axialCorner p.terminal := ⟨(signed_last p h).frame,right_axial p⟩
    have pref : p.beforePenultimate = firstSteps p.charges (p.Beta,p.leftX) a ++ mid := by
      simp [Data.beforePenultimate,Data.preRods,eq,mid,firstSteps,Data.h,Data.H,Data.L,
        SameSide.Data.horizon,junctions]
    have tail : 0 ≤ (rs.map Rod.length).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      exact (hn b hb).positive.le)
    have y : p.Y=p.h+a.length+(rs.map Rod.length).sum := by
      simp [Data.Y,Data.preRods,eq,lastY_value,Data.H,Data.h,SameSide.Data.horizon,add_assoc]
    have yy : 0<p.Y-p.h := by linarith [ha.positive]
    have den := denominator_split p h _ _ _ (penultimate_cut p)
    have src : p.corners = (firstSteps p.charges (p.Beta,p.leftX) a++mid)++c::[p.terminal] :=
      pref ▸ penultimate_cut p
    have cp := corner_product_of_global_symmetry p.charges (p.Beta,p.leftX) a mid c [p.terminal]
      ha.frame hm hc (fun k hk => (show k=p.terminal by simpa using hk) ▸ ht)
      (canonical_positive p h).2.2.ne' yy.ne'
      (pref ▸ poleFactors_ne den.2)
      (fun y => by simpa only [←src,Data.spectral] using h.symmetry y)
    dsimp only at cp
    rw [←pref] at cp
    exact cp

/-- Two balanced smooth corners at a terminal zero-slope unit axis on the
right require h<1/16, regardless of the number of earlier axial poles. -/
theorem one_sided_horizon_bound (p : Data) (h : Signed p) (nonempty : p.inner ≠ [])
    (zero : p.m=0) (unit : p.t^2=1) (endBalance : p.q=p.u)
    (penBalance : -2*leftResidue p.beforePenultimate p.penultimate [p.terminal]=p.penultimateLower)
    (smooth : (axisCross p.penultimate.left.toFrame p.last.toFrame)^2=1) :
    p.h < 1/16 := by
  let s := (p.inner.map Rod.length).sum
  have ys : p.Y=p.h+s := by
    simp [Data.Y,Data.preRods,lastY_value,Data.H,Data.h,SameSide.Data.horizon,s]
  have hs : 0<s := by
    cases eq : p.inner with
    | nil => exact (nonempty eq).elim
    | cons a rs =>
      have ha := (signed_inner p h (eq ▸ List.Mem.head _)).positive
      have sum : 0 ≤ (rs.map Rod.length).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
        exact (signed_inner p h (eq ▸ List.Mem.tail a hb)).positive.le
      simpa [s,eq] using add_pos_of_pos_of_nonneg ha sum
  have total : p.S = s + p.last.length := by simp [Data.S,Data.axes,s]
  have ord : s<p.S := by linarith [(signed_last p h).positive]
  have pos : 0<p.penultimateLower := by
    have lh := h.axialLower p.beforePenultimate p.penultimate [] (before_penultimate p)
      (show p.penultimate.atY ≠ 0 from (canonical_positive p h).2.2.ne')
    exact mul_pos (by norm_num : (0:ℝ)<2) lh
  have rprod := penultimate_product p h nonempty
  rw [smooth,one_mul,penBalance,ys,add_sub_cancel_left,←sq] at rprod
  have prod := terminal_product p h
  rw [unit,one_mul,←endBalance,←sq] at prod
  have compare := penultimate_comparison p h zero unit
  rw [ys,(upper_positions p).2] at compare
  exact scalar_horizon p.h s p.S (p.j2*p.Beta) p.q p.penultimateLower h.horizon hs ord
    (charge_sign p h) h.terminal pos prod rprod compare

#print axioms penultimate_comparison
#print axioms one_sided_horizon_bound
end
end VacuumBlackHoles.SameSide.Chain
