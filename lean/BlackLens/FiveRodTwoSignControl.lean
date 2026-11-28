import BlackLens.FiveRodWindingMatrices

/-! The two residue signs sufficient at winding one permit simultaneous balance at winding two. -/
namespace BlackLens.FiveRod
noncomputable section
open Matrix
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def twoSignData (v : ℝ) : Data where
  lamD := 4*(28*v+55)/495
  e := (32*v+275)/165
  f0 := (255262*v+1746175)/178200
  f1 := (77-58*v)/660
  g0 := (44977*v+358069)/29700
  g1 := (32*v+275)/330
  j1 := 1
  j2 := 0
  w1 := (4*v+33)/110
  w2 := 0

private def topQ (v : ℝ) (a : Rod) (i : Corner) (r c : Fin 3) : ℝ :=
  numerator 2 (twoSignData v) a (endpoint (twoSignData v) i) r c
private def skewQ (v : ℝ) (r : Fin 3) : ℝ :=
  let mat := spectralNumerator 2 (twoSignData v) (endpoint (twoSignData v) .ER)
  mat r 2 - mat 2 r
private def denQ (v : ℝ) (i : Corner) :=
  2*other (twoSignData v) i (endpoint (twoSignData v) i)

private theorem computed (v : ℝ) (hv : v^2=55) :
    topQ v .D .HD 2 1=0 ∧ topQ v .E .DE 2 1=0 ∧ skewQ v 0=0 ∧ skewQ v 1=0 ∧
    topQ v .D .DE 2 2 = -(2*v+7)/36*denQ v .DE ∧
    topQ v .E .DE 2 2 = (2*v+7)/36*denQ v .DE ∧
    topQ v .E .ER 2 2 = -(2*v+13)/51*denQ v .ER ∧
    topQ v .R .ER 2 2 = (2*v+13)/51*denQ v .ER ∧
    topQ v .D .HD 2 2 = -320*(2*v+13)/459*denQ v .HD := by
  have even (k : ℕ) : v^(2*k) = (55:ℝ)^k := by rw [pow_mul, hv]
  have odd (k : ℕ) : v^(2*k+1) = (55:ℝ)^k*v := by rw [pow_succ, even]
  have h3 := odd 1
  have h4 := even 2
  have h5 := odd 2
  have h6 := even 3
  have h7 := odd 3
  have h8 := even 4
  have h9 := odd 4
  have h10 := even 5
  have h11 := odd 5
  have h12 := even 6
  norm_num at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [topQ, skewQ, denQ, numerator, spectralNumerator, adapt, product,
      Winding.forward_eq 2 (twoSignData v) (by rfl),
      Winding.backward_eq 2 (twoSignData v) (by rfl)] <;>
    simp [Winding.forward,
      Winding.backward, basisInv, frame, winding, FourRod.basisInv,
      FourRod.infinityMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three, rightPotential,
      other, endpoint, Data.h, lamH, twoSignData] <;>
    ring_nf <;> simp_all <;> ring

/-- Original matrix data at n=2 which give both zero gaps under precisely the two signs,
two gauges and last-pole skews used by the n=1 theorem. The lower D residue is negative. -/
theorem windingTwo_two_sign_counterexample : ∃ p : Data,
    p.j2=0 ∧ 0<p.lamD ∧ 0<p.e ∧ 0<p.h ∧
    0<residue 2 p .E .DE ∧ 0<residue 2 p .R .ER ∧
    gaugeEntry 2 p .HD 1=0 ∧ gaugeEntry 2 p .DE 1=0 ∧
    skew 2 p .ER 0 2=0 ∧ skew 2 p .ER 1 2=0 ∧
    innerGap 2 p=0 ∧ outerGap 2 p=0 ∧ residue 2 p .D .HD<0 := by
  let v := Real.sqrt 55
  let p := twoSignData v
  have hv : v^2=55 := Real.sq_sqrt (by norm_num)
  have hv0 : 0<v := Real.sqrt_pos.2 (by norm_num)
  have hv8 : v<8 := by nlinarith
  have hd : 0<p.lamD := by dsimp [p,twoSignData]; positivity
  have he : 0<p.e := by dsimp [p,twoSignData]; positivity
  have hh : 0<p.h := by dsimp [p,twoSignData,Data.h,lamH]; linarith
  have dn (i : Corner) : denQ v i ≠ 0 := mul_ne_zero (by norm_num) (other_ne p hh hd he i)
  have res (a : Rod) (i : Corner) (c : ℝ) (eq : topQ v a i 2 2=c*denQ v i) :
      residue 2 p a i=c := (div_eq_iff (dn i)).2 eq
  obtain ⟨gd,ge,k0,k1,i,j,o,q,m⟩ := computed v hv
  have geD : gaugeEntry 2 p .HD 1=0 := by change 2*(topQ v .D .HD 2 1/denQ v .HD)=0; rw [gd]; simp
  have geE : gaugeEntry 2 p .DE 1=0 := by change 2*(topQ v .E .DE 2 1/denQ v .DE)=0; rw [ge]; simp
  have skewZero (a : Fin 3) (h : skewQ v a=0) : skew 2 p .ER a 2=0 := by
    change skewQ v a / _ = 0
    rw [h,zero_div]
  have ri := res _ _ _ i
  have rj := res _ _ _ j
  have ro := res _ _ _ o
  have rq := res _ _ _ q
  have rm := res _ _ _ m
  refine ⟨p,rfl,hd,he,hh,by rw [rj]; positivity,by rw [rq]; positivity,geD,geE,
    skewZero 0 k0,skewZero 1 k1,?_,?_,by rw [rm]; linarith⟩
  · unfold innerGap
    rw [ri,rj]
    ring
  · unfold outerGap
    rw [ro,rq]
    ring

#print axioms windingTwo_two_sign_counterexample
end
end BlackLens.FiveRod
