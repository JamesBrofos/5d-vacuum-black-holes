import VacuumBlackHoles.FiveRodCornerProducts
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Sqrt

/-! A quantitative separation of the two balance conditions near a finite
positive-length E-collapse. The relative gaps use the original matrix residues. -/

namespace VacuumBlackHoles.FiveRod
noncomputable section
open Filter CornerSpatial
open scoped Topology

structure SignedCorners (n : ℝ) (p : Data) : Prop where
  horizon : 0 < p.h
  inner : 0 < p.lamD
  outer : 0 < p.e
  symmetry : SymmetricData n p
  dPlus : residue n p .D .DE < 0
  eMinus : 0 < residue n p .E .DE
  ePlus : residue n p .E .ER < 0
  rMinus : 0 < residue n p .R .ER

def cornerRelative (a b : ℝ) := -(a+b)/(|a|+|b|)

def maxRelativeCorner (n : ℝ) (p : Data) :=
  max |cornerRelative (residue n p .D .DE) (residue n p .E .DE)|
      |cornerRelative (residue n p .E .ER) (residue n p .R .ER)|

/-- Componentwise convergence of the ten five-rod parameters. -/
structure FiniteParameterLimit (p : ℕ → Data) (z : Data) : Prop where
  d : Tendsto (fun i => (p i).lamD) atTop (𝓝 z.lamD)
  e : Tendsto (fun i => (p i).e) atTop (𝓝 z.e)
  j1 : Tendsto (fun i => (p i).j1) atTop (𝓝 z.j1)
  j2 : Tendsto (fun i => (p i).j2) atTop (𝓝 z.j2)
  w1 : Tendsto (fun i => (p i).w1) atTop (𝓝 z.w1)
  w2 : Tendsto (fun i => (p i).w2) atTop (𝓝 z.w2)
  f0 : Tendsto (fun i => (p i).f0) atTop (𝓝 z.f0)
  f1 : Tendsto (fun i => (p i).f1) atTop (𝓝 z.f1)
  g0 : Tendsto (fun i => (p i).g0) atTop (𝓝 z.g0)
  g1 : Tendsto (fun i => (p i).g1) atTop (𝓝 z.g1)

private theorem h_limit {p : ℕ → Data} {z : Data} (h : FiniteParameterLimit p z) :
    Tendsto (fun i => (p i).h) atTop (𝓝 z.h) :=
  (tendsto_const_nhds.sub (h.w1.mul h.j1)).sub (h.w2.mul h.j2)

private theorem pressure_limit {p : ℕ → Data} {z : Data} {v : ℕ → ℝ} {s : ℝ}
    (h : FiniteParameterLimit p z) (hv : Tendsto v atTop (𝓝 s)) (hs : 0<s) (hh : 0<z.h) :
    Tendsto (fun i => cornerPressure (p i) (v i)) atTop (𝓝 (cornerPressure z s)) :=
  (tendsto_const_nhds.add (tendsto_const_nhds.div hv hs.ne')).add
    ((h.j2.mul ((h.w2.sub h.f0).sub h.g0)).div (hv.mul ((h_limit h).add hv))
      (mul_pos hs (add_pos hh hs)).ne')

private theorem q_limit (n : ℝ) {p : ℕ → Data} {z : Data} {v : ℕ → ℝ} {s : ℝ}
    (h : FiniteParameterLimit p z) (hv : Tendsto v atTop (𝓝 s)) (hs : 0<s) (hh : 0<z.h) :
    Tendsto (fun i => cornerQ n (p i) (v i)) atTop (𝓝 (cornerQ n z s)) := by
  have Xlim := h.d.add h.f1
  have l := hv.mul (tendsto_const_nhds (x := n-1))
  have u := l.sub (Xlim.mul (tendsto_const_nhds (x := n)))
  have v' := hv.sub Xlim
  have y := (h_limit h).add hv
  exact ((u.mul (y.add (h.j1.mul h.w1))).add ((v'.mul h.j2).mul h.w1)).neg.div
    (hv.mul y) (mul_pos hs (add_pos hh hs)).ne'

private theorem collapse_limits (n : ℝ) {p : ℕ → Data} {z : Data} (h : FiniteParameterLimit p z)
    (he : z.e = 0) (hd : 0 < z.lamD) (hh : 0 < z.h) :
    Tendsto (fun i => cornerPressure (p i) (p i).lamD) atTop (𝓝 (cornerPressure z z.lamD)) ∧
    Tendsto (fun i => cornerPressure (p i) (S (p i))) atTop (𝓝 (cornerPressure z z.lamD)) ∧
    Tendsto (fun i => cornerQ n (p i) (p i).lamD-cornerQ n (p i) (S (p i))) atTop (𝓝 0) ∧
    Tendsto (fun i => cornerShift n (p i)) atTop (𝓝 0) := by
  have sc : Tendsto (fun i => S (p i)) atTop (𝓝 z.lamD) := by
    simpa only [S, he, add_zero] using h.d.add h.e
  have y := (h_limit h).add h.d
  have zl : Tendsto (fun i => Z (p i)) atTop (𝓝 (Y z)) := by
    simpa only [Y,Z,he,add_zero] using y.add h.e
  have yl : Tendsto (fun i => pr (p i) (Z (p i)) (D n)) atTop (𝓝 (pr z (Y z) (D n))) :=
    ((tendsto_const_nhds (x := n)).mul (zl.add (h.j1.mul h.w1))).add
      (((tendsto_const_nhds (x := (1:ℝ))).mul h.j2).mul h.w1)
  have hZ : 0 < Y z := add_pos hh hd
  refine ⟨pressure_limit h h.d hd hh, pressure_limit h sc hd hh, ?_, ?_⟩
  · simpa only [sub_self] using (q_limit n h h.d hd hh).sub (q_limit n h sc hd hh)
  · have lim : Tendsto (fun i => cornerShift n (p i)) atTop
        (𝓝 (z.e*pr z (Y z) (D n)/(z.lamD*Y z))) :=
        (h.e.mul yl).div (sc.mul zl) (mul_pos hd hZ).ne'
    simpa only [he,zero_mul,zero_div] using lim

private theorem relative_product {a b P : ℝ} (ha : a<0) (hb : 0<b) (hP : (-2*a)*(2*b)=P) :
    cornerRelative a b = (P-(2*b)^2)/(P+(2*b)^2) := by
  have pos : 0<(-2*a)*(2*b) := mul_pos (mul_pos_of_neg_of_neg (by norm_num) ha) (by positivity)
  rw [cornerRelative, abs_of_neg ha, abs_of_pos hb, ← hP]
  apply (div_eq_div_iff (by linarith) (add_pos_of_pos_of_nonneg pos (sq_nonneg _)).ne').2
  ring

private theorem bounds_of_gap {P r c K : ℝ} (hP : 0<P) (hr : 0<r) (hc' : c<1)
    (hK : 0<K) (hK2 : K^2*(1-c)=1+c) (gap : |(P-r^2)/(P+r^2)|≤c) :
    Real.sqrt P / K ≤ r ∧ r ≤ K * Real.sqrt P := by
  have den := add_pos_of_pos_of_nonneg hP (sq_nonneg r)
  obtain ⟨lo,hi⟩ := abs_le.mp gap
  have l := (le_div_iff₀ den).mp lo
  have h := (div_le_iff₀ den).mp hi
  have lower : P ≤ (K*r)^2 := by
    apply le_of_mul_le_mul_right ?_ (sub_pos.mpr hc')
    calc
      P*(1-c) ≤ r^2*(1+c) := by linarith
      _ = (K*r)^2*(1-c) := by rw [← hK2]; ring
  have upper : r^2 ≤ (K*Real.sqrt P)^2 := by
    apply le_of_mul_le_mul_right ?_ (sub_pos.mpr hc')
    calc
      r^2*(1-c) ≤ P*(1+c) := by linarith
      _ = (K*Real.sqrt P)^2*(1-c) := by rw [mul_pow,Real.sq_sqrt hP.le,← hK2]; ring
  constructor
  · apply (div_le_iff₀ hK).2
    rw [mul_comm]
    exact (Real.sqrt_le_iff).2 ⟨(mul_pos hK hr).le, lower⟩
  · nlinarith [Real.sqrt_nonneg P, mul_nonneg hK.le (Real.sqrt_nonneg P), sq_nonneg (K*Real.sqrt P-r)]

private theorem scalar_separation {r s t q v c K P V : ℝ} (hP : 0<P) (hV : 0<V)
    (hr : 0<r) (hs : 0<s) (hc' : c<1) (hK : 0<K)
    (hK2 : K^2*(1-c)=1+c) (g1 : |(P-r^2)/(P+r^2)|≤c)
    (g2 : |(V-s^2)/(V+s^2)|≤c) (eq : r*s=r*t+(r-q)*v) :
    4*(Real.sqrt V/K) ≤ 4*t+K*Real.sqrt P+2*|q-v|+(q-v)^2/(Real.sqrt P/K) := by
  obtain ⟨rl,ru⟩ := bounds_of_gap hP hr hc' hK hK2 g1
  obtain ⟨sl,_⟩ := bounds_of_gap hV hs hc' hK hK2 g2
  have hbound : 4*s ≤ 4*t+r-2*(q-v)+(q-v)^2/r := by
    apply le_of_mul_le_mul_right ?_ hr
    rw [add_mul,div_mul_cancel₀ _ hr.ne']
    nlinarith only [eq, sq_nonneg (r-q-v)]
  have dq := (neg_abs_le (q-v))
  have frac : (q-v)^2/r ≤ (q-v)^2/(Real.sqrt P/K) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (div_pos (Real.sqrt_pos.2 hP) hK) rl
  linarith

/-- For every c less than 3/5, eventually the larger relative gap exceeds c.
All positivity and symmetry assumptions are on the original matrix data. -/
theorem eventually_gap_of_finite_E_collapse (n : ℝ) {p : ℕ → Data} {z : Data}
    (h : FiniteParameterLimit p z) (he : z.e = 0) (hd : 0<z.lamD) (hh : 0<z.h)
    (hP : 0 < cornerPressure z z.lamD) (data : ∀ i, SignedCorners n (p i))
    {c : ℝ} (hc' : c < 3/5) : ∀ᶠ i in atTop, c < maxRelativeCorner n (p i) := by
  by_cases hc : 0≤c
  · let K := Real.sqrt ((1+c)/(1-c))
    have hc1 : c<1 := by linarith
    have hdc : 0<1-c := by linarith
    have hK : 0<K := Real.sqrt_pos.2 (div_pos (by linarith) hdc)
    have hK2 : K^2*(1-c)=1+c := by
      rw [show K^2=(1+c)/(1-c) from Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hdc.ne']
    have hK4 : K^2<4 := by
      rw [show K^2=(1+c)/(1-c) from Real.sq_sqrt (by positivity)]
      exact (div_lt_iff₀ hdc).2 (by linarith)
    let P := cornerPressure z z.lamD
    have sp : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
    have endlt : K*Real.sqrt P < 4*(Real.sqrt P/K) := by
      rw [show 4*(Real.sqrt P/K)=4*Real.sqrt P/K by ring]
      apply (lt_div_iff₀ hK).2
      nlinarith only [mul_lt_mul_of_pos_right hK4 sp]
    obtain ⟨lp,lv,ld,lt⟩ := collapse_limits n h he hd hh
    have rlim := lp.sqrt
    have slim := lv.sqrt
    have kl : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
    have lhs := (tendsto_const_nhds (x := (4:ℝ))).mul (slim.div kl hK.ne')
    have rhs := ((((tendsto_const_nhds (x := (4:ℝ))).mul lt).add (kl.mul rlim)).add
      ((tendsto_const_nhds (x := (2:ℝ))).mul ld.abs)).add
      ((ld.pow 2).div (rlim.div kl hK.ne') (div_pos sp hK).ne')
    have ev := rhs.eventually_lt lhs (by simpa [P] using endlt)
    filter_upwards [ev] with i hi
    by_contra! bad
    have d := data i
    obtain ⟨ip,op⟩ := corner_products_of_spectral_symmetry n (p i) d.horizon d.inner d.outer d.symmetry
    obtain ⟨gi,go⟩ := max_le_iff.mp bad
    rw [relative_product d.dPlus d.eMinus ip] at gi
    rw [relative_product d.ePlus d.rMinus op] at go
    have pp : 0<cornerPressure (p i) (p i).lamD := by
      rw [← ip]; exact mul_pos (mul_pos_of_neg_of_neg (by norm_num) d.dPlus) (mul_pos (by norm_num) d.eMinus)
    have vp : 0<cornerPressure (p i) (S (p i)) := by
      rw [← op]; exact mul_pos (mul_pos_of_neg_of_neg (by norm_num) d.ePlus) (mul_pos (by norm_num) d.rMinus)
    have hb := scalar_separation pp vp (mul_pos (by norm_num) d.eMinus) (mul_pos (by norm_num) d.rMinus)
      hc1 hK hK2 gi go (corner_coupling_of_spectral_symmetry n (p i) d.horizon d.inner d.outer d.symmetry)
    exact (not_lt_of_ge hb) hi
  · apply Eventually.of_forall
    intro i
    exact lt_of_lt_of_le (lt_of_not_ge hc) (le_trans (abs_nonneg _) (le_max_left _ _))

private theorem relative_abs_le_one (a b : ℝ) : |cornerRelative a b| ≤ 1 := by
  have hz : 0≤|a|+|b| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  by_cases h : |a|+|b|=0
  · simp [cornerRelative,h]
  · rw [cornerRelative,abs_div,abs_neg,abs_of_nonneg hz,div_le_one (lt_of_le_of_ne hz (Ne.symm h))]
    exact abs_add_le a b

/-- At every finite E-collapse with positive limiting pressure and positive
surviving horizon and disc lengths, at least one relative gap stays large. -/
theorem finite_E_collapse_liminf (n : ℝ) {p : ℕ → Data} {z : Data}
    (h : FiniteParameterLimit p z) (he : z.e=0) (hd : 0<z.lamD) (hh : 0<z.h)
    (hP : 0<cornerPressure z z.lamD) (data : ∀ i, SignedCorners n (p i)) :
    3/5 ≤ liminf (fun i => maxRelativeCorner n (p i)) atTop := by
  have hi : ∀ᶠ i in atTop, maxRelativeCorner n (p i) ≤ 1 := Eventually.of_forall
    (fun _ => max_le (relative_abs_le_one _ _) (relative_abs_le_one _ _))
  have lo : ∀ᶠ i in atTop, 0 ≤ maxRelativeCorner n (p i) := Eventually.of_forall
    (fun _ => le_trans (abs_nonneg _) (le_max_left _ _))
  exact (le_liminf_iff (IsCoboundedUnder.of_frequently_le hi.frequently)
    (isBoundedUnder_of_eventually_ge lo)).2
      (fun _ hc => eventually_gap_of_finite_E_collapse n h he hd hh hP data hc)

#print axioms finite_E_collapse_liminf
#print axioms eventually_gap_of_finite_E_collapse
end
end VacuumBlackHoles.FiveRod
