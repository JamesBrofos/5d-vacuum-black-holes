import VacuumBlackHoles.FiveRodDoubleCollapse
import Mathlib.Topology.Algebra.Order.Field

/-! Boundedness of the outer lower residue at a two-rod Myers–Perry collapse. -/

namespace VacuumBlackHoles.FiveRod.DoubleCollapse
noncomputable section
open Filter CornerSpatial
open scoped Topology

private theorem coefficient_limits {p : ℕ → Data} {z : Data} (n : ℝ) (h : FiniteParameterLimit p z)
    {y : ℕ → ℝ} {a : ℝ} (ly : Tendsto y atTop (𝓝 a)) (ha : 0<a) (U V : Vec) :
    Tendsto (fun i => pc (p i) (y i) U) atTop (𝓝 (pc z a U)) ∧
    Tendsto (fun i => qc n (p i) (y i) U) atTop (𝓝 (qc n z a U)) ∧
    Tendsto (fun i => spatialForm n (p i) (y i) U V) atTop (𝓝 (spatialForm n z a U V)) := by
  have c (x : ℝ) : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have lh : Tendsto (fun i => (p i).h) atTop (𝓝 z.h) :=
    ((c 1).sub (h.w1.mul h.j1)).sub (h.w2.mul h.j2)
  have lz : Tendsto (fun i => Z (p i)) atTop (𝓝 (Z z)) := ((lh.add h.d).add h.e)
  have l1 : Tendsto (fun i => H1 n (p i)) atTop (𝓝 (H1 n z)) :=
    (((((c n).mul h.d).add ((c (n-1)).mul h.e)).add ((c (n^2-1)).mul h.f1)).add
      ((c ((n-1)^2-1)).mul h.g1))
  have lt : Tendsto (fun i => timeTerm n (p i)) atTop (𝓝 (timeTerm n z)) :=
    (((h.f0.add h.g0).sub h.w2).sub (h.w1.mul ((l1.sub (h.j1.mul h.w2)).sub (h.j2.mul h.w1))))
  have lp : Tendsto (fun i => pr (p i) (y i) U) atTop (𝓝 (pr z a U)) :=
    ((c U.1).mul (ly.add (h.j1.mul h.w1))).add (((c U.2).mul h.j2).mul h.w1)
  have lq : Tendsto (fun i => qr n (p i) (y i) U) atTop (𝓝 (qr n z a U)) :=
    ((c U.1).mul ((ly.mul (l1.sub (h.j2.mul h.w1))).sub (h.j1.mul lt))).add
      ((c U.2).mul ((ly.mul (ly.add (h.j2.mul h.w2))).sub (h.j2.mul lt)))
  exact ⟨lp.div ly ha.ne',lq.div ly ha.ne',
    ((((ly.sub lz).neg.mul lp).mul (c V.1)).add (lq.mul (c V.2))).div ly ha.ne'⟩

private theorem mp_limits (w v : ℝ) (n : ℝ) {p : ℕ → Data}
    (h : FiniteParameterLimit p (myersPerry w v)) (hw : w^2<1) (hv : v^2<1) :
    let z := myersPerry w v
    Tendsto (fun i => Y (p i)) atTop (𝓝 z.h) ∧ Tendsto (fun i => Z (p i)) atTop (𝓝 z.h) ∧
    Tendsto (fun i => S (p i)) atTop (𝓝 0) ∧
    Tendsto (fun i => pressureScale (p i)) atTop (𝓝 (1/(1-v^2))) := by
  let z := myersPerry w v
  have hh : Tendsto (fun i => (p i).h) atTop (𝓝 z.h) :=
    (tendsto_const_nhds.sub (h.w1.mul h.j1)).sub (h.w2.mul h.j2)
  have y : Tendsto (fun i => Y (p i)) atTop (𝓝 z.h) := by
    simpa only [Y, show (myersPerry w v).lamD=0 from rfl,add_zero] using hh.add h.d
  have zl : Tendsto (fun i => Z (p i)) atTop (𝓝 z.h) := by
    simpa only [Z, show (myersPerry w v).e=0 from rfl,add_zero] using y.add h.e
  have sc : Tendsto (fun i => S (p i)) atTop (𝓝 0) := by
    have t : Tendsto (fun i => S (p i)) atTop (𝓝 (z.lamD+z.e)) := h.d.add h.e
    simpa only [show z.lamD=0 from rfl,show z.e=0 from rfl,add_zero] using t
  obtain ⟨pos,scale,_⟩ := physical_block w v hw hv n
  have actual : Tendsto (fun i => pressureScale (p i)) atTop (𝓝 (pressureScale z)) := by
    have t := (sc.add (tendsto_const_nhds (x := (1:ℝ)))).add
      ((h.j2.mul ((h.w2.sub h.f0).sub h.g0)).div zl pos.ne')
    convert t using 1 <;> simp [pressureScale,S,Z,Y,z,myersPerry,leftTime]
  exact ⟨y,zl,sc,scale ▸ actual⟩

private theorem past {f : ℕ → ℝ} {a b : ℝ} (h : Tendsto f atTop (𝓝 a)) (lt : b<a) :
    ∀ᶠ i in atTop, b<f i := tendsto_const_nhds.eventually_lt h lt

private theorem not_escape (w v n : ℝ) (hw : w^2<1) (hv : v^2<1) (p : ℕ → Data)
    (h : FiniteParameterLimit p (myersPerry w v)) (d : ∀ i, SignedCorners n (p i))
    (escape : Tendsto (fun i => u n (p i)) atTop atTop) : False := by
  let z := myersPerry w v
  let C := (1-w^2)/(1-v^2)
  have hp : 0<C := div_pos (sub_pos.mpr hw) (sub_pos.mpr hv)
  obtain ⟨hz,_,prdiff,qq,ff⟩ := physical_block w v hw hv n
  obtain ⟨yl,zl,_,ps⟩ := mp_limits w v n h hw hv
  have qlim (A : Vec) := (coefficient_limits n h zl hz A (E n)).2.1
  have fl (A : Vec) := (coefficient_limits n h yl hz A (E n)).2.2
  have dx : Tendsto (fun i => qc n (p i) (Z (p i)) (D n)) atTop (𝓝 C) := by
    simpa only [qq,D,one_mul,C] using qlim (D n)
  have ex : Tendsto (fun i => qc n (p i) (Z (p i)) (E n)) atTop (𝓝 C) := by
    simpa only [qq,E,one_mul,C] using qlim (E n)
  have df : Tendsto (fun i => spatialForm n (p i) (Y (p i)) (D n) (E n)) atTop (𝓝 C) := by
    simpa only [ff,D,E,one_mul,C] using fl (D n)
  have ef : Tendsto (fun i => spatialForm n (p i) (Y (p i)) (E n) (E n)) atTop (𝓝 C) := by
    simpa only [ff,E,one_mul,C] using fl (E n)
  have weights (i : ℕ) : 0≤(p i).e/S (p i) ∧ (p i).e/S (p i)≤1 := by
    have s : 0<S (p i) := add_pos (d i).inner (d i).outer
    exact ⟨(div_pos (d i).outer s).le,(div_le_one s).2 (by unfold S; linarith [(d i).inner])⟩
  have inv := tendsto_inv_atTop_zero.comp escape
  have zero : Tendsto (fun i => pressureScale (p i)/(u n (p i))) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using ps.mul inv
  have small : Tendsto (fun i => ((p i).e/S (p i))*(pressureScale (p i)/u n (p i))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds zero
    all_goals
      filter_upwards [past ps (show 0<1/(1-v^2) by positivity)] with i hi
      have pos : 0≤pressureScale (p i)/u n (p i) := (div_pos hi (mul_pos (by norm_num) (d i).rMinus)).le
      first | exact mul_nonneg (weights i).1 pos | simpa only [one_mul] using mul_le_mul_of_nonneg_right (weights i).2 pos
  have jlim : Tendsto (fun i => outerRatio (p i)) atTop (𝓝 1) := by
    have goal := (ex.sub small).div dx hp.ne'
    rw [sub_zero,div_self hp.ne'] at goal
    apply goal.congr'
    filter_upwards [past dx hp] with i hi
    have rel := (actual_relations n (p i) (d i)).2.1
    have up : 0<u n (p i) := mul_pos (by norm_num) (d i).rMinus
    apply (div_eq_iff hi.ne').2
    field_simp [up.ne']
    linear_combination rel
  have ilim : Tendsto (fun i => innerRatio (p i)) atTop (𝓝 1) := by
    have comp := ef.div df hp.ne'
    rw [div_self hp.ne'] at comp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' jlim comp
    · filter_upwards [past jlim (by norm_num : (0:ℝ)<1)] with i hi
      have s : 0<S (p i) := add_pos (d i).inner (d i).outer
      have pos := (div_pos_iff_of_pos_right s).mp hi
      exact div_le_div_of_nonneg_left pos.le (d i).inner (by unfold S; linarith [(d i).outer])
    · filter_upwards [past df hp] with i hi
      apply (le_div_iff₀ hi).2
      linarith only [(actual_relations n (p i) (d i)).1]
  let I := fun i => innerRatio (p i)*pc (p i) (Y (p i)) (D n)-pc (p i) (Y (p i)) (E n)
  let J := fun i => outerRatio (p i)*pc (p i) (Z (p i)) (D n)-pc (p i) (Z (p i)) (E n)
  have inner : Tendsto I atTop (𝓝 (1/(1-w^2))) := by
    have t := (ilim.mul (coefficient_limits n h yl hz (D n) (E n)).1).sub
      (coefficient_limits n h yl hz (E n) (E n)).1
    simpa only [one_mul,prdiff] using t
  have pd := (coefficient_limits n h zl hz (D n) (E n)).1
  have outer : Tendsto J atTop (𝓝 (1/(1-w^2))) := by
    have t := (jlim.mul pd).sub (coefficient_limits n h zl hz (E n) (E n)).1
    simpa only [one_mul,prdiff] using t
  have bnd := pd.abs.add outer
  let B := |pc z z.h (D n)|+1/(1-w^2)+1
  have lim := bnd.eventually_lt tendsto_const_nhds (show |pc z z.h (D n)|+1/(1-w^2)<B by unfold B; linarith)
  have ht : 0<1/(1-w^2) := by positivity
  obtain ⟨i,hi,hj,upper,lower⟩ := (((past inner ht).and
    ((past outer ht).and (lim.and (escape.eventually_ge_atTop B))))).exists
  have rr : 0<r n (p i) := mul_pos (by norm_num) (d i).eMinus
  have eA : ((p i).e/S (p i))*pc (p i) (Z (p i)) (D n) ≤ |pc (p i) (Z (p i)) (D n)| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (weights i).1).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (weights i).2 (abs_nonneg (pc (p i) (Z (p i)) (D n))))
  have rel := (actual_relations n (p i) (d i)).2.2
  change r n (p i)*u n (p i) = r n (p i)*_+(r n (p i)-I i)*J i at rel
  change |pc (p i) (Z (p i)) (D n)|+J i<B at upper
  exact (not_lt_of_ge lower) ((le_of_mul_le_mul_left
    (show r n (p i)*u n (p i) ≤ r n (p i)*(|pc (p i) (Z (p i)) (D n)|+J i) by
        nlinarith only [rel,mul_nonneg hi.le hj.le,mul_le_mul_of_nonneg_left eA rr.le]) rr).trans_lt upper)

/-- The lower right residue stays uniformly bounded on a tail of every
signed, fully symmetric sequence approaching nonextremal Myers–Perry data. -/
theorem bounded_right_residue (w v n : ℝ) (hw : w^2<1) (hv : v^2<1) {p : ℕ → Data}
    (h : FiniteParameterLimit p (myersPerry w v)) (d : ∀ i, SignedCorners n (p i)) :
    ∃ B : ℝ, ∀ᶠ i in atTop, 2*residue n (p i) .R .ER ≤ B := by
  by_contra! bad
  have pick (i : ℕ) : ∃ k≥i, (i:ℝ)<u n (p k) := frequently_atTop.mp (bad (i:ℝ)) i
  choose k hk hl using pick
  have tk : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have tl : FiniteParameterLimit (fun i => p (k i)) (myersPerry w v) :=
    ⟨h.d.comp tk,h.e.comp tk,h.j1.comp tk,h.j2.comp tk,h.w1.comp tk,h.w2.comp tk,
      h.f0.comp tk,h.f1.comp tk,h.g0.comp tk,h.g1.comp tk⟩
  exact not_escape w v n hw hv _ tl (fun i => d (k i))
    (tendsto_atTop_mono (fun i => (hl i).le) tendsto_natCast_atTop_atTop)

/-- The physical outer raw gap diverges, and its relative gap approaches one
with error bounded by a constant times the sum of the two finite lengths. -/
theorem double_collapse_outer_gap (w v n : ℝ) (hw : w^2<1) (hv : v^2<1) {p : ℕ → Data}
    (h : FiniteParameterLimit p (myersPerry w v)) (d : ∀ i, SignedCorners n (p i)) :
    let b := fun i => cornerRelative (residue n (p i) .E .ER) (residue n (p i) .R .ER)
    let B := fun i => -(residue n (p i) .E .ER+residue n (p i) .R .ER)
    (∃ K : ℝ, 0<K ∧ ∀ᶠ i in atTop, 0≤1-b i ∧ 1-b i≤K*S (p i)) ∧
      Tendsto b atTop (𝓝 1) ∧ Tendsto B atTop atTop := by
  dsimp only
  let b := fun i => cornerRelative (residue n (p i) .E .ER) (residue n (p i) .R .ER)
  let B := fun i => -(residue n (p i) .E .ER+residue n (p i) .R .ER)
  let P := fun i => cornerPressure (p i) (S (p i))
  let C := 1/(1-v^2)
  have hc : 0<C := div_pos one_pos (sub_pos.mpr hv)
  have size (i : ℕ) : 0<S (p i) := add_pos (d i).inner (d i).outer
  have actual (i : ℕ) : S (p i)*P i=pressureScale (p i) := by
    have hz : 0<(p i).h+S (p i) := add_pos (d i).horizon (size i)
    have eq : Z (p i)=(p i).h+S (p i) := by unfold Z S Y; ring
    unfold P cornerPressure pressureScale; rw [eq]; field_simp [(size i).ne',hz.ne']
  have prod (i : ℕ) := (corner_products_of_spectral_symmetry n (p i) (d i).horizon (d i).inner
    (d i).outer (d i).symmetry).2
  have pos (i : ℕ) : 0<u n (p i) := mul_pos (by norm_num) (d i).rMinus
  have ppos (i : ℕ) : 0<P i := by rw [show P i=_ from (prod i).symm]; exact mul_pos (mul_pos_of_neg_of_neg (by norm_num) (d i).ePlus) (pos i)
  have raw (i : ℕ) : 2*u n (p i)*B i=P i-(u n (p i))^2 := by
    unfold B u P; rw [← prod i];ring
  have rel (i : ℕ) : (1-b i)*(P i+(u n (p i))^2)=2*(u n (p i))^2 := by
    unfold b cornerRelative u P; rw [abs_of_neg (d i).ePlus, abs_of_pos (d i).rMinus,← prod i]
    field_simp [show -residue n (p i) .E .ER+residue n (p i) .R .ER≠0 by linarith [(d i).ePlus,(d i).rMinus]]
    ring
  obtain ⟨A,bnd⟩ := bounded_right_residue w v n hw hv h d
  let M := max 1 A
  have hm : 0<M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨_,_,sc,ps⟩ := mp_limits w v n h hw hv
  let K := 4*M^2/C
  have hk : 0<K := by dsimp [K]; positivity
  have rate : ∀ᶠ i in atTop, 0≤1-b i ∧ 1-b i≤K*S (p i) := by
    filter_upwards [bnd,past ps (show C/2<C by linarith)] with i hi hass
    have bu : u n (p i)≤M := le_trans hi (le_max_right _ _)
    have hs : C/2<S (p i)*P i := (actual i).symm ▸ hass
    have s2 := sq_nonneg (u n (p i))
    have sp := add_pos_of_pos_of_nonneg (ppos i) s2
    have plus : 0≤1-b i := nonneg_of_mul_nonneg_left (by rw [rel i]; positivity) sp
    refine ⟨plus,?_⟩
    apply le_of_mul_le_mul_right ?_ hc
    change (1-b i)*C≤4*M^2/C*S (p i)*C
    field_simp [hc.ne']
    have aux := mul_le_mul_of_nonneg_left (show C≤2*(S (p i)*P i) by linarith) plus
    have aux2 := mul_nonneg s2 plus
    have upper := sq_le_sq' (by linarith [pos i] : -M≤u n (p i)) bu
    nlinarith only [aux,mul_nonneg (sub_nonneg.mpr upper) (size i).le,
      mul_nonneg aux2 (size i).le,congrArg (fun y => y*S (p i)) (rel i)]
  refine ⟨⟨K,hk,rate⟩,?_,?_⟩
  · have lim : Tendsto (fun i => 1-b i) atTop (𝓝 0) := by
      have ks := (tendsto_const_nhds (x := K)).mul sc
      rw [mul_zero] at ks
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ks
        (rate.mono fun _ hh => hh.1) (rate.mono fun _ hh => hh.2)
    have lim' := (tendsto_const_nhds (x := (1:ℝ))).sub lim
    simpa only [sub_zero,sub_sub_cancel] using lim'
  · have sgt : Tendsto (fun i => S (p i)) atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨sc,.of_forall size⟩
    have growth : Tendsto P atTop atTop := by
      apply (ps.pos_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp sgt)).congr'
      filter_upwards with i
      change pressureScale (p i)*(S (p i))⁻¹=P i
      rw [← actual i];field_simp [(size i).ne']
    rw [tendsto_atTop]
    intro x
    filter_upwards [bnd,growth.eventually_ge_atTop (M^2+2*M*|x|)] with i hi big
    have bu : u n (p i)≤M := le_trans hi (le_max_right _ _)
    have sqb := sq_le_sq' (by linarith [pos i] : -M≤u n (p i)) bu
    apply le_of_mul_le_mul_left ?_ (mul_pos (by norm_num : (0:ℝ)<2) (pos i))
    change 2*u n (p i)*x≤2*u n (p i)*B i
    rw [raw i]
    nlinarith only [big,sqb,mul_le_mul_of_nonneg_right bu (abs_nonneg x),
      mul_le_mul_of_nonneg_left (le_abs_self x) (pos i).le]

#print axioms double_collapse_outer_gap
#print axioms bounded_right_residue
end
end VacuumBlackHoles.FiveRod.DoubleCollapse
