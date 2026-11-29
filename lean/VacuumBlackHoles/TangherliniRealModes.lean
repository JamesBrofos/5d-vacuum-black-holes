import VacuumBlackHoles.TangherliniRealRoots

/-! Diagonal transport modes and their quotient law. Each of the three physical
entries has its own two signed frame factors and logarithmic currents. -/
namespace VacuumBlackHoles.PublishedExamples.Tangherlini.RealRoots
noncomputable section

abbrev ScalarField := ℝ → ℝ → ℝ

structure Mode where
  metric : ScalarField
  plus : ScalarField
  minus : ScalarField
  time : ScalarField
  space : ScalarField

structure Mode.RegularAt (m : Mode) (u v : ℝ) : Prop where
  metric_ne : m.metric u v ≠ 0
  plus_ne : m.plus u v ≠ 0
  minus_ne : m.minus u v ≠ 0
  metric_u : HasDerivAt (fun s => m.metric s v) ((v*m.time u v-m.space u v/2)*m.metric u v) u
  metric_v : HasDerivAt (m.metric u) ((m.space u v/2+u*m.time u v)*m.metric u v) v
  plus_u : HasDerivAt (fun s => m.plus s v) (v*m.time u v*m.plus u v) u
  minus_u : HasDerivAt (fun s => m.minus s v) (-(m.space u v/2)*m.minus u v) u
  plus_v : HasDerivAt (m.plus u) (m.space u v/2*m.plus u v) v
  minus_v : HasDerivAt (m.minus u) (u*m.time u v*m.minus u v) v

def endpoint (d : ℝ) : Mode :=
  ⟨n d,f d, fun u v => v/q d u v,timeRate d,spaceRate d⟩

def area : Mode :=
  ⟨fun u v => u*v,fun u _ => u,fun _ v => v,fun u v => 1/(u*v),fun _ _ => 0⟩

theorem endpoint_regular (d : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (endpoint d).RegularAt u v := by
  have hn := (roots_pos d hu hv).1.ne'
  have hp := (roots_pos d hu hv).2.ne'
  have hq := (factors_pos d hu hv).2.ne'
  have hr := (radius_pos d hu hv).ne'
  refine ⟨hn,(factors_pos d hu hv).1.ne',div_ne_zero hv.ne' hq,?_,?_,f_u d hu hv,?_,f_v d hu hv,?_⟩
  · apply (n_u d hu hv).congr_deriv
    simp only [endpoint,timeRate,spaceRate]
    field_simp
  · apply (n_v d hu hv).congr_deriv
    simp only [endpoint,timeRate,spaceRate,f]
    field_simp
    ring
  · apply ((hasDerivAt_const u v).div (q_u d hu hv) hq).congr_deriv
    simp only [endpoint,spaceRate]
    field_simp
    ring
  · apply ((hasDerivAt_id' v).div (q_v d hu hv) hq).congr_deriv
    simp only [endpoint,timeRate]
    have prod := roots_product d hu.le hv.le
    field_simp
    rw [radius_sum]
    linear_combination (n d u v + p d u v) * prod

theorem area_regular {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : area.RegularAt u v := by
  refine ⟨mul_ne_zero hu.ne' hv.ne',hu.ne',hv.ne',?_,?_,?_,?_,?_,?_⟩
  · apply ((hasDerivAt_id' u).mul_const v).congr_deriv
    dsimp [area]
    field_simp [hu.ne',hv.ne']
    ring
  · apply ((hasDerivAt_id' v).const_mul u).congr_deriv
    dsimp [area]
    field_simp [hu.ne',hv.ne']
    ring
  · apply (hasDerivAt_id' u).congr_deriv
    dsimp [area]
    field_simp [hu.ne',hv.ne']
  · simpa [area] using hasDerivAt_const u v
  · simpa [area] using hasDerivAt_const v u
  · apply (hasDerivAt_id' v).congr_deriv
    dsimp [area]
    field_simp [hu.ne',hv.ne']

def Mode.quot (a b : Mode) : Mode :=
  ⟨fun u v => a.metric u v/b.metric u v,fun u v => a.plus u v/b.plus u v,
   fun u v => a.minus u v/b.minus u v,fun u v => a.time u v-b.time u v,
   fun u v => a.space u v-b.space u v⟩

def Mode.signs (a : Mode) (g l r : ℝ) : Mode :=
  ⟨fun u v => g*a.metric u v,fun u v => l*a.plus u v,fun u v => r*a.minus u v,a.time,a.space⟩

private theorem quotient_deriv {F G : ℝ → ℝ} {t a b c : ℝ}
    (hf : HasDerivAt F (a*F t) t) (hg : HasDerivAt G (b*G t) t)
    (nz : G t ≠ 0) (hc : c=a-b) : HasDerivAt (fun s => F s/G s) (c*(F t/G t)) t := by
  apply (hf.div hg nz).congr_deriv
  rw [hc]
  field_simp

theorem Mode.RegularAt.quot {a b : Mode} {u v : ℝ} (ha : a.RegularAt u v) (hb : b.RegularAt u v) :
    (a.quot b).RegularAt u v := by
  refine ⟨div_ne_zero ha.metric_ne hb.metric_ne,div_ne_zero ha.plus_ne hb.plus_ne,
    div_ne_zero ha.minus_ne hb.minus_ne,?_,?_,?_,?_,?_,?_⟩
  · exact quotient_deriv ha.metric_u hb.metric_u hb.metric_ne (by dsimp [Mode.quot]; ring)
  · exact quotient_deriv ha.metric_v hb.metric_v hb.metric_ne (by dsimp [Mode.quot]; ring)
  · exact quotient_deriv ha.plus_u hb.plus_u hb.plus_ne (by dsimp [Mode.quot]; ring)
  · exact quotient_deriv ha.minus_u hb.minus_u hb.minus_ne (by dsimp [Mode.quot]; ring)
  · exact quotient_deriv ha.plus_v hb.plus_v hb.plus_ne (by dsimp [Mode.quot]; ring)
  · exact quotient_deriv ha.minus_v hb.minus_v hb.minus_ne (by dsimp [Mode.quot]; ring)

theorem Mode.RegularAt.signs {m : Mode} {u v g l r : ℝ} (h : m.RegularAt u v)
    (hg : g ≠ 0) (hl : l ≠ 0) (hr : r ≠ 0) : (m.signs g l r).RegularAt u v := by
  refine ⟨mul_ne_zero hg h.metric_ne,mul_ne_zero hl h.plus_ne,mul_ne_zero hr h.minus_ne,?_,?_,?_,?_,?_,?_⟩
  · apply (h.metric_u.const_mul g).congr_deriv
    dsimp [Mode.signs]
    ring
  · apply (h.metric_v.const_mul g).congr_deriv
    dsimp [Mode.signs]
    ring
  · apply (h.plus_u.const_mul l).congr_deriv
    dsimp [Mode.signs]
    ring
  · apply (h.minus_u.const_mul r).congr_deriv
    dsimp [Mode.signs]
    ring
  · apply (h.plus_v.const_mul l).congr_deriv
    dsimp [Mode.signs]
    ring
  · apply (h.minus_v.const_mul r).congr_deriv
    dsimp [Mode.signs]
    ring

def stationary (y : ℝ) := ((endpoint (y-1)).quot (endpoint y)).signs (-1) (-1) (-1)
def angularOne (y : ℝ) := (area.quot (endpoint (y-1))).signs 1 (-1) (-1)
def angularTwo (y : ℝ) := (endpoint y).signs 1 1 (-1)

theorem physical_modes (y : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (stationary y).RegularAt u v ∧ (angularOne y).RegularAt u v ∧ (angularTwo y).RegularAt u v := by
  have a := endpoint_regular y hu hv
  have b := endpoint_regular (y-1) hu hv
  exact ⟨(b.quot a).signs (by norm_num) (by norm_num) (by norm_num),
    ((area_regular hu hv).quot b).signs (by norm_num) (by norm_num) (by norm_num),
    a.signs (by norm_num) (by norm_num) (by norm_num)⟩

end
end VacuumBlackHoles.PublishedExamples.Tangherlini.RealRoots
