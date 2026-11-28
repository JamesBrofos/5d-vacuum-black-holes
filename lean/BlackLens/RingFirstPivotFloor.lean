import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational sign certificate for the three measured first-turn inequalities in
the split-ring angular moment. The dyadic subdivisions follow the independent
Bernstein calculation in `notes/ring-split-prefix-determinant-review.md`. -/
namespace BlackLens.RingFirstPivot
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def test0 (x t z : ℝ) := -t * x * (1 - x) + x * (-t * x * z^2 - x + 1)

private def form0 (n0 d0 n1 d1 n2 d2 : ℝ) :=
  d0 * d1 * d2^2 * n0 - d0 * d2^2 * n0 * n1 - d1 * d2^2 * n0^2 + d2^2 * n0^2 * n1 - n0^2 * n1 * n2^2

private theorem scaled0 (n0 n1 n2 : ℝ) {d0 d1 d2 : ℝ}
    (d₀ : 0<d0) (d₁ : 0<d1) (d₂ : 0<d2) (h : 0≤test0 (n0/d0) (n1/d1) (n2/d2)) :
    0 ≤ form0 n0 d0 n1 d1 n2 d2 := by
  have e : form0 n0 d0 n1 d1 n2 d2 = (d0^2 * d1 * d2^2) * test0 (n0/d0) (n1/d1) (n2/d2) := by
    unfold form0 test0
    field_simp; ring
  rw [e]
  exact mul_nonneg (by positivity) h

private def test1 (x t z : ℝ) := -t * x * (x + z * (2 - x) - 1)^2 + (-x + (1 - x) * (t * x - z^2 + 1)) * (-t * x * z^2 - x + 1)

private def form1 (n0 d0 n1 d1 n2 d2 : ℝ) :=
  d0^3 * d1^2 * d2^4 - d0^3 * d1^2 * d2^2 * n2^2 - 3 * d0^2 * d1^2 * d2^4 * n0
    + 2 * d0^2 * d1^2 * d2^2 * n0 * n2^2 + 4 * d0^2 * d1 * d2^3 * n0 * n1 * n2
    - 5 * d0^2 * d1 * d2^2 * n0 * n1 * n2^2 + d0^2 * d1 * n0 * n1 * n2^4 + 2 * d0 * d1^2 * d2^4 * n0^2
    - d0 * d1^2 * d2^2 * n0^2 * n2^2 - 6 * d0 * d1 * d2^3 * n0^2 * n1 * n2
    + 6 * d0 * d1 * d2^2 * n0^2 * n1 * n2^2 - d0 * d1 * n0^2 * n1 * n2^4 - d0 * d2^2 * n0^2 * n1^2 * n2^2
    + 2 * d1 * d2^3 * n0^3 * n1 * n2 - d1 * d2^2 * n0^3 * n1 * n2^2 + d2^2 * n0^3 * n1^2 * n2^2

private theorem scaled1 (n0 n1 n2 : ℝ) {d0 d1 d2 : ℝ}
    (d₀ : 0<d0) (d₁ : 0<d1) (d₂ : 0<d2) (h : 0≤test1 (n0/d0) (n1/d1) (n2/d2)) :
    0 ≤ form1 n0 d0 n1 d1 n2 d2 := by
  have e : form1 n0 d0 n1 d1 n2 d2 = (d0^3 * d1^2 * d2^4) * test1 (n0/d0) (n1/d1) (n2/d2) := by
    unfold form1 test1
    field_simp; ring
  rw [e]
  exact mul_nonneg (by positivity) h

private def test2 (x t z : ℝ) := -t * x * (-t * x * (1 - x) + x + z^2 * (1 - x) - 2 * z * (x + z * (2 - x) - 1) + (x + z * (2 - x) - 1)^2) - (-t * x * z^2 - x + 1) * (-t * x * (1 - x) - x * z^2 + x)

private def form2 (n0 d0 n1 d1 n2 d2 : ℝ) :=
  -d0^2 * d1^2 * d2^4 * n0 + d0^2 * d1^2 * d2^2 * n0 * n2^2 + 2 * d0^2 * d1 * d2^3 * n0 * n1 * n2
    - d0^2 * d1 * d2^2 * n0 * n1 * n2^2 + d0 * d1^2 * d2^4 * n0^2 - d0 * d1^2 * d2^2 * n0^2 * n2^2
    - d0 * d1 * d2^4 * n0^2 * n1 - 4 * d0 * d1 * d2^3 * n0^2 * n1 * n2
    + 4 * d0 * d1 * d2^2 * n0^2 * n1 * n2^2 - d0 * d1 * n0^2 * n1 * n2^4 + d0 * d2^4 * n0^2 * n1^2
    - d0 * d2^2 * n0^2 * n1^2 * n2^2 + 2 * d1 * d2^3 * n0^3 * n1 * n2 - d1 * d2^2 * n0^3 * n1 * n2^2
    - d2^4 * n0^3 * n1^2 + d2^2 * n0^3 * n1^2 * n2^2

private theorem scaled2 (n0 n1 n2 : ℝ) {d0 d1 d2 : ℝ}
    (d₀ : 0<d0) (d₁ : 0<d1) (d₂ : 0<d2) (h : 0≤test2 (n0/d0) (n1/d1) (n2/d2)) :
    0 ≤ form2 n0 d0 n1 d1 n2 d2 := by
  have e : form2 n0 d0 n1 d1 n2 d2 = (d0^3 * d1^2 * d2^4) * test2 (n0/d0) (n1/d1) (n2/d2) := by
    unfold form2 test2
    field_simp; ring
  rw [e]
  exact mul_nonneg (by positivity) h

private def chart (a b u : ℝ) := (a+b*u)/(1+u)
private theorem coordinates (a b x : ℝ) (lo : a≤x) (hi : x<b) :
    ∃ u : ℝ, 0≤u ∧ x=chart a b u := by
  refine ⟨(x-a)/(b-x), div_nonneg (sub_nonneg.mpr lo) (sub_pos.mpr hi).le, ?_⟩
  have nonneg := div_nonneg (sub_nonneg.mpr lo) (sub_pos.mpr hi).le
  have den : 0 < 1+(x-a)/(b-x) := by linarith
  unfold chart
  apply (eq_div_iff den.ne').mpr
  field_simp [sub_ne_zero.mpr hi.ne']; ring

private theorem exclude0 {x t z a b c d e f : ℝ}
    (hx0 : a≤x) (hx1 : x<b) (ht0 : c≤t) (ht1 : t<d) (hz0 : e≤z) (hz1 : z<f)
    (p : 0≤test0 x t z)
    (sign : ∀ U V W : ℝ, 0≤U → 0≤V → 0≤W →
      form0 (a+b*U) (1+U) (c+d*V) (1+V) (e+f*W) (1+W) < 0) : False := by
  obtain ⟨U,hU,rfl⟩ := coordinates _ _ _ hx0 hx1
  obtain ⟨V,hV,rfl⟩ := coordinates _ _ _ ht0 ht1
  obtain ⟨W,hW,rfl⟩ := coordinates _ _ _ hz0 hz1
  exact (not_lt_of_ge (scaled0 _ _ _ (by positivity) (by positivity) (by positivity) p))
    (sign U V W hU hV hW)

private theorem exclude1 {x t z a b c d e f : ℝ}
    (hx0 : a≤x) (hx1 : x<b) (ht0 : c≤t) (ht1 : t<d) (hz0 : e≤z) (hz1 : z<f)
    (p : 0≤test1 x t z)
    (sign : ∀ U V W : ℝ, 0≤U → 0≤V → 0≤W →
      form1 (a+b*U) (1+U) (c+d*V) (1+V) (e+f*W) (1+W) < 0) : False := by
  obtain ⟨U,hU,rfl⟩ := coordinates _ _ _ hx0 hx1
  obtain ⟨V,hV,rfl⟩ := coordinates _ _ _ ht0 ht1
  obtain ⟨W,hW,rfl⟩ := coordinates _ _ _ hz0 hz1
  exact (not_lt_of_ge (scaled1 _ _ _ (by positivity) (by positivity) (by positivity) p))
    (sign U V W hU hV hW)

private theorem exclude2 {x t z a b c d e f : ℝ}
    (hx0 : a≤x) (hx1 : x<b) (ht0 : c≤t) (ht1 : t<d) (hz0 : e≤z) (hz1 : z<f)
    (p : 0≤test2 x t z)
    (sign : ∀ U V W : ℝ, 0≤U → 0≤V → 0≤W →
      form2 (a+b*U) (1+U) (c+d*V) (1+V) (e+f*W) (1+W) < 0) : False := by
  obtain ⟨U,hU,rfl⟩ := coordinates _ _ _ hx0 hx1
  obtain ⟨V,hV,rfl⟩ := coordinates _ _ _ ht0 ht1
  obtain ⟨W,hW,rfl⟩ := coordinates _ _ _ hz0 hz1
  exact (not_lt_of_ge (scaled2 _ _ _ (by positivity) (by positivity) (by positivity) p))
    (sign U V W hU hV hW)

local macro "negative_box" : tactic => `(tactic|(
  intro U V W hU hV hW
  apply neg_pos.mp
  first | unfold form0 | unfold form1 | unfold form2
  ring_nf
  positivity))

/-- Three necessary comparisons after clearing the denominators of the
measured first-turn angular Gram. The sign of the jump has been removed. -/
def Conditions (x y z : ℝ) : Prop :=
  let v := 1-x
  let d := v-y*z^2
  let k := (2-x)*z-v
  0 ≤ x*d-y*v ∧ 0 ≤ d*(v*(1+y-z^2)-x)-y*k^2 ∧
    d*(x-x*z^2-v*y)+y*(v*z^2+x-v*y+k^2-2*z*k) ≤ 0

private theorem region0 {x t z : ℝ}
    (hx0 : (10/29)≤x) (hx1 : x<(49/116))
    (ht0 : (1/2)≤t) (ht1 : t<1)
    (hz0 : (1/2)≤z) (hz1 : z<(3/4))
    (p0 : 0≤test0 x t z) (p1 : 0≤test1 x t z) (p2 : 0≤test2 x t z) : False := by
  rcases lt_or_ge x (89/232) with hx1|hx0
  · rcases lt_or_ge t (3/4) with ht1|ht0
    · rcases lt_or_ge z (5/8) with hz1|hz0
      · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
        negative_box
      · rcases lt_or_ge x (169/464) with hx1|hx0
        · rcases lt_or_ge t (5/8) with ht1|ht0
          · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
            negative_box
          · rcases lt_or_ge z (11/16) with hz1|hz0
            · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
              negative_box
            · rcases lt_or_ge x (329/928) with hx1|hx0
              · rcases lt_or_ge t (11/16) with ht1|ht0
                · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                  negative_box
                · rcases lt_or_ge z (23/32) with hz1|hz0
                  · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                    negative_box
                  · rcases lt_or_ge x (649/1856) with hx1|hx0
                    · rcases lt_or_ge t (23/32) with ht1|ht0
                      · rcases lt_or_ge z (47/64) with hz1|hz0
                        · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                          negative_box
                        · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
                          negative_box
                      · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
                        negative_box
                    · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
                      negative_box
              · rcases lt_or_ge t (11/16) with ht1|ht0
                · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                  negative_box
                · rcases lt_or_ge z (23/32) with hz1|hz0
                  · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                    negative_box
                  · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
                    negative_box
        · rcases lt_or_ge t (5/8) with ht1|ht0
          · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
            negative_box
          · rcases lt_or_ge z (11/16) with hz1|hz0
            · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
              negative_box
            · rcases lt_or_ge x (347/928) with hx1|hx0
              · rcases lt_or_ge t (11/16) with ht1|ht0
                · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                  negative_box
                · rcases lt_or_ge z (23/32) with hz1|hz0
                  · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                    negative_box
                  · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
                    negative_box
              · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
                negative_box
    · rcases lt_or_ge z (5/8) with hz1|hz0
      · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
        negative_box
      · rcases lt_or_ge x (169/464) with hx1|hx0
        · rcases lt_or_ge t (7/8) with ht1|ht0
          · rcases lt_or_ge z (11/16) with hz1|hz0
            · rcases lt_or_ge x (329/928) with hx1|hx0
              · rcases lt_or_ge t (13/16) with ht1|ht0
                · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                  negative_box
                · rcases lt_or_ge z (21/32) with hz1|hz0
                  · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                    negative_box
                  · rcases lt_or_ge x (649/1856) with hx1|hx0
                    · rcases lt_or_ge t (27/32) with ht1|ht0
                      · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                        negative_box
                      · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                        negative_box
                    · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                      negative_box
              · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                negative_box
            · rcases lt_or_ge x (329/928) with hx1|hx0
              · rcases lt_or_ge t (13/16) with ht1|ht0
                · rcases lt_or_ge z (23/32) with hz1|hz0
                  · rcases lt_or_ge x (649/1856) with hx1|hx0
                    · rcases lt_or_ge t (25/32) with ht1|ht0
                      · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                        negative_box
                      · rcases lt_or_ge z (45/64) with hz1|hz0
                        · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                          negative_box
                        · rcases lt_or_ge x (1289/3712) with hx1|hx0
                          · rcases lt_or_ge t (51/64) with ht1|ht0
                            · rcases lt_or_ge z (91/128) with hz1|hz0
                              · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                                negative_box
                              · rcases lt_or_ge x (2569/7424) with hx1|hx0
                                · rcases lt_or_ge t (101/128) with ht1|ht0
                                  · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                                    negative_box
                                  · rcases lt_or_ge z (183/256) with hz1|hz0
                                    · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                                      negative_box
                                    · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                                      negative_box
                                · rcases lt_or_ge t (101/128) with ht1|ht0
                                  · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                                    negative_box
                                  · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                                    negative_box
                            · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                              negative_box
                          · rcases lt_or_ge t (51/64) with ht1|ht0
                            · rcases lt_or_ge z (91/128) with hz1|hz0
                              · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                                negative_box
                              · rcases lt_or_ge x (2587/7424) with hx1|hx0
                                · rcases lt_or_ge t (101/128) with ht1|ht0
                                  · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                                    negative_box
                                  · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                                    negative_box
                                · rcases lt_or_ge t (101/128) with ht1|ht0
                                  · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                                    negative_box
                                  · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                                    negative_box
                            · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                              negative_box
                    · rcases lt_or_ge t (25/32) with ht1|ht0
                      · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                        negative_box
                      · rcases lt_or_ge z (45/64) with hz1|hz0
                        · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                          negative_box
                        · rcases lt_or_ge x (1307/3712) with hx1|hx0
                          · rcases lt_or_ge t (51/64) with ht1|ht0
                            · rcases lt_or_ge z (91/128) with hz1|hz0
                              · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                                negative_box
                              · rcases lt_or_ge x (2605/7424) with hx1|hx0
                                · rcases lt_or_ge t (101/128) with ht1|ht0
                                  · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                                    negative_box
                                  · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                                    negative_box
                                · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                                  negative_box
                            · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                              negative_box
                          · rcases lt_or_ge t (51/64) with ht1|ht0
                            · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                              negative_box
                            · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                              negative_box
                  · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
                    negative_box
                · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                  negative_box
              · rcases lt_or_ge t (13/16) with ht1|ht0
                · rcases lt_or_ge z (23/32) with hz1|hz0
                  · rcases lt_or_ge x (23/64) with hx1|hx0
                    · rcases lt_or_ge t (25/32) with ht1|ht0
                      · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                        negative_box
                      · rcases lt_or_ge z (45/64) with hz1|hz0
                        · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                          negative_box
                        · rcases lt_or_ge x (1325/3712) with hx1|hx0
                          · rcases lt_or_ge t (51/64) with ht1|ht0
                            · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                              negative_box
                            · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                              negative_box
                          · rcases lt_or_ge t (51/64) with ht1|ht0
                            · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                              negative_box
                            · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                              negative_box
                    · rcases lt_or_ge t (25/32) with ht1|ht0
                      · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                        negative_box
                      · rcases lt_or_ge z (45/64) with hz1|hz0
                        · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                          negative_box
                        · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
                          negative_box
                  · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
                    negative_box
                · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                  negative_box
          · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
            negative_box
        · rcases lt_or_ge t (7/8) with ht1|ht0
          · rcases lt_or_ge z (11/16) with hz1|hz0
            · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
              negative_box
            · rcases lt_or_ge x (347/928) with hx1|hx0
              · rcases lt_or_ge t (13/16) with ht1|ht0
                · rcases lt_or_ge z (23/32) with hz1|hz0
                  · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
                    negative_box
                  · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
                    negative_box
                · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
                  negative_box
              · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
                negative_box
          · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
            negative_box
  · rcases lt_or_ge t (3/4) with ht1|ht0
    · rcases lt_or_ge z (5/8) with hz1|hz0
      · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
        negative_box
      · rcases lt_or_ge x (187/464) with hx1|hx0
        · rcases lt_or_ge t (5/8) with ht1|ht0
          · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
            negative_box
          · rcases lt_or_ge z (11/16) with hz1|hz0
            · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
              negative_box
            · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
              negative_box
        · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
          negative_box
    · rcases lt_or_ge z (5/8) with hz1|hz0
      · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
        negative_box
      · rcases lt_or_ge x (187/464) with hx1|hx0
        · rcases lt_or_ge t (7/8) with ht1|ht0
          · rcases lt_or_ge z (11/16) with hz1|hz0
            · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
              negative_box
            · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
              negative_box
          · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
            negative_box
        · rcases lt_or_ge t (7/8) with ht1|ht0
          · rcases lt_or_ge z (11/16) with hz1|hz0
            · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
              negative_box
            · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
              negative_box
          · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
            negative_box

private theorem region1 {x t z : ℝ}
    (hx0 : (49/116)≤x) (hx1 : x<(1/2))
    (ht0 : (1/2)≤t) (ht1 : t<1)
    (hz0 : (1/2)≤z) (hz1 : z<(3/4))
    (p0 : 0≤test0 x t z) (p1 : 0≤test1 x t z) (p2 : 0≤test2 x t z) : False := by
  rcases lt_or_ge x (107/232) with hx1|hx0
  · rcases lt_or_ge t (3/4) with ht1|ht0
    · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
      negative_box
    · rcases lt_or_ge z (5/8) with hz1|hz0
      · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
        negative_box
      · rcases lt_or_ge x (205/464) with hx1|hx0
        · rcases lt_or_ge t (7/8) with ht1|ht0
          · rcases lt_or_ge z (11/16) with hz1|hz0
            · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
              negative_box
            · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
              negative_box
          · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
            negative_box
        · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
          negative_box
  · rcases lt_or_ge t (3/4) with ht1|ht0
    · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
      negative_box
    · rcases lt_or_ge z (5/8) with hz1|hz0
      · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
        negative_box
      · apply exclude0 hx0 hx1 ht0 ht1 hz0 hz1 p0
        negative_box

/-- The measured three-row inequalities force the smaller exterior pivot
above 29/10. Both signed jump orientations give the same conditions at |z|. -/
theorem measured_first_pivot {P r z : ℝ} (hP : 2<P) (hr : P<r)
    (z0 : 1/2≤z) (hz1 : z<1) (h : Conditions (1/P) (1/r) z) : 29/10<P := by
  by_contra! hh
  have PP : 0<P := by linarith
  have RR : 0<r := PP.trans hr
  let x := 1/P
  let t := P/r
  have hx0 : 10/29≤x := by
    dsimp [x]; apply (le_div_iff₀ PP).2; linarith
  have hx1 : x<1/2 := by
    dsimp [x]; apply (div_lt_iff₀ PP).2; linarith
  have ht0 : 0≤t := (div_pos PP RR).le
  have ht1 : t<1 := (div_lt_one RR).2 hr
  have hz0 := z0
  have yt : x*t=1/r := by dsimp [x,t]; field_simp
  have h' : Conditions x (x*t) z := by rw [yt]; exact h
  obtain ⟨a,b,c⟩ := h'
  have p0 : 0≤test0 x t z := by unfold test0; convert a using 1; ring
  have p1 : 0≤test1 x t z := by unfold test1; convert b using 1; ring
  have p2 : 0≤test2 x t z := by unfold test2; convert neg_nonneg.mpr c using 1; ring
  rcases lt_or_ge x (49/116) with hx1|hx0
  · rcases lt_or_ge t (1/2) with ht1|ht0
    · rcases lt_or_ge z (3/4) with hz1|hz0
      · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
        negative_box
      · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
        negative_box
    · rcases lt_or_ge z (3/4) with hz1|hz0
      · exact region0 hx0 hx1 ht0 ht1 hz0 hz1 p0 p1 p2
      · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
        negative_box
  · rcases lt_or_ge t (1/2) with ht1|ht0
    · rcases lt_or_ge z (3/4) with hz1|hz0
      · apply exclude2 hx0 hx1 ht0 ht1 hz0 hz1 p2
        negative_box
      · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
        negative_box
    · rcases lt_or_ge z (3/4) with hz1|hz0
      · exact region1 hx0 hx1 ht0 ht1 hz0 hz1 p0 p1 p2
      · apply exclude1 hx0 hx1 ht0 ht1 hz0 hz1 p1
        negative_box

theorem measured_witness : Conditions (1/4) (10/51) (73/100) := by norm_num [Conditions]

theorem low_pivot_control : ¬Conditions (1/(14/5)) (1/5) (3/4) := by norm_num [Conditions]

#print axioms measured_first_pivot
#print axioms measured_witness
#print axioms low_pivot_control
end
end BlackLens.RingFirstPivot
