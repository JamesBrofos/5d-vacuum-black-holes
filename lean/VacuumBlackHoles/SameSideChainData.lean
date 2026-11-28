import VacuumBlackHoles.SameSideListChain
import VacuumBlackHoles.SameSideTimeSign
import VacuumBlackHoles.SameSideLowerPoles

/-! A same-side chain with arbitrary finite axial frames and lengths. The
strict signs are imposed on incident physical entries of the original
matrices. The two exterior spatial potentials remain free. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix
open scoped Matrix

structure Data where
  j1 : ℝ
  j2 : ℝ
  w1 : ℝ
  w2 : ℝ
  inner : List R
  last : R
  leftX : ℝ
  rightX : ℝ

def Data.axes (p : Data) := p.inner++[p.last]
def Data.charges (p : Data) : SameSide.Data ℝ := ⟨p.j1,p.j2,p.w1,p.w2,[]⟩
def Data.H (p : Data) := p.charges.horizon
def Data.h (p : Data) := p.charges.h
def Data.Beta (p : Data) := p.w2-(p.axes.map fun a => a.inv 2 2*a.upper.1).sum
def Data.alpha (p : Data) := p.w1-(p.axes.map fun a => a.inv 2 1*a.upper.1).sum
def Data.L (p : Data) := leftRod (p.Beta,p.leftX)
def Data.right (p : Data) : R :=
  let S : M := !![1,0,0;0,0,1;0,1,0]
  ⟨⟨S,S⟩,0,(-p.alpha,p.rightX),(0,0)⟩
def Data.preRods (p : Data) := p.H::p.inner
def Data.finite (p : Data) := p.H::p.axes
def Data.S (p : Data) := (p.axes.map Rod.length).sum
def Data.Y (p : Data) := lastY 0 p.preRods
def Data.Z (p : Data) := lastY 0 p.finite
def Data.before (p : Data) := junctions 0 p.L p.finite
def Data.terminal (p : Data) : K := ⟨p.Z,p.last,p.right⟩
def Data.corners (p : Data) := p.before++[p.terminal]
def Data.LH (p : Data) : K := ⟨0,p.L,p.H⟩
def Data.afterLH (p : Data) := junctions p.h p.H (p.axes++[p.right])
def Data.spectral (p : Data) (y : ℝ) := infinityForm*forwardProduct p.corners y
def Data.rightNum (p : Data) := numerator p.corners [] p.right
def Data.lastNum (p : Data) := numerator p.before [p.terminal] p.last
def Data.u (p : Data) := 2*rightResidue p.before p.terminal []
def Data.q (p : Data) := -2*leftResidue p.before p.terminal []
def Data.m (p : Data) := p.last.inv 2 1
def Data.t (p : Data) := p.last.inv 2 2

structure NormalAxis (a : R) : Prop where
  frame : Axial a.toFrame
  time : a.basis 0 0=1
  gauge : a.lower=(0,0)
  positive : 0<a.length

structure Signed (p : Data) : Prop where
  horizon : 0<p.h
  axes : ∀ a∈p.axes, NormalAxis a
  symmetry : ∀ y,(p.spectral y).IsSymm
  left : leftResidue [] p.LH p.afterLH<0
  horizonLower : ∀ l c r, p.before=l++c::r → c.atY=0 → rightResidue l c (r++[p.terminal])<0
  axialLower : ∀ l c r, p.before=l++c::r → c.atY≠0 → 0<rightResidue l c (r++[p.terminal])
  right : 0<p.u
  terminal : 0<p.q

theorem signed_last (p : Data) (h : Signed p) : NormalAxis p.last := h.axes _ (by simp [Data.axes])

theorem signed_inner (p : Data) (h : Signed p) {a : R} (ha : a∈p.inner) : NormalAxis a :=
  h.axes _ (List.mem_append_left _ ha)

theorem right_axial (p : Data) : Axial p.right.toFrame := by
  exact SameSide.right_axial (⟨0,0,0,0,[]⟩ : SameSide.Data ℝ)

theorem valid_finite (p : Data) (h : Signed p) :
    ∀ a∈p.finite, a.toFrame.Valid ∧ a.lower=(0,0) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|q
  · exact ⟨horizon_valid _,rfl⟩
  · exact ⟨(h.axes _ q).frame.valid,(h.axes _ q).gauge⟩

theorem frames_positive (p : Data) (h : Signed p) : ∀ a∈p.finite, 0<a.length := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|q
  · exact h.horizon
  · exact (h.axes _ q).positive

theorem finite_append (p : Data) : p.finite=p.preRods++[p.last] := rfl

theorem lastRod_append (a : R) (xs ys : List R) :
    lastRod a (xs++ys)=lastRod (lastRod a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simp [lastRod,ih]

theorem terminal_eq (p : Data) : lastRod p.L p.finite=p.last := by
  rw [finite_append,lastRod_append]
  rfl

theorem upper_positions (p : Data) : p.Z=p.Y+p.last.length ∧ p.Z=p.h+p.S := by
  constructor
  · rw [Data.Z,finite_append,lastY_append];rfl
  · rw [Data.Z,lastY_value];simp [Data.finite,Data.h,Data.H,SameSide.Data.horizon,Data.S]

theorem source_corners (p : Data) : p.corners=junctions 0 p.L (p.finite++[p.right]) := by
  rw [junctions_append,terminal_eq]
  rfl

theorem first_corners (p : Data) : p.corners=p.LH::p.afterLH := by
  rw [source_corners]
  simp [Data.finite,Data.LH,Data.afterLH,junctions,Data.H,Data.h,SameSide.Data.horizon]

theorem canonical_positive (p : Data) (h : Signed p) : 0<p.S ∧ 0<p.Z ∧ 0<p.Y := by
  have inner : 0≤(p.inner.map Rod.length).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (signed_inner p h ha).positive.le
  have hs : 0<p.S := by
    simp [Data.S,Data.axes]
    linarith [(signed_last p h).positive]
  refine ⟨hs,by rw [upper_positions p |>.2];exact add_pos h.horizon hs,?_⟩
  rw [Data.Y,lastY_value]
  simp only [Data.preRods,List.map_cons,List.sum_cons,zero_add]
  exact add_pos_of_pos_of_nonneg h.horizon inner

theorem nodes_lower (xs : List R) (z : ℝ) (h : ∀ a∈xs,0<a.length) :
    ∀ x∈starts z xs++[lastY z xs], z≤x := by
  induction xs generalizing z with
  | nil => simp [starts,lastY]
  | cons a xs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hs
    · rfl
    · exact le_trans (by linarith [h a (.head _)]) (ih _ (fun b hb => h b (.tail _ hb)) x hs)

theorem increasing_nodes (xs : List R) (z : ℝ) (h : ∀ a∈xs,0<a.length) :
    (starts z xs++[lastY z xs]).Pairwise (·<·) := by
  induction xs generalizing z with
  | nil => simp [starts,lastY]
  | cons a xs ih =>
    apply List.Pairwise.cons
    · intro x hx;exact lt_of_lt_of_le (by linarith [h a (.head _)])
        (nodes_lower xs (z+a.length) (fun b hb => h b (.tail _ hb)) x hx)
    · exact ih _ (fun b hb => h b (.tail _ hb))

theorem nodes_eq (p : Data) : p.corners.map Corner.atY=starts 0 p.finite++[p.Z] := by
  simp [Data.corners,Data.before,junctions_nodes,Data.terminal]

theorem nodes_pairwise (p : Data) (h : Signed p) : (p.corners.map Corner.atY).Pairwise (·<·) := by
  rw [nodes_eq]
  exact increasing_nodes _ _ (frames_positive p h)

theorem prefix_valid (z : ℝ) (a : R) (xs : List R) (ha : a.toFrame.Valid)
    (valid : ∀ r∈xs,r.toFrame.Valid) : ∀ c∈junctions z a xs,validCorner c := by
  induction xs generalizing a z with
  | nil => simp [junctions]
  | cons b xs ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|q
    · exact ⟨ha,valid b (.head _)⟩
    · exact ih _ _ (valid b (.head _)) (fun r hr => valid r (.tail _ hr)) c q

theorem before_valid (p : Data) (h : Signed p) : ∀ c∈p.before,validCorner c :=
  prefix_valid 0 p.L p.finite (left_valid _) (fun r hr => (valid_finite p h r hr).1)

theorem all_valid (p : Data) (h : Signed p) : ∀ c∈p.corners,validCorner c := by
  intro c hc
  rcases List.mem_append.mp hc with left|right
  · exact before_valid p h c left
  · have e : c=p.terminal := by simpa using right
    subst c;exact ⟨(signed_last p h).frame.valid,(right_axial p).valid⟩

theorem right_symmetric (p : Data) (h : Signed p) (y : ℝ) : (p.rightNum y).IsSymm :=
  numerator_symmetric p.corners [] _ y (all_valid p h) (by simpa [Data.spectral] using h.symmetry)

theorem before_lower_rod (a : R) (xs : List R) (z : ℝ) {c : K} (hc : c∈junctions z a xs) :
    c.right∈xs := by
  induction xs generalizing a z with
  | nil => simp [junctions] at hc
  | cons b xs ih =>
    rcases List.mem_cons.mp hc with rfl|r
    · exact .head _
    · exact .tail _ (ih _ _ r)

theorem lower_gauge (p : Data) (h : Signed p) {c : K} (hc : c∈p.before) : c.right.lower=(0,0) :=
  (valid_finite p h c.right (before_lower_rod _ _ _ hc)).2

#print axioms right_symmetric
end
end VacuumBlackHoles.SameSide.Chain
