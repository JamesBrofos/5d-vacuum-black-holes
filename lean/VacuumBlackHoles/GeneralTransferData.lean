import VacuumBlackHoles.GeneralTransferNative
import VacuumBlackHoles.SameSideChainNodes

/-! The mass-normalized original system on arbitrary primitive axial lists
on either side of a single horizon. All source signs are physical 22 entries
at the appropriate native common endpoint. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Finset
open scoped Matrix

structure Data where
  j1 : ℝ
  j2 : ℝ
  w1 : ℝ
  w2 : ℝ
  leftAxes : List R
  rightAxes : List R

def Data.charges (d : Data) : SameSide.Data ℝ := ⟨d.j1,d.j2,d.w1,d.w2,[]⟩
def Data.H (d : Data) := d.charges.horizon
def Data.h (d : Data) := d.charges.h
def Data.finite (d : Data) := d.leftAxes++d.H::d.rightAxes
def Data.axes (d : Data) := d.leftAxes++d.rightAxes
def forwardJump (a : R) := -Chain.jump a
def Data.totalJump (d : Data) := (d.finite.map forwardJump).sum
def Data.L (d : Data) := leftRod (d.totalJump 0 2,d.totalJump 1 2)
def Data.right (d : Data) : R :=
  let S : M := !![1,0,0;0,0,1;0,1,0]
  ⟨⟨S,S⟩,0,(-d.totalJump 0 1,-d.totalJump 2 1),(0,0)⟩
def Data.A (d : Data) := Chain.lastY 0 d.leftAxes
def Data.B (d : Data) := d.A+d.h
def Data.Z (d : Data) := Chain.lastY 0 d.finite
def Data.firstPart (d : Data) := junctions 0 d.L d.leftAxes
def Data.leftNeighbor (d : Data) := Chain.lastRod d.L d.leftAxes
def Data.rightNeighbor (d : Data) := d.rightAxes.head?.getD d.right
def Data.horizonLower (d : Data) : K := ⟨d.A,d.leftNeighbor,d.H⟩
def Data.horizonUpper (d : Data) : K := ⟨d.B,d.H,d.rightNeighbor⟩
def Data.afterH (d : Data) := junctions d.B d.H (d.rightAxes++[d.right])
def Data.lastPart (d : Data) := d.afterH.tail
def Data.corners (d : Data) := junctions 0 d.L (d.finite++[d.right])
def Data.nodes (d : Data) := (d.corners.map Corner.atY).toFinset
def Data.spectral (d : Data) (y : ℝ) := infinityForm*forwardProduct d.corners y
def Data.horizonNum (d : Data) := numerator (d.firstPart++[d.horizonLower]) d.afterH d.H
def Data.leftNum (d : Data) := numerator [] d.corners d.L
def Data.rightNum (d : Data) := numerator d.corners [] d.right
def Data.Dplus (d : Data) := -2*leftResidue d.firstPart d.horizonLower d.afterH
def Data.Hminus (d : Data) := -2*rightResidue d.firstPart d.horizonLower d.afterH
def Data.Hplus (d : Data) := 2*leftResidue (d.firstPart++[d.horizonLower]) d.horizonUpper d.lastPart
def Data.Rminus (d : Data) := 2*rightResidue (d.firstPart++[d.horizonLower]) d.horizonUpper d.lastPart

structure Signed (d : Data) : Prop where
  horizon : 0<d.h
  axes : ∀ a∈d.axes,Chain.NormalAxis a
  symmetry : ∀ y,(d.spectral y).IsSymm
  upperH : 0<d.Hplus
  lowerH : 0<d.Hminus
  upperAxis : ∀ l c r,d.corners=l++c::r → c.atY≠d.B → leftResidue l c r<0
  lowerAxis : ∀ l c r,d.corners=l++c::r → c.atY≠d.A → 0<rightResidue l c r

theorem positive_finite (d : Data) (h : Signed d) : ∀ a∈d.finite,0<a.length := by
  intro a ha
  rcases List.mem_append.mp ha with q|q
  · exact (h.axes a (List.mem_append_left _ q)).positive
  · rcases List.mem_cons.mp q with rfl|q
    · exact h.horizon
    · exact (h.axes a (List.mem_append_right _ q)).positive

theorem valid_finite (d : Data) (h : Signed d) : ∀ a∈d.finite,a.toFrame.Valid ∧ a.lower=(0,0) := by
  intro a ha
  rcases List.mem_append.mp ha with q|q
  · have e := h.axes a (List.mem_append_left _ q)
    exact ⟨e.frame.valid,e.gauge⟩
  · rcases List.mem_cons.mp q with rfl|q
    · exact ⟨horizon_valid _,rfl⟩
    · have e := h.axes a (List.mem_append_right _ q)
      exact ⟨e.frame.valid,e.gauge⟩

theorem right_valid (d : Data) : d.right.toFrame.Valid :=
  (SameSide.right_axial (⟨0,0,0,0,[]⟩ : SameSide.Data ℝ)).valid

theorem all_valid (d : Data) (h : Signed d) : ∀ c∈d.corners,validCorner c := by
  apply Chain.prefix_valid _ _ _ (left_valid _)
  intro a ha
  rcases List.mem_append.mp ha with q|q
  · exact (valid_finite d h a q).1
  · have eq : a=d.right := by simpa using q
    exact eq ▸ right_valid d

theorem nodes_eq (d : Data) : d.corners.map Corner.atY=Chain.starts 0 d.finite++[d.Z] := by
  simp [Data.corners,Chain.junctions_nodes,Chain.starts_append,Chain.starts,Data.Z]

theorem nodes_sorted (d : Data) (h : Signed d) : (d.corners.map Corner.atY).Pairwise (·<·) := by
  rw [nodes_eq]
  exact Chain.increasing_nodes _ _ (positive_finite d h)

theorem nodes_distinct (d : Data) (h : Signed d) : (d.corners.map Corner.atY).Nodup :=
  (nodes_sorted d h).imp (fun lt => ne_of_lt lt)

theorem afterH_start (d : Data) : d.afterH=d.horizonUpper::d.lastPart := by
  cases eq : d.rightAxes <;> simp [Data.afterH,Data.horizonUpper,Data.rightNeighbor,Data.lastPart,eq,junctions]

theorem corners_horizon (d : Data) : d.corners=d.firstPart++d.horizonLower::d.afterH := by
  rw [Data.corners,Data.finite,List.append_assoc,Chain.junctions_append]
  simp [Data.firstPart,Data.A,Data.horizonLower,Data.leftNeighbor,Data.afterH,Data.B,junctions,
    Data.H,Data.h,SameSide.Data.horizon]

theorem adjacent_positive (d : Data) (h : Signed d) : 0<d.Dplus ∧ 0<d.Rminus := by
  have order : d.A<d.B := lt_add_of_pos_right _ h.horizon
  have l := h.upperAxis d.firstPart d.horizonLower d.afterH (corners_horizon d) order.ne
  have r := h.lowerAxis (d.firstPart++[d.horizonLower]) d.horizonUpper d.lastPart
    (by rw [corners_horizon,afterH_start,List.append_assoc];rfl) order.ne'
  exact ⟨mul_pos_of_neg_of_neg (by norm_num) l,mul_pos (by norm_num) r⟩

theorem native_sources (d : Data) (h : Signed d) (l : List K) (c : K) (r : List K)
    (cut : d.corners=l++c::r) :
    (poleFactors (l++r) c.atY)⁻¹ • numerator l (c::r) c.left c.atY =
      (2*leftResidue l c r) • poleSquare (nativeColumn c.left.upper) ∧
    (poleFactors (l++r) c.atY)⁻¹ • numerator (l++[c]) r c.right c.atY =
      (2*rightResidue l c r) • poleSquare (nativeColumn c.right.lower) := by
  have v := all_valid d h c (by simp [cut])
  have leftOk (k : K) (hk : k∈l) := all_valid d h k (cut ▸ List.mem_append_left _ hk)
  have withC : d.corners=(l++[c])++r := by simpa only [List.append_assoc,List.singleton_append] using cut
  have throughOk (k : K) (hk : k∈l++[c]) := all_valid d h k (withC ▸ List.mem_append_left _ hk)
  exact ⟨upper_residue _ _ _ v.1 (numerator_symmetric _ _ _ _ leftOk
    (by simpa only [←cut,Data.spectral] using h.symmetry)),lower_residue _ _ _ v.2
    (numerator_symmetric _ _ _ _ throughOk (by simpa only [←withC,Data.spectral] using h.symmetry))⟩

#print axioms native_sources
end
end VacuumBlackHoles.GeneralTransfer
