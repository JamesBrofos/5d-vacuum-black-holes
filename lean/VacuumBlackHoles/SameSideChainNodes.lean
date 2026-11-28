import VacuumBlackHoles.SameSideChainData
import VacuumBlackHoles.SameSideInterpolation

/-! The ordered physical nodes, their simple-pole denominators, and the
signed rank-one residues at every nonterminal pole of the raw exterior. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix Finset
open scoped Matrix

def Data.earlier (p : Data) : Finset ℝ := (p.before.map Corner.atY).toFinset
def Data.nodes (p : Data) : Finset ℝ := (p.corners.map Corner.atY).toFinset
def Data.den (p : Data) (z : ℝ) := ∏ x∈p.nodes.erase z,(z-x)
def Data.exteriorPole (p : Data) (z : ℝ) : M := (p.den z)⁻¹ • p.rightNum z

theorem nodes_nodup (p : Data) (h : Signed p) : (p.corners.map Corner.atY).Nodup :=
  (nodes_pairwise p h).imp (fun lt => ne_of_lt lt)

theorem before_nodes (p : Data) : p.before.map Corner.atY=starts 0 p.finite :=
  junctions_nodes _ _ _

theorem split_nodes (p : Data) : p.nodes=insert p.Z p.earlier := by
  ext x
  simp [Data.nodes,Data.earlier,Data.corners,Data.terminal]

theorem before_lt_terminal (p : Data) (h : Signed p) {x : ℝ} (hx : x∈p.earlier) : x<p.Z := by
  have pair := nodes_pairwise p h
  rw [nodes_eq] at pair
  have mem : x∈starts 0 p.finite := by simpa only [Data.earlier,List.mem_toFinset,before_nodes] using hx
  exact (List.pairwise_append.mp pair).2.2 _ mem _ (.head _)

theorem terminal_not_earlier (p : Data) (h : Signed p) : p.Z∉p.earlier :=
  fun hz => (lt_irrefl _) (before_lt_terminal p h hz)

theorem before_nodup (p : Data) (h : Signed p) : (p.before.map Corner.atY).Nodup := by
  have e := nodes_nodup p h
  rw [Data.corners,List.map_append] at e
  exact (List.nodup_append.mp e).1

theorem counts (p : Data) (h : Signed p) :
    p.earlier.card=p.inner.length+2 ∧ p.nodes.card=p.inner.length+3 := by
  have e : p.earlier.card=p.inner.length+2 := by
    rw [Data.earlier,List.toFinset_card_of_nodup (before_nodup p h),before_nodes,starts_length]
    simp [Data.finite,Data.axes]
  exact ⟨e,by rw [split_nodes,Finset.card_insert_of_notMem (terminal_not_earlier p h),e]⟩

theorem sum_nodes (p : Data) (h : Signed p) : (∑z∈p.nodes,z)=(starts 0 p.finite).sum+p.Z := by
  rw [Data.nodes,List.sum_toFinset (fun x : ℝ => x) (nodes_nodup p h),nodes_eq]
  simp

theorem earlier_zero (p : Data) : 0∈p.earlier := by
  simp [Data.earlier,before_nodes,Data.finite,starts]

theorem earlier_nonneg (p : Data) (h : Signed p) {x : ℝ} (hx : x∈p.earlier) : 0≤x := by
  apply nodes_lower _ _ (frames_positive p h) _ (List.mem_append_left [p.Z] _)
  simpa only [Data.earlier,List.mem_toFinset,before_nodes] using hx

theorem poleFactors_ne {xs : List K} {y : ℝ} (h : y∉xs.map Corner.atY) : poleFactors xs y≠0 := by
  induction xs with
  | nil => simp
  | cons c r ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    exact mul_ne_zero (sub_ne_zero.mpr h.1) (ih h.2)

theorem erase_decomposition (l r : List ℝ) (z : ℝ) (h : (l++z::r).Nodup) :
    ((l++z::r).toFinset.erase z)=(l++r).toFinset ∧ (l++r).Nodup := by
  obtain ⟨hl,hzr,cross⟩ := List.nodup_append.mp h
  obtain ⟨hrz,hr⟩ := List.nodup_cons.mp hzr
  have hlz : z∉l := fun hz => cross z hz z (.head _) rfl
  constructor
  · ext x
    by_cases e : x=z
    · subst x;simp [hlz,hrz]
    · simp [e]
  · exact List.nodup_append.mpr ⟨hl,hr,fun a ha b hb => cross a ha b (.tail _ hb)⟩

theorem denominator_split (p : Data) (h : Signed p) (l : List K) (c : K) (r : List K)
    (eq : p.corners=l++c::r) :
    p.den c.atY=poleFactors (l++r) c.atY ∧ c.atY∉(l++r).map Corner.atY := by
  have nd := nodes_nodup p h
  simp only [eq,List.map_append,List.map_cons] at nd
  obtain ⟨erase,nd'⟩ := erase_decomposition _ _ _ nd
  have split := List.nodup_append.mp nd
  have n1 : c.atY∉l.map Corner.atY := fun hc => split.2.2 _ hc _ (.head _) rfl
  have n2 : c.atY∉r.map Corner.atY := (List.nodup_cons.mp split.2.1).1
  constructor
  · simp only [Data.den,Data.nodes,eq,List.map_append,List.map_cons,erase,List.prod_toFinset _ nd']
    simp [poleFactors,List.map_map,Function.comp_def]
  · simpa only [List.map_append,List.mem_append,not_or] using And.intro n1 n2

theorem terminal_den (p : Data) (h : Signed p) :
    p.den p.Z=poleFactors p.before p.Z ∧ poleFactors p.before p.Z≠0 := by
  have e := denominator_split p h p.before p.terminal [] rfl
  simp only [List.append_nil] at e
  exact ⟨e.1,poleFactors_ne e.2⟩

theorem earlier_decomposition (p : Data) {z : ℝ} (hz : z∈p.earlier) :
    ∃ l c r,p.before=l++c::r ∧ c.atY=z := by
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  obtain ⟨l,r,e⟩ := List.append_of_mem hc
  exact ⟨l,c,r,e,eq⟩

theorem exterior_lower_square (p : Data) (h : Signed p) (l : List K) (c : K) (r : List K)
    (eq : p.before=l++c::r) :
    ∃ v : Fin 3 → ℝ, p.exteriorPole c.atY=(2*rightResidue l c (r++[p.terminal])) • poleSquare v := by
  let after := r++[p.terminal]
  have full : p.corners=l++c::after := by simp [Data.corners,eq,after]
  have full' : p.corners=(l++[c])++after := by simpa only [List.append_assoc,List.singleton_append] using full
  have den := denominator_split p h l c after full
  have no : c.atY∉after.map Corner.atY := fun hz => den.2 (by simp [hz])
  have cv := all_valid p h c (by simp [full])
  have cg := lower_gauge p h (c:=c) (by simp [eq])
  have validAfter (k : K) (hk : k∈after) := all_valid p h k (by simp [full,hk])
  have validBefore (k : K) (hk : k∈l++[c]) := all_valid p h k (full' ▸ List.mem_append_left _ hk)
  have sym := numerator_symmetric (l++[c]) after c.right c.atY validBefore
    (by simpa only [←full',Data.spectral] using h.symmetry)
  obtain ⟨v,hv⟩ := lower_right_square l c after p.right cv.2 cg validAfter (poleFactors_ne no) sym
  refine ⟨v,?_⟩
  change (p.den c.atY)⁻¹ • numerator p.corners [] p.right c.atY = _
  rw [full',hv,smul_smul,den.1]
  unfold rightResidue
  change _ = (2*(numerator (l++[c]) after c.right c.atY 2 2/(2*poleFactors (l++after) c.atY))) • _
  congr 1
  field_simp [poleFactors_ne den.2]

#print axioms exterior_lower_square
end
end VacuumBlackHoles.SameSide.Chain
