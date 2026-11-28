import VacuumBlackHoles.GeneralTransferInversePoles

/-! Original and inverse horizon matrices have opposite signed rank-one
residues at each exterior pole. The signs are read from the two adjacent
physical axial residues. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Filter
open scoped Matrix Topology

def hMatrix (d : Data) (y : ℝ) := mixed (d.firstPart++[d.horizonLower]) d.afterH d.H d.H y

def squareLimit (F : ℝ→M) (z k : ℝ) (v : V) := Tendsto (fun y => (y-z) • F y) (𝓝[≠] z) (𝓝 (k • poleSquare v))

theorem later_primary (d : Data) (h : Signed d) (l : List K) (c : K) (path r : List K)
    (b : R) (cut : d.corners=l++(c::path)++r) :
    let k := 2*rightResidue l c (path++r)
    squareLimit (mixed (l++c::path) r b b) c.atY k (toLater b c.right path c.atY *ᵥ nativeColumn c.right.lower) := by
  have own : d.corners=l++c::(path++r) := by simpa only [List.append_assoc,List.cons_append] using cut
  have eq : d.corners=(l++[c])++(path++r) := by simpa only [List.append_assoc,List.singleton_append] using own
  obtain ⟨_,nl,nn⟩ := node_parts d h l c _ own
  obtain ⟨np,nr⟩ := mul_ne_zero_iff.mp (poleFactors_append path r c.atY ▸ nn)
  obtain ⟨_,vp,_⟩ := valid_parts d h l (c::path) r cut
  have v := (vp c (.head _)).2
  have before (z : K) (hz : z∈l++[c]) := all_valid d h z (eq ▸ List.mem_append_left _ hz)
  have sy := numerator_symmetric (l++[c]) (path++r) c.right c.atY before (by simpa only [←eq,Data.spectral] using h.symmetry)
  have cols := lower_columns l c path [] r b b v
    (by rw [List.append_nil];intro k hk;exact vp k (.tail _ hk)) (by simpa using np)
    (by simpa only [List.append_nil] using sy)
  simp only [List.append_nil] at cols
  have lim := mixed_lower_pole l c path r b b nl np nr
  rw [cols] at lim
  rw [show ∀ u : V,Matrix.vecMulVec u u=poleSquare u from fun _ => rfl] at lim
  exact lim

theorem earlier_primary (d : Data) (h : Signed d) (l path : List K) (c : K) (r : List K)
    (a : R) (cut : d.corners=l++(path++[c])++r) :
    let k := 2*leftResidue (l++path) c r
    squareLimit (mixed l ((path++[c])++r) a a) c.atY k (toEarlier a c.left path c.atY *ᵥ nativeColumn c.left.upper) := by
  have own : d.corners=(l++path)++c::r := by simpa only [List.append_assoc,List.singleton_append] using cut
  obtain ⟨_,nn,nr⟩ := node_parts d h (l++path) c r own
  obtain ⟨nl,np⟩ := mul_ne_zero_iff.mp (poleFactors_append l path c.atY ▸ nn)
  obtain ⟨_,vp,_⟩ := valid_parts d h l (path++[c]) r cut
  have v := (vp c (by simp)).1
  have before (z : K) (hz : z∈l++path) := all_valid d h z (own ▸ List.mem_append_left _ hz)
  have sy := numerator_symmetric (l++path) (c::r) c.left c.atY before (by simpa only [←own,Data.spectral] using h.symmetry)
  have cols := upper_columns l [] path c r a a v
    (by simpa only [List.nil_append] using (fun k hk => vp k (List.mem_append_left _ hk)))
    (by simpa using np) (by simpa only [List.nil_append] using sy)
  simp only [List.nil_append] at cols
  have lim := mixed_upper_pole l path c r a a nl np nr
  rw [cols] at lim
  rw [show ∀ u : V,Matrix.vecMulVec u u=poleSquare u from fun _ => rfl] at lim
  simp only [List.append_assoc,List.singleton_append]
  exact lim

theorem before_horizon (d : Data) (h : Signed d) {c : K} (hc : c∈d.firstPart) : c.atY<d.A := by
  have e := nodes_sorted d h
  rw [corners_horizon,List.map_append,List.map_cons] at e
  exact (List.pairwise_append.mp e).2.2 _ (List.mem_map_of_mem hc) _ (.head _)

theorem after_horizon (d : Data) (h : Signed d) {c : K} (hc : c∈d.lastPart) : d.B<c.atY := by
  have e := nodes_sorted d h
  rw [corners_horizon,afterH_start,List.map_append,List.map_cons,List.map_cons] at e
  exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_append.mp e).2.1).2).1 _
    (List.mem_map_of_mem hc)

theorem horizon_left_sources (d : Data) (h : Signed d) {z : ℝ} (hz : z∈d.firstPart.map Corner.atY) :
    ∃ (k t : ℝ) (v w : V),0<k ∧ t<0 ∧ squareLimit (hMatrix d) z k v ∧
      squareLimit (fun y => (hMatrix d y)⁻¹) z t w := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
  obtain ⟨l,r,eq⟩ := List.append_of_mem hc
  let tail := r++[d.horizonLower]
  have cut : d.corners=l++(c::tail)++d.afterH := by simp [corners_horizon,eq,tail,List.append_assoc]
  have own : d.corners=l++c::(tail++d.afterH) := by simpa only [List.append_assoc,List.cons_append] using cut
  have ord := before_horizon d h hc
  have hAB : d.A<d.B := lt_add_of_pos_right _ h.horizon
  have sg := h.lowerAxis l c _ own ord.ne
  have sn := h.upperAxis l c _ own (ord.trans hAB).ne
  have primary := later_primary d h l c tail d.afterH d.H cut
  have dual := inverse_upper_pole d h l c tail d.afterH d.H (horizon_valid _) cut
  have pred : d.firstPart++[d.horizonLower]=l++c::tail := by simp [eq,tail]
  refine ⟨_,_,toLater d.H c.right tail c.atY *ᵥ nativeColumn c.right.lower,
    mixedInverse l d.afterH c.left d.H c.atY *ᵥ nativeColumn c.left.upper,
    mul_pos (by norm_num: (0:ℝ)<2) sg,mul_neg_of_pos_of_neg (by norm_num: (0:ℝ)<2) sn,?_,?_⟩
  · change squareLimit (mixed (d.firstPart++[d.horizonLower]) d.afterH d.H d.H) _ _ _
    rw [pred];exact primary
  · simpa only [hMatrix,pred,squareLimit] using dual

theorem horizon_right_sources (d : Data) (h : Signed d) {z : ℝ} (hz : z∈d.lastPart.map Corner.atY) :
    ∃ (k t : ℝ) (v w : V),k<0 ∧ 0<t ∧ squareLimit (hMatrix d) z k v ∧
      squareLimit (fun y => (hMatrix d y)⁻¹) z t w := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
  obtain ⟨l,r,eq⟩ := List.append_of_mem hc
  let before := d.firstPart++[d.horizonLower]
  let path := d.horizonUpper::l
  have suff : d.afterH=(path++[c])++r := by simp [path,afterH_start,eq,List.append_assoc]
  have cut : d.corners=before++(path++[c])++r := by
    calc
      d.corners=before++d.afterH := by simpa only [before,List.append_assoc,List.singleton_append] using corners_horizon d
      _=_ := by rw [suff,List.append_assoc before]
  have own : d.corners=(before++path)++c::r := by simpa only [List.append_assoc,List.singleton_append] using cut
  have ord := after_horizon d h hc
  have hAB : d.A<d.B := lt_add_of_pos_right _ h.horizon
  have sn := h.upperAxis _ c r own ord.ne'
  have sg := h.lowerAxis _ c r own (hAB.trans ord).ne'
  have primary := earlier_primary d h before path c r d.H cut
  have dual := inverse_lower_pole d h before path c r d.H (horizon_valid _) cut
  refine ⟨_,_,toEarlier d.H c.left path c.atY *ᵥ nativeColumn c.left.upper,
    (mixedInverse before r d.H c.right c.atY)ᵀ *ᵥ nativeColumn c.right.lower,
    mul_neg_of_pos_of_neg (by norm_num: (0:ℝ)<2) sn,mul_pos (by norm_num: (0:ℝ)<2) sg,?_,?_⟩
  · change squareLimit (mixed before d.afterH d.H d.H) _ _ _
    rw [suff];exact primary
  · simpa only [hMatrix,←suff,before,squareLimit] using dual

#print axioms horizon_left_sources
#print axioms horizon_right_sources
end
end VacuumBlackHoles.GeneralTransfer
