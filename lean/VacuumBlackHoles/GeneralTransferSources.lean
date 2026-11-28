import VacuumBlackHoles.GeneralTransferRegular
import VacuumBlackHoles.GeneralTransferPolynomial

/-! Source coefficients of the scalar original mixed entry at any global
node. Earlier and later pairs get their native endpoint columns, and a
node between the two rows has zero coefficient. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Finset Filter Polynomial
open scoped Topology Matrix

theorem node_parts (d : Data) (h : Signed d) (l : List K) (c : K) (r : List K)
    (cut : d.corners=l++c::r) :
    c.atY∈d.nodes ∧ poleFactors l c.atY≠0 ∧ poleFactors r c.atY≠0 := by
  have n := nodes_distinct d h
  rw [cut,List.map_append,List.map_cons] at n
  obtain ⟨_,right,cross⟩ := List.nodup_append.mp n
  obtain ⟨nr,_⟩ := List.nodup_cons.mp right
  exact ⟨by simp [Data.nodes,cut],Chain.poleFactors_ne (fun hz => cross _ hz _ (.head _) rfl),
    Chain.poleFactors_ne nr⟩

theorem pole_identification (d : Data) (h : Signed d) (l mid r : List K) (a b : R)
    (i j : Fin 3) (cut : d.corners=l++mid++r) (z : ℝ) (hz : z∈d.nodes) (v : M)
    (lim : Tendsto (fun y => (y-z) • mixed l r a b y) (𝓝[≠] z) (𝓝 v)) :
    nodeResidue d.nodes (fun y => (padded l mid r a b i j).eval y) z=v i j := by
  have first := ordinary_residue d.nodes (padded l mid r a b i j) hz
  have ev : Continuous (fun A : M => A i j) := (continuous_apply j).comp (continuous_apply i)
  apply tendsto_nhds_unique first
  apply (ev.continuousAt.tendsto.comp lim).congr'
  filter_upwards [eventually_away_poles d.nodes z] with y hy
  simp [outside_mixed d h l mid r a b i j cut hy]

theorem separated_source (d : Data) (h : Signed d) (l left : List K) (c : K) (right r : List K)
    (a b : R) (i j : Fin 3) (cut : d.corners=l++(left++c::right)++r) :
    nodeResidue d.nodes (fun y => (padded l (left++c::right) r a b i j).eval y) c.atY=0 := by
  have e : d.corners=(l++left)++c::(right++r) := by simpa only [List.append_assoc,List.cons_append] using cut
  obtain ⟨mem,nl,nr⟩ := node_parts d h _ c _ e
  rw [poleFactors_append] at nl nr
  exact pole_identification d h _ _ _ a b i j cut c.atY mem 0
    (mixed_regular_pole l r a b c.atY (mul_ne_zero_iff.mp nl).1 (mul_ne_zero_iff.mp nr).2)

theorem upper_source (d : Data) (h : Signed d) (l between near : List K) (c : K) (r : List K)
    (a b : R) (i j : Fin 3) (cut : d.corners=l++between++(near++c::r)) :
    let k := 2*leftResidue (l++(between++near)) c r
    let w := nativeColumn c.left.upper
    nodeResidue d.nodes (fun y => (padded l between (near++c::r) a b i j).eval y) c.atY=
      k*((toEarlier a c.left (between++near) c.atY *ᵥ w) i*(toEarlier b c.left near c.atY *ᵥ w) j) := by
  have native : d.corners=(l++(between++near))++c::r := by simpa only [List.append_assoc] using cut
  obtain ⟨hz,nl,nr⟩ := node_parts d h _ c _ native
  rw [poleFactors_append] at nl
  obtain ⟨n1,paths⟩ := mul_ne_zero_iff.mp nl
  have n2 := (mul_ne_zero_iff.mp (poleFactors_append between near c.atY ▸ paths)).2
  have ok (k : K) (hk : k∈l++(between++near)) := all_valid d h k (native ▸ List.mem_append_left _ hk)
  have frame := all_valid d h c (by simp [native])
  have sy := numerator_symmetric (l++(between++near)) (c::r) c.left c.atY ok
    (by simpa only [←native,Data.spectral] using h.symmetry)
  have col := upper_columns l between near c r a b frame.1 (fun k hk => ok k (List.mem_append_right _ hk)) paths sy
  have e := pole_identification d h l between (near++c::r) a b i j cut c.atY hz _
    (mixed_upper_pole l near c r a b n1 n2 nr)
  rw [e,col];rfl

theorem lower_source (d : Data) (h : Signed d) (l : List K) (c : K) (near between r : List K)
    (a b : R) (i j : Fin 3) (cut : d.corners=(l++c::near)++between++r) :
    let k := 2*rightResidue l c ((near++between)++r)
    let w := nativeColumn c.right.lower
    nodeResidue d.nodes (fun y => (padded (l++c::near) between r a b i j).eval y) c.atY=
      k*((toLater a c.right near c.atY *ᵥ w) i*(toLater b c.right (near++between) c.atY *ᵥ w) j) := by
  have native : d.corners=l++c::((near++between)++r) := by simpa only [List.append_assoc,List.cons_append] using cut
  have all : d.corners=(l++[c])++((near++between)++r) := by simpa only [List.append_assoc,List.singleton_append] using native
  obtain ⟨hz,nl,nr⟩ := node_parts d h l c _ native
  rw [poleFactors_append] at nr
  obtain ⟨paths,n2⟩ := mul_ne_zero_iff.mp nr
  have n1 := (mul_ne_zero_iff.mp (poleFactors_append near between c.atY ▸ paths)).1
  have ok (k : K) (hk : k∈l++[c]) := all_valid d h k (all ▸ List.mem_append_left _ hk)
  have good (k : K) (hk : k∈near++between) := all_valid d h k (all ▸
    List.mem_append_right _ (List.mem_append_left _ hk))
  have frame := all_valid d h c (by simp [native])
  have sy := numerator_symmetric (l++[c]) ((near++between)++r) c.right c.atY ok
    (by simpa only [←all,Data.spectral] using h.symmetry)
  have col := lower_columns l c near between r a b frame.2 good paths sy
  have e := pole_identification d h (l++c::near) between r a b i j cut c.atY hz _
    (mixed_lower_pole l c near r a b nl n1 n2)
  rw [e,col];rfl

#print axioms separated_source
#print axioms upper_source
#print axioms lower_source
end
end VacuumBlackHoles.GeneralTransfer
