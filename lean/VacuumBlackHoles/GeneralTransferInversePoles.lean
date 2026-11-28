import VacuumBlackHoles.GeneralTransferDual
import VacuumBlackHoles.GeneralTransferSources

/-! The inverse on the horizon side at any far ordinary pole has the
native sign of the opposite incident axis. The regular mixed inverse gives
the actual real rank-one column. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Filter
open scoped Topology Matrix

theorem outside_parts (d : Data) (l p r : List K) (cut : d.corners=l++p++r)
    {y : ℝ} (hy : y∉d.nodes) : poleFactors l y≠0 ∧ poleFactors p y≠0 ∧ poleFactors r y≠0 := by
  have nz : poleFactors d.corners y≠0 := Chain.poleFactors_ne (by simpa only [Data.nodes,List.mem_toFinset] using hy)
  rw [cut,poleFactors_append,poleFactors_append,mul_ne_zero_iff,mul_ne_zero_iff] at nz
  exact ⟨nz.1.1,nz.1.2,nz.2⟩

theorem valid_parts (d : Data) (h : Signed d) (l p r : List K) (cut : d.corners=l++p++r) :
    (∀ k∈l,validCorner k) ∧ (∀ k∈p,validCorner k) ∧ (∀ k∈r,validCorner k) := by
  have ok := all_valid d h
  rw [cut] at ok
  exact ⟨fun k hk => ok k (by simp [hk]),fun k hk => ok k (by simp [hk]),fun k hk => ok k (by simp [hk])⟩

theorem move_residue (f g S : ℝ → M) (z k : ℝ) (v : V) (hs : ContinuousAt S z)
    (original : Tendsto (fun y => (y-z) • g y) (𝓝[≠] z) (𝓝 (k • poleSquare v)))
    (near : ∀ᶠ y in 𝓝[≠] z,f y=paired (S y) (S y) (g y)ᵀ) :
    Tendsto (fun y => (y-z) • f y) (𝓝[≠] z) (𝓝 (k • poleSquare (S z *ᵥ v))) := by
  have tr : Continuous (fun A : M => Aᵀ) := continuous_id.matrix_transpose
  have cont := hs.continuousWithinAt.tendsto (s:={z}ᶜ)
  have lim := (cont.mul (tr.continuousAt.tendsto.comp original)).mul (tr.continuousAt.tendsto.comp cont)
  have ps : (poleSquare v)ᵀ=poleSquare v := by ext i j;exact mul_comm _ _
  have dest : S z*(k • poleSquare v)ᵀ*(S z)ᵀ=k • poleSquare (S z *ᵥ v) := by
    rw [Matrix.transpose_smul,ps,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (fun A : M => k • A) (paired_square (S z) (S z) v)
  rw [←dest]
  apply lim.congr'
  filter_upwards [near] with y eq
  simp [paired,eq]

theorem inverse_upper_pole (d : Data) (h : Signed d) (l : List K) (c : K) (path r : List K)
    (b : R) (vb : b.toFrame.Valid) (cut : d.corners=l++(c::path)++r) :
    let J := mixedInverse l r c.left b c.atY
    let k := 2*leftResidue l c (path++r)
    Tendsto (fun y => (y-c.atY) • (mixed (l++c::path) r b b y)⁻¹) (𝓝[≠] c.atY)
      (𝓝 (k • poleSquare (J *ᵥ nativeColumn c.left.upper))) := by
  have own : d.corners=l++c::(path++r) := by simpa only [List.append_assoc,List.cons_append] using cut
  obtain ⟨_,nl,rr⟩ := node_parts d h l c (path++r) own
  obtain ⟨_,nr⟩ := mul_ne_zero_iff.mp (poleFactors_append path r c.atY ▸ rr)
  obtain ⟨vl,vp,vr⟩ := valid_parts d h l (c::path) r cut
  have frame := (vp c (.head _)).1
  have sy := numerator_symmetric l (c::(path++r)) c.left c.atY vl
    (by simpa only [←own,Data.spectral] using h.symmetry)
  have primary := mixed_upper_pole l [] c (path++r) c.left c.left nl (by simp) rr
  rw [upper_native_mixed,upper_residue _ _ _ frame sy] at primary
  apply move_residue _ (mixed l (c::(path++r)) c.left c.left) (mixedInverse l r c.left b)
    _ _ _ (mixed_inverse_cont _ _ _ _ _ nl nr) primary
  filter_upwards [eventually_away_poles d.nodes c.atY] with y hy
  obtain ⟨a,bb,cc⟩ := outside_parts d l (c::path) r cut hy
  exact inverse_from_left l (c::path) r c.left b y frame vb vl vp vr a bb cc

theorem inverse_lower_pole (d : Data) (h : Signed d) (l path : List K) (c : K) (r : List K)
    (a : R) (va : a.toFrame.Valid) (cut : d.corners=l++(path++[c])++r) :
    let J := (mixedInverse l r a c.right c.atY)ᵀ
    let k := 2*rightResidue (l++path) c r
    Tendsto (fun y => (y-c.atY) • (mixed l ((path++[c])++r) a a y)⁻¹) (𝓝[≠] c.atY)
      (𝓝 (k • poleSquare (J *ᵥ nativeColumn c.right.lower))) := by
  have own : d.corners=(l++path)++c::r := by simpa only [List.append_assoc,List.singleton_append] using cut
  obtain ⟨_,ll,nr⟩ := node_parts d h (l++path) c r own
  obtain ⟨nl,_⟩ := mul_ne_zero_iff.mp (poleFactors_append l path c.atY ▸ ll)
  obtain ⟨vl,vp,vr⟩ := valid_parts d h l (path++[c]) r cut
  have frame := (vp c (by simp)).2
  have src : d.corners=((l++path)++[c])++r := by simpa only [List.append_assoc,List.singleton_append] using own
  have vp' (k : K) (hk : k∈(l++path)++[c]) := all_valid d h k (src ▸ List.mem_append_left _ hk)
  have sy := numerator_symmetric ((l++path)++[c]) r c.right c.atY vp'
    (by simpa only [←src,Data.spectral] using h.symmetry)
  have primary := mixed_lower_pole (l++path) c [] r c.right c.right ll (by simp) nr
  rw [lower_native_mixed,lower_residue _ _ _ frame sy] at primary
  have tr : Continuous (fun A : M => Aᵀ) := continuous_id.matrix_transpose
  apply move_residue _ (mixed ((l++path)++[c]) r c.right c.right) (fun y => (mixedInverse l r a c.right y)ᵀ)
    _ _ _ (tr.continuousAt.comp (mixed_inverse_cont _ _ _ _ _ nl nr)) primary
  filter_upwards [eventually_away_poles d.nodes c.atY] with y hy
  obtain ⟨aa,bb,cc⟩ := outside_parts d l (path++[c]) r cut hy
  simpa only [List.append_assoc] using inverse_from_right l (path++[c]) r a c.right y va frame vl vp vr aa bb cc

#print axioms inverse_upper_pole
#print axioms inverse_lower_pole
end
end VacuumBlackHoles.GeneralTransfer
