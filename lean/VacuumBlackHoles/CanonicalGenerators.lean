import VacuumBlackHoles.RingAxialOrientationData

/-! Sign conventions for primitive rods in a fixed angular basis. -/
namespace VacuumBlackHoles
open GeneralTransfer
namespace PublishedGeometry
namespace PrimitiveAxis

/-- The first nonzero coordinate is positive. -/
def Positive (v : PrimitiveAxis) : Prop :=
  0 < v.first ∨ v.first = 0 ∧ 0 < v.second

def canonical (v : PrimitiveAxis) : PrimitiveAxis :=
  if v.first < 0 ∨ v.first = 0 ∧ v.second < 0 then AxialOrientation.negPrimitive v else v

theorem nonzero (v : PrimitiveAxis) : v.first ≠ 0 ∨ v.second ≠ 0 := by
  by_contra! h
  have hp := v.primitive
  simp [h.1, h.2] at hp

theorem canonical_positive (v : PrimitiveAxis) : v.canonical.Positive := by
  have := v.nonzero
  unfold canonical
  split <;> simp only [Positive, AxialOrientation.negPrimitive] <;> omega

theorem canonical_of_positive {v : PrimitiveAxis} (h : v.Positive) : v.canonical = v := by
  unfold Positive at h
  simp [canonical, show ¬(v.first < 0 ∨ v.first = 0 ∧ v.second < 0) by omega]

@[simp] theorem canonical_twice (v : PrimitiveAxis) : v.canonical.canonical = v.canonical :=
  canonical_of_positive v.canonical_positive

theorem neg_neg (v : PrimitiveAxis) :
    AxialOrientation.negPrimitive (AxialOrientation.negPrimitive v) = v := by
  cases v
  simp [AxialOrientation.negPrimitive]

@[simp] theorem canonical_neg (v : PrimitiveAxis) :
    (AxialOrientation.negPrimitive v).canonical = v.canonical := by
  have nz := v.nonzero
  unfold canonical
  split <;> split <;> first | rfl | exact neg_neg v | simp only [AxialOrientation.negPrimitive] at *; omega

/-- Equality of representatives is precisely equality up to sign. -/
theorem canonical_eq_iff (u v : PrimitiveAxis) :
    u.canonical = v.canonical ↔ u = v ∨ u = AxialOrientation.negPrimitive v := by
  constructor
  · intro h
    unfold canonical at h
    split at h <;> split at h
    · exact Or.inl (by simpa only [neg_neg] using congrArg AxialOrientation.negPrimitive h)
    · exact Or.inr (by simpa only [neg_neg] using congrArg AxialOrientation.negPrimitive h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (rfl | rfl)
    · rfl
    · exact canonical_neg _

theorem det_canonical (u v : PrimitiveAxis) :
    (u.canonical.determinant v.canonical).natAbs = (u.determinant v).natAbs := by
  have l (a b : PrimitiveAxis) : (AxialOrientation.negPrimitive a).determinant b = -a.determinant b := by
    simp [AxialOrientation.negPrimitive, determinant]
    ring
  have r (a b : PrimitiveAxis) : a.determinant (AxialOrientation.negPrimitive b) = -a.determinant b := by
    simp [AxialOrientation.negPrimitive, determinant]
    ring
  simp only [canonical]
  split <;> split <;> simp [l,r]

theorem mixed_control :
    ((⟨1,1,by decide⟩ : PrimitiveAxis).canonical.determinant
      (⟨1,-1,by decide⟩ : PrimitiveAxis).canonical).natAbs = 2 := by decide

end PrimitiveAxis

/-- The metric determines the same angular kernel for either orientation of a rod. -/
theorem axisKernel_canonical (g : M) (v : PrimitiveAxis) : AxisKernel g v.canonical ↔ AxisKernel g v := by
  have neg : (AxialOrientation.negPrimitive v).vector = -v.vector := by
    funext i
    fin_cases i <;> simp [AxialOrientation.negPrimitive,PrimitiveAxis.vector]
  have line (w : General.Vec) : (∃ t : ℝ, w = t • (-v.vector)) ↔ ∃ t : ℝ, w = t • v.vector := by
    constructor <;> rintro ⟨t,rfl⟩ <;> exact ⟨-t, by simp⟩
  unfold PrimitiveAxis.canonical
  split
  · simp only [AxisKernel,neg,line]
  · rfl

end PublishedGeometry

namespace GeneralTransfer.GeneratorNormalization
noncomputable section
open SameSide PublishedGeometry Matrix
open scoped Matrix

/-- The real coordinate test agrees with the integral convention on lattice rods. -/
abbrev Negative (v : General.Vec) : Prop := v 0 < 0 ∨ v 0 = 0 ∧ v 1 < 0

def vector (v : General.Vec) : General.Vec := if Negative v then -v else v

theorem vector_primitive (v : PrimitiveAxis) : vector v.vector = v.canonical.vector := by
  have test : Negative v.vector ↔ v.first < 0 ∨ v.first = 0 ∧ v.second < 0 := by
    simp [Negative, PrimitiveAxis.vector]
  by_cases h : Negative v.vector
  · simp only [vector, ite_eq_left h, PrimitiveAxis.canonical, ite_eq_left (test.mp h)]
    funext i
    fin_cases i <;> simp [AxialOrientation.negPrimitive, PrimitiveAxis.vector]
  · simp [vector, h, PrimitiveAxis.canonical, mt test.mpr h]

/-- Choose the sign independently on each finite native axis. The horizon and exterior
rods are fixed by `AxialOrientation.changeRod` for either value of the test. -/
def rod (a : R) : R := if Negative (direction a) then AxialOrientation.changeRod a else a

private theorem choice (a : R) : rod a = a ∨ rod a = AxialOrientation.flip a := by
  unfold rod AxialOrientation.changeRod
  split
  · split <;> simp
  · exact Or.inl rfl

theorem direction_flip (a : R) : direction (AxialOrientation.flip a) = -direction a := by
  funext i
  fin_cases i <;> simp [direction, AxialOrientation.flip_row]

theorem normal_direction (a : R) (h : Chain.NormalAxis a) : direction (rod a) = vector (direction a) := by
  by_cases neg : Negative (direction a)
  · simp [rod, vector, neg, AxialOrientation.normal_change a h, direction_flip]
  · simp [rod, vector, neg]

private theorem flip_twice (a : R) : AxialOrientation.flip (AxialOrientation.flip a) = a := by
  cases a with
  | mk frame len lo hi =>
    cases frame
    simp [AxialOrientation.flip, Matrix.mul_assoc, ← Matrix.mul_assoc AxialOrientation.flipMatrix
      AxialOrientation.flipMatrix, AxialOrientation.flip_involutive]

private theorem normal_iff (a : R) : Chain.NormalAxis (rod a) ↔ Chain.NormalAxis a := by
  rcases choice a with e | e
  · rw [e]
  · rw [e]
    exact ⟨fun h => flip_twice a ▸ AxialOrientation.flip_normal _ h, AxialOrientation.flip_normal a⟩

theorem length_rod (a : R) : (rod a).length = a.length := by
  rcases choice a with e | e <;> simp only [e,AxialOrientation.flip]

def data (d : Data) : Data := {d with leftAxes := d.leftAxes.map rod, rightAxes := d.rightAxes.map rod}

def node (c : K) : K := ⟨c.atY, rod c.left, rod c.right⟩

private theorem node_at (c : K) : (node c).atY = c.atY := rfl

private theorem blocks (a : R) (y : ℝ) :
    (rod a).block (rod a).lower y = a.block a.lower y ∧
    (rod a).block (rod a).upper y = a.block a.upper y ∧
    (rod a).adj (rod a).lower y = a.adj a.lower y ∧
    (rod a).adj (rod a).upper y = a.adj a.upper y := by
  unfold rod
  split
  · exact AxialOrientation.changed_blocks _ _
  · exact ⟨rfl,rfl,rfl,rfl⟩

private theorem products (ks : List K) (y : ℝ) :
    forwardProduct (ks.map node) y = forwardProduct ks y ∧
    backwardProduct (ks.map node) y = backwardProduct ks y := by
  induction ks with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    have ef : (node k).forward y = k.forward y := by
      simp only [Corner.forward,node]
      rw [(blocks _ _).2.2.2,(blocks _ _).1]
    have eb : (node k).backward y = k.backward y := by
      simp only [Corner.backward,node]
      rw [(blocks _ _).2.2.1,(blocks _ _).2.1]
    simp [forward_cons,backward_cons,ef,eb,ih.1,ih.2]

private theorem junction_map (y : ℝ) (a : R) (xs : List R) :
    junctions y (rod a) (xs.map rod) = (junctions y a xs).map node := by
  induction xs generalizing y a with
  | nil => rfl
  | cons b xs ih => simp [junctions,length_rod,ih,node]

private theorem diagonal (l r : List K) (a : R) (y : ℝ) :
    numerator (l.map node) (r.map node) (rod a) y 2 2 = numerator l r a y 2 2 := by
  unfold numerator
  rw [(products l y).2,(products r y).1]
  rcases choice a with e | e
  · rw [e]
  · rw [e]
    open AxialOrientation in
    change -(((flipMatrix*a.inv)*_*_*_*(flipMatrix*a.inv)ᵀ) 2 2) = _
    simp only [Matrix.transpose_mul, show AxialOrientation.flipMatrixᵀ = AxialOrientation.flipMatrix
      from Matrix.diagonal_transpose _]
    open AxialOrientation in
    have regroup : (flipMatrix*a.inv)*backwardProduct l y*infinityForm*(forwardProduct r y)ᵀ*
        (a.invᵀ*flipMatrix) = flipMatrix*(a.inv*backwardProduct l y*infinityForm*
        (forwardProduct r y)ᵀ*a.invᵀ)*flipMatrix := by noncomm_ring
    rw [regroup]
    simp [AxialOrientation.flipMatrix,AxialOrientation.signs,Matrix.diagonal_mul,Matrix.mul_diagonal]

private theorem residues (l : List K) (c : K) (r : List K) :
    leftResidue (l.map node) (node c) (r.map node) = leftResidue l c r ∧
    rightResidue (l.map node) (node c) (r.map node) = rightResidue l c r := by
  have den : poleFactors (l.map node ++ r.map node) c.atY = poleFactors (l++r) c.atY := by
    simp [poleFactors, List.map_map, Function.comp_def, node]
  constructor
  · change numerator _ _ _ c.atY 2 2 / (2*poleFactors _ c.atY) = _
    rw [den,show node c :: r.map node = (c::r).map node from rfl]
    exact congrArg (fun v : ℝ => v/(2*poleFactors (l++r) c.atY)) (diagonal l (c::r) c.left _)
  · change numerator _ _ _ c.atY 2 2 / (2*poleFactors _ c.atY) = _
    rw [den,show l.map node ++ [node c] = (l++[c]).map node by simp]
    exact congrArg (fun v : ℝ => v/(2*poleFactors (l++r) c.atY)) (diagonal (l++[c]) r c.right _)

private theorem horizon_fixed (d : Data) : rod d.H = d.H := by
  simp [rod, AxialOrientation.horizon_fixed]

private theorem exterior_fixed (d : Data) : rod d.L = d.L ∧ rod d.right = d.right := by
  simp [rod, (AxialOrientation.exterior_fixed d).1, (AxialOrientation.exterior_fixed d).2]

private theorem finite_eq (d : Data) : (data d).finite = d.finite.map rod := by
  change (d.leftAxes.map rod ++ d.H :: d.rightAxes.map rod) = (d.leftAxes ++ d.H :: d.rightAxes).map rod
  simp [horizon_fixed]

private theorem total_eq (d : Data) : (data d).totalJump = d.totalJump := by
  have law (a : R) : forwardJump (rod a) = forwardJump a := by
    rcases choice a with e | e <;> simp [e,AxialOrientation.flip_jump]
  simp only [Data.totalJump, finite_eq, List.map_map]
  congr 2
  funext a
  exact law a

private theorem ends_eq (d : Data) : (data d).L = d.L ∧ (data d).right = d.right := by
  simp [Data.L,Data.right,total_eq]

private theorem lastY_eq (y : ℝ) (ls : List R) : Chain.lastY y (ls.map rod) = Chain.lastY y ls := by
  induction ls generalizing y with
  | nil => rfl
  | cons a ls ih => simp [Chain.lastY,length_rod,ih]

private theorem lastRod_eq (a : R) (rs : List R) :
    Chain.lastRod (rod a) (rs.map rod) = rod (Chain.lastRod a rs) := by
  induction rs generalizing a with
  | nil => rfl
  | cons a rs ih => simp [Chain.lastRod,ih]

private theorem coords (d : Data) : (data d).A = d.A ∧ (data d).B = d.B := by
  have a : (data d).A = d.A := lastY_eq 0 d.leftAxes
  exact ⟨a,by rw [Data.B,Data.B,a]; rfl⟩

private theorem neighbors (d : Data) :
    (data d).leftNeighbor = rod d.leftNeighbor ∧ (data d).rightNeighbor = rod d.rightNeighbor := by
  have ⟨l,r⟩ := ends_eq d
  have ⟨gl,gr⟩ := exterior_fixed d
  constructor
  · unfold Data.leftNeighbor
    rw [l]
    simpa only [data,gl] using lastRod_eq d.L d.leftAxes
  · unfold Data.rightNeighbor
    rw [r]
    change (d.rightAxes.map rod).head?.getD d.right = _
    cases d.rightAxes <;> simp [gr]

private theorem corner_groups (d : Data) :
    (data d).corners = d.corners.map node ∧
    (data d).firstPart = d.firstPart.map node ∧
    (data d).horizonLower = node d.horizonLower ∧
    (data d).horizonUpper = node d.horizonUpper ∧
    (data d).afterH = d.afterH.map node ∧
    (data d).lastPart = d.lastPart.map node := by
  have ⟨l,r⟩ := ends_eq d
  have ⟨gl,gr⟩ := exterior_fixed d
  have ⟨aa,bb⟩ := coords d
  have H : (data d).H = rod d.H := (horizon_fixed d).symm
  have ⟨le,ri⟩ := neighbors d
  have raw : (data d).afterH = d.afterH.map node := by
    unfold Data.afterH
    rw [bb,H,r]
    simpa only [data,List.map_append,List.map_cons,List.map_nil,gr] using junction_map d.B d.H (d.rightAxes++[d.right])
  refine ⟨?_,?_,?_,?_,raw,?_⟩
  · unfold Data.corners
    rw [l,finite_eq,r]
    simpa only [List.map_append,List.map_cons,List.map_nil,gl,gr] using junction_map 0 d.L (d.finite++[d.right])
  · unfold Data.firstPart
    rw [l]
    simpa only [data,gl] using junction_map 0 d.L d.leftAxes
  · simp only [Data.horizonLower,node,aa,le,H]
  · simp only [Data.horizonUpper,node,bb,H,ri]
  · unfold Data.lastPart
    rw [raw]
    cases d.afterH <;> rfl

private theorem recover {α β : Type*} (f : α → β) (xs : List α) (l : List β) (n : β) (r : List β)
    (eq : xs.map f = l ++ n :: r) :
    ∃ ll c rr, xs = ll ++ c :: rr ∧ l = ll.map f ∧ n = f c ∧ r = rr.map f := by
  induction l generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at eq
    | cons c xs =>
      have ⟨en,er⟩ := List.cons.inj eq
      exact ⟨[],c,xs,rfl,rfl,en.symm,er.symm⟩
  | cons k l ih =>
    cases xs with
    | nil => simp at eq
    | cons b xs =>
      have ⟨ek,eq⟩ := List.cons.inj eq
      obtain ⟨ll,c,rr,orig,el,en,er⟩ := ih xs eq
      exact ⟨b::ll,c,rr,by simp [orig],by simp [el,ek],en,er⟩

private theorem cuts (d : Data) (P : List K → K → List K → Prop) (P' : List K → K → List K → Prop)
    (law : ∀ l c r, P' (l.map node) (node c) (r.map node) ↔ P l c r) :
    (∀ l c r, (data d).corners = l ++ c :: r → P' l c r) ↔
      (∀ l c r, d.corners = l ++ c :: r → P l c r) := by
  have e := (corner_groups d).1
  constructor
  · intro h l c r cut
    exact (law _ _ _).mp (h _ _ _ (by simp [e,cut]))
  · intro h l c r cut
    obtain ⟨ll,b,rr,orig,rfl,rfl,rfl⟩ := recover node _ _ _ _ (e.symm.trans cut)
    exact (law _ _ _).mpr (h _ _ _ orig)

theorem signed_iff (d : Data) : Signed (data d) ↔ Signed d := by
  obtain ⟨corn,first,lower,upper,after,last⟩ := corner_groups d
  have pre : (data d).firstPart ++ [(data d).horizonLower] = (d.firstPart ++ [d.horizonLower]).map node := by
    simp [first,lower]
  have hlower : (data d).Hminus = d.Hminus := by
    unfold Data.Hminus
    rw [first,lower,after,(residues _ _ _).2]
  have hupper : (data d).Hplus = d.Hplus := by
    unfold Data.Hplus
    rw [pre,upper,last,(residues _ _ _).1]
  have axes : (data d).axes = d.axes.map rod := by simp [data,Data.axes]
  have ax : (∀ a ∈ (data d).axes, Chain.NormalAxis a) ↔ (∀ a ∈ d.axes, Chain.NormalAxis a) := by
    simp [axes,normal_iff]
  have sym (y : ℝ) : (data d).spectral y = d.spectral y := by
    simp only [Data.spectral,corn,(products _ _).1]
  have hi := cuts d (fun l c r => c.atY ≠ d.B → leftResidue l c r < 0)
    (fun l c r => c.atY ≠ (data d).B → leftResidue l c r < 0)
    (fun l c r => by simp [(coords d).2,(residues l c r).1,node_at])
  have lo := cuts d (fun l c r => c.atY ≠ d.A → 0 < rightResidue l c r)
    (fun l c r => c.atY ≠ (data d).A → 0 < rightResidue l c r)
    (fun l c r => by simp [(coords d).1,(residues l c r).2,node_at])
  constructor
  · intro h
    exact ⟨h.horizon,ax.mp h.axes,fun y => sym y ▸ h.symmetry y,hupper ▸ h.upperH,
      hlower ▸ h.lowerH,hi.mp h.upperAxis,lo.mp h.lowerAxis⟩
  · intro h
    exact ⟨h.horizon,ax.mpr h.axes,fun y => (sym y).symm ▸ h.symmetry y,hupper.symm ▸ h.upperH,
      hlower.symm ▸ h.lowerH,hi.mpr h.upperAxis,lo.mpr h.lowerAxis⟩

theorem balanced_iff (d : Data) : (data d).Balanced ↔ d.Balanced := by
  apply cuts
  intro l c r
  simp [node_at,(coords d).1,(coords d).2,(residues l c r).1,(residues l c r).2]

theorem index (d : Data) : (data d).index = d.index := by
  unfold Data.index
  rw [(neighbors d).1,(neighbors d).2]
  have wl (u v : General.Vec) : General.wedge (-u) v = -General.wedge u v := by
    simp [General.wedge]; ring
  have wr (u v : General.Vec) : General.wedge u (-v) = -General.wedge u v := by
    simp [General.wedge]; ring
  rcases choice d.leftNeighbor with l | l <;> rcases choice d.rightNeighbor with r | r <;>
    simp [l,r,direction_flip,wl,wr]

theorem intervals (d : Data) :
    (data d).leftAxes.map Rod.length = d.leftAxes.map Rod.length ∧ (data d).h = d.h ∧
    (data d).rightAxes.map Rod.length = d.rightAxes.map Rod.length ∧
    ((data d).j1, (data d).j2, (data d).w1, (data d).w2) = (d.j1,d.j2,d.w1,d.w2) := by
  simp [data,List.map_map,Function.comp_def,length_rod,Data.h,Data.charges]

private def SameLine (u v : General.Vec) : Prop := v = u ∨ v = -u

private theorem sameLine_symm {u v : General.Vec} (h : SameLine u v) : SameLine v u := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm

private theorem sign_lists (xs : List R) :
    List.Forall₂ SameLine (xs.map direction) ((xs.map rod).map direction) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    apply List.Forall₂.cons _ ih
    rcases choice a with e | e
    · exact Or.inl (congrArg direction e)
    · exact Or.inr ((congrArg direction e).trans (direction_flip a))

private theorem lift_labels {xs ys : List General.Vec} (h : List.Forall₂ SameLine xs ys)
    (labels : List PrimitiveAxis) (read : xs = labels.map PrimitiveAxis.vector) :
    ∃ labels' : List PrimitiveAxis, ys = labels'.map PrimitiveAxis.vector ∧
      labels'.map PrimitiveAxis.canonical = labels.map PrimitiveAxis.canonical := by
  induction h generalizing labels with
  | nil =>
    have e : labels = [] := by simpa using read.symm
    exact ⟨[],rfl,by simp [e]⟩
  | @cons a b xs ys ab _ ih =>
    cases labels with
    | nil => simp at read
    | cons v vs =>
      obtain ⟨av,tail⟩ := List.cons.inj read
      obtain ⟨ws,r,can⟩ := ih vs tail
      rcases ab with ba | ba
      · exact ⟨v::ws,by simp [ba,av,r],by simp [can]⟩
      · have neg : (AxialOrientation.negPrimitive v).vector = -v.vector := by
          funext i
          fin_cases i <;> simp [AxialOrientation.negPrimitive,PrimitiveAxis.vector]
        exact ⟨AxialOrientation.negPrimitive v :: ws,by simp [ba,av,r,neg],by simp [can]⟩

private theorem chain_canonical (xs : List PrimitiveAxis) :
    (xs.map PrimitiveAxis.canonical).IsChain (fun a b => (a.determinant b).natAbs = 1) ↔
      xs.IsChain (fun a b => (a.determinant b).natAbs = 1) := by
  simp [List.isChain_map,PrimitiveAxis.det_canonical]

private theorem lattice_of_lines {d e : Data}
    (left : List.Forall₂ SameLine (d.leftAxes.map direction) (e.leftAxes.map direction))
    (right : List.Forall₂ SameLine (d.rightAxes.map direction) (e.rightAxes.map direction))
    (lattice : AdmissibleLattice d) : AdmissibleLattice e := by
  obtain ⟨ls,rs,le,ri,lc,rc⟩ := lattice
  obtain ⟨ls',le',sameL⟩ := lift_labels left ls le
  obtain ⟨rs',ri',sameR⟩ := lift_labels right rs ri
  refine ⟨ls',rs',le',ri', (chain_canonical _).mp ?_, (chain_canonical _).mp ?_⟩
  · simpa only [List.map_cons,sameL] using (chain_canonical _).mpr lc
  · simpa only [List.map_append,sameR] using (chain_canonical _).mpr rc

theorem lattice_iff (d : Data) : AdmissibleLattice (data d) ↔ AdmissibleLattice d := by
  have l := sign_lists d.leftAxes
  have r := sign_lists d.rightAxes
  exact ⟨lattice_of_lines (l.flip.imp (fun _ _ h => sameLine_symm h))
      (r.flip.imp (fun _ _ h => sameLine_symm h)), lattice_of_lines l r⟩

/-- Every normalized finite native direction is the positive primitive generator of
the same integral circle. This conclusion holds on arbitrary length lists. -/
theorem canonical_axes (d : Data) (signed : Signed d) (lattice : AdmissibleLattice d) :
    ∀ a ∈ (data d).axes, ∃ v : PrimitiveAxis, v.Positive ∧ direction a = v.vector := by
  obtain ⟨ls,rs,le,ri,_,_⟩ := lattice
  have labels : d.axes.map direction = (ls ++ rs).map PrimitiveAxis.vector := by
    simp [Data.axes,le,ri]
  have axes : (data d).axes = d.axes.map rod := by simp [data,Data.axes]
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (axes ▸ ha)
  have hv : direction b ∈ (ls ++ rs).map PrimitiveAxis.vector := labels ▸ List.mem_map_of_mem hb
  obtain ⟨v,_,e⟩ := List.mem_map.mp hv
  exact ⟨v.canonical,v.canonical_positive,by rw [normal_direction b (signed.axes b hb),← e,vector_primitive]⟩

/-- Once each finite native row reads a canonical primitive vector, a second
normalization fixes the complete native datum, including its adapted potentials. -/
theorem idempotent (d : Data) (signed : Signed d) (lattice : AdmissibleLattice d) :
    data (data d) = data d := by
  have fixed (a : R) (ha : a ∈ (data d).axes) : rod a = a := by
    obtain ⟨v,positive,read⟩ := canonical_axes d signed lattice a ha
    have no : ¬Negative (direction a) := by
      rw [read]
      simp only [Negative,PrimitiveAxis.vector,Matrix.cons_val_zero,Matrix.cons_val_one,
        Int.cast_lt_zero,Int.cast_eq_zero]
      unfold PrimitiveAxis.Positive at positive
      omega
    simp [rod,no]
  have left : (data d).leftAxes.map rod = (data d).leftAxes := by
    simpa using List.map_congr_left (g := id) (l := (data d).leftAxes)
      (fun a ha => fixed a (List.mem_append_left _ ha))
  have right : (data d).rightAxes.map rod = (data d).rightAxes := by
    simpa using List.map_congr_left (g := id) (l := (data d).rightAxes)
      (fun a ha => fixed a (List.mem_append_right _ ha))
  change {(data d) with leftAxes := (data d).leftAxes.map rod, rightAxes := (data d).rightAxes.map rod} = _
  rw [left,right]

#print axioms signed_iff
#print axioms balanced_iff
#print axioms lattice_iff
#print axioms index
#print axioms canonical_axes

end
end GeneralTransfer.GeneratorNormalization
end VacuumBlackHoles
