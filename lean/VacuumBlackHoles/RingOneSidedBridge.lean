import VacuumBlackHoles.RingAdmissibleData
import VacuumBlackHoles.SameSideChainTerminal

/-! The normalized general system gives the original one-sided signed chain
at every right-sided placement, including its two exterior time potentials. -/
namespace VacuumBlackHoles.GeneralTransfer.OneSided
noncomputable section
open SameSide Matrix
open scoped Matrix

def chain (d : GeneralTransfer.Data) (inner : List R) (last : R) : Chain.Data :=
  ⟨d.j1,d.j2,d.w1,d.w2,inner,last,d.totalJump 1 2,-d.totalJump 2 1⟩

private theorem eval_sum (xs : List R) (i j : Fin 3) :
    (xs.map forwardJump).sum i j = (xs.map fun a => forwardJump a i j).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

private theorem axis_row (a : R) (ha : Chain.NormalAxis a) (j : Fin 3) :
    forwardJump a 0 j = -(a.inv 2 j*a.upper.1) := by
  simp [forwardJump,Chain.jump,Chain.jumpCore,Matrix.mul_apply,Fin.sum_univ_three,
    ha.frame.basis_upper.1,ha.frame.basis_upper.2,ha.time,mul_comm]

private theorem sum_row (xs : List R) (ha : ∀ a ∈ xs, Chain.NormalAxis a) (j : Fin 3) :
    (xs.map forwardJump).sum 0 j = -(xs.map fun a => a.inv 2 j*a.upper.1).sum := by
  rw [eval_sum]
  have e : (xs.map fun a => forwardJump a 0 j) = (xs.map fun a => -(a.inv 2 j*a.upper.1)) :=
    List.map_congr_left fun a h => axis_row a (ha a h) j
  rw [e]
  induction xs with
  | nil => simp
  | cons a xs ih => simp_all [add_comm]

private theorem exteriors (d : GeneralTransfer.Data) (h : Signed d) (inner : List R) (last : R)
    (hl : d.leftAxes = []) (hr : d.rightAxes = inner ++ [last]) :
    (chain d inner last).L = d.L ∧ (chain d inner last).right = d.right := by
  let p := chain d inner last
  have axes : ∀ a ∈ inner ++ [last], Chain.NormalAxis a := by
    intro a ha
    exact h.axes _ (by simpa [Data.axes,hl,hr] using ha)
  have horizonRow (j : Fin 3) : forwardJump d.H 0 j = ![1,d.w1,d.w2] j := by
    fin_cases j <;> simp [forwardJump,Chain.jump,Chain.jumpCore,Data.H,Data.charges,
      SameSide.Data.horizon,SameSide.Data.h] <;> ring
  have row (j : Fin 3) : d.totalJump 0 j =
      ![1,d.w1,d.w2] j - ((inner ++ [last]).map fun a => a.inv 2 j*a.upper.1).sum := by
    simp only [Data.totalJump,Data.finite,hl,hr,List.nil_append,List.map_cons,List.sum_cons,
      Matrix.add_apply,horizonRow,sum_row _ axes,sub_eq_add_neg]
  have bl : p.Beta = d.totalJump 0 2 := by rw [row]; rfl
  have ar : p.alpha = d.totalJump 0 1 := by rw [row]; rfl
  constructor
  · change leftRod (p.Beta,d.totalJump 1 2) = _
    rw [bl]; rfl
  · unfold Chain.Data.right Data.right
    change (⟨_,0,(-p.alpha,-d.totalJump 2 1),(0,0)⟩ : R) = _
    rw [ar]

/-- The source, terminal, and every intermediate junction are in the same order. -/
theorem corners (d : GeneralTransfer.Data) (h : Signed d) (inner : List R) (last : R)
    (hl : d.leftAxes = []) (hr : d.rightAxes = inner ++ [last]) :
    (chain d inner last).corners = d.corners := by
  let p := chain d inner last
  obtain ⟨ll,rr⟩ := exteriors d h inner last hl hr
  have finite : p.finite = d.finite := by simp [p,chain,Chain.Data.finite,Chain.Data.axes,
    Data.finite,hl,hr,Chain.Data.H,Data.H,Chain.Data.charges,Data.charges]
  rw [Chain.source_corners,show (chain d inner last).finite = d.finite from finite,ll,rr]
  rfl

theorem signed (d : GeneralTransfer.Data) (h : Signed d) (inner : List R) (last : R)
    (hl : d.leftAxes = []) (hr : d.rightAxes = inner ++ [last]) :
    Chain.Signed (chain d inner last) := by
  let p := chain d inner last
  obtain ⟨ll,rr⟩ := exteriors d h inner last hl hr
  have l' : p.L = d.L := ll
  have r' : p.right = d.right := rr
  have cc : p.corners = d.corners := corners d h inner last hl hr
  have axes (a : R) (ha : a ∈ p.axes) : Chain.NormalAxis a :=
    h.axes _ (by simpa [Data.axes,hl,hr,p,chain,Chain.Data.axes] using ha)
  have hA : d.A = 0 := by simp [Data.A,hl,Chain.lastY]
  have hB : d.B = p.h := by simp [Data.B,hA,p,chain,Chain.Data.h,Chain.Data.charges,Data.h,Data.charges]
  have low : p.LH = d.horizonLower := by
    simp [Chain.Data.LH,Data.horizonLower,Data.leftNeighbor,hl,Chain.lastRod,hA,l']; rfl
  have after : p.afterLH = d.afterH := by
    simp only [Chain.Data.afterLH,Data.afterH,hr,hB,r']; rfl
  have first : d.firstPart = [] := by simp [Data.firstPart,hl,junctions]
  have lowSign : rightResidue [] p.LH p.afterLH < 0 := by
    have pos := h.lowerH
    rw [Data.Hminus,first,←low,←after] at pos
    linarith
  have tailPos : 0 < p.S := by
    have nonneg : 0 ≤ (inner.map Rod.length).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact (axes _ (List.mem_append_left _ ha)).positive.le
    have pos := (axes last (by simp [p,chain,Chain.Data.axes])).positive
    simpa [Chain.Data.S,Chain.Data.axes,p,chain] using add_pos_of_nonneg_of_pos nonneg pos
  have hh : 0 < p.h := h.horizon
  have z : p.h < p.Z := by rw [(Chain.upper_positions p).2]; linarith
  have termA : p.terminal.atY ≠ d.A := by change p.Z ≠ d.A; rw [hA]; linarith
  have termB : p.terminal.atY ≠ d.B := by change p.Z ≠ d.B; rw [hB]; exact z.ne'
  have cut : d.corners = p.before ++ [p.terminal] := cc.symm
  have joined (l : List K) (c : K) (r : List K) (e : p.before = l ++ c :: r) :
      d.corners = l ++ c :: (r ++ [p.terminal]) := by rw [cut,e,List.append_assoc]; rfl
  refine ⟨hh,axes,?_,?_,?_,?_,?_,?_⟩
  · intro y
    change (infinityForm * forwardProduct p.corners y).IsSymm
    rw [cc]; exact h.symmetry y
  · apply h.upperAxis [] _ _ (cc.symm.trans (Chain.first_corners p))
    change 0 ≠ d.B
    rw [hB]; exact hh.ne
  · intro l c r e atZero
    have ce := (Chain.first_corners p).symm.trans (cc.trans (joined l c r e))
    cases l with
    | nil =>
      obtain ⟨rfl,rest⟩ := List.cons.inj ce
      rw [←rest]
      exact lowSign
    | cons b l =>
      obtain ⟨_,rest⟩ := List.cons.inj ce
      have order := nodes_sorted d h
      rw [←cc,Chain.first_corners,List.map_cons] at order
      have lower := (List.pairwise_cons.mp order).1 c.atY
        (List.mem_map_of_mem (rest ▸ List.mem_append_right _ (.head _)))
      change 0 < c.atY at lower
      exact (lower.ne' atZero).elim
  · intro l c r e nonzero
    exact h.lowerAxis _ _ _ (joined l c r e) (hA ▸ nonzero)
  · exact mul_pos (by norm_num) (h.lowerAxis _ _ [] cut termA)
  · exact mul_pos_of_neg_of_neg (by norm_num) (h.upperAxis _ _ [] cut termB)

/-- At an ordinary balanced right end the final smooth axis is parallel to L.
All preceding right axes and both angular momenta are arbitrary. -/
theorem balanced_terminal (d : GeneralTransfer.Data) (h : Signed d) (balance : d.Balanced)
    (inner : List R) (last : R) (hl : d.leftAxes = []) (hr : d.rightAxes = inner ++ [last])
    (v : Direction) (hx : (v.x : ℝ) = last.inv 2 1) (hy : (v.y : ℝ) = last.inv 2 2)
    (smooth : |v.det exteriorR| = 1) : v.x = 0 := by
  let p := chain d inner last
  have hs : Chain.Signed p := signed d h inner last hl hr
  have cut : d.corners = p.before ++ [p.terminal] := (corners d h inner last hl hr).symm
  have endPos := Chain.canonical_positive p hs
  have coord : d.A = 0 := by simp [Data.A,hl,Chain.lastY]
  have horizon : d.B = p.h := by simp [Data.B,coord,p,chain,Chain.Data.h,Chain.Data.charges,Data.h,Data.charges]
  have gap := balance p.before p.terminal [] cut
    (by change p.Z ≠ d.A; rw [coord]; exact endPos.2.1.ne')
    (by change p.Z ≠ d.B; rw [horizon,(Chain.upper_positions p).2]; linarith [endPos.1])
  apply Chain.balanced_final_direction p hs v hx hy smooth
  dsimp only [Chain.Data.q,Chain.Data.u]
  linarith

/-- The two axes to the right of an index-zero horizon cannot both balance.
The integral labels and all corner determinants are obtained from the native lattice. -/
theorem five_rod_unbalanced (d : GeneralTransfer.Data) (h : Signed d) (lattice : AdmissibleLattice d)
    (a b : R) (hl : d.leftAxes = []) (hr : d.rightAxes = [a,b]) (ringIndex : d.index = 0) :
    ¬ d.Balanced := by
  open PublishedGeometry in
  unfold AdmissibleLattice at lattice
  obtain ⟨_,rs,_,eq,_,ord⟩ := lattice
  rw [hr] at eq
  cases rs with
  | nil => simp at eq
  | cons x xs =>
    cases xs with
    | nil => simp at eq
    | cons y ys =>
      cases ys with
      | cons z zs => simp at eq
      | nil =>
        simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
        have unit := (List.isChain_cons_cons.mp ord).1
        have outer := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp ord).2).1
        have xzero : x.first = 0 := by
          have read := index_eq_int d 0 1 x.first x.second
            (by simp [direction,Data.leftNeighbor,Data.L,leftRod,hl,Chain.lastRod])
            (by simpa [Data.rightNeighbor,hr,PublishedGeometry.PrimitiveAxis.vector] using eq.1)
          rw [ringIndex] at read
          simpa using read.symm
        let v : Direction := ⟨y.first,y.second⟩
        have h1 := congrFun eq.2 0
        have h2 := congrFun eq.2 1
        intro balanced
        have yz : y.first = 0 := balanced_terminal d h balanced [a] b hl hr v
          (by simpa [v,PublishedGeometry.PrimitiveAxis.vector,direction] using h1.symm)
          (by simpa [v,PublishedGeometry.PrimitiveAxis.vector,direction] using h2.symm)
          (by
            change |y.first * 0 - y.second * 1| = 1
            have u : y.second.natAbs = 1 := by
              simpa [PublishedGeometry.PrimitiveAxis.determinant,PublishedGeometry.rightExterior] using outer
            simpa using (show (y.second.natAbs : ℤ) = 1 by exact_mod_cast u))
        simp [PublishedGeometry.PrimitiveAxis.determinant,xzero,yz] at unit

#print axioms signed
#print axioms balanced_terminal
#print axioms five_rod_unbalanced
end
end VacuumBlackHoles.GeneralTransfer.OneSided
