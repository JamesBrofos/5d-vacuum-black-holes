import VacuumBlackHoles.RingReversalGram
import VacuumBlackHoles.RingReversalLattice

/-! Transfer of the complete native signed hypotheses, at every spectral
parameter and every ordinary or horizon corner. -/
namespace VacuumBlackHoles.GeneralTransfer.Reversal
noncomputable section
open SameSide Matrix
open scoped Matrix

private theorem exterior_conjugation (d : Data) :
    infinityForm*(infinityForm*swap*(rightEnd d).H)ᵀ=(leftEnd d).H*swap := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [leftEnd,rightEnd,ofFlip,turn,gaugeTurn,Data.L,leftRod,
    Data.right,swap,infinityForm,Matrix.mul_apply,Fin.sum_univ_three]

theorem symmetry (d : Data) (h : Signed d) (y : ℝ) : ((mirror d).spectral y).IsSymm := by
  let x := d.Z-y
  have xy : d.Z-x=y := by dsimp [x];ring
  let A : M := infinityForm*swap*(rightEnd d).H
  let G := backwardProduct d.corners x
  have old : (G*infinityForm).IsSymm := by
    have e := numerator_symmetric d.corners [] d.L x (all_valid d h)
      (by simpa only [List.append_nil,Data.spectral] using h.symmetry)
    simpa [numerator,Data.L,leftRod,G] using e
  have sym : (A*(G*infinityForm)*Aᵀ).IsSymm := by
    change (A*(G*infinityForm)*Aᵀ)ᵀ=_
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,old.eq]
    simp only [Matrix.mul_assoc]
  have prod := ((path d h).products x).1
  rw [path_new,path_old,xy] at prod
  unfold Data.spectral
  rw [prod,Matrix.mul_smul]
  apply IsSymm.smul
  convert sym using 1
  calc
    _ = A*G*((leftEnd d).H*swap) := by simp [A,G,Matrix.mul_assoc]
    _ = _ := by rw [←exterior_conjugation d];simp [A,Matrix.mul_assoc]

theorem corresponding_cut (d : Data) (h : Signed d) (l : List K) (k : K) (r : List K)
    (cut : (mirror d).corners=l++k::r) :
    ∃ s c t, d.corners=s++c::t ∧ k.atY=d.Z-c.atY ∧
      leftResidue l k r= -rightResidue s c t ∧ rightResidue l k r= -leftResidue s c t := by
  let p := path d h
  have b : p.back=r.reverse++k::l.reverse := by
    simpa only [p,List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] using congrArg List.reverse
      ((path_new d h).trans cut)
  obtain ⟨i,j,s,t,z,hk,ho,hs,ht⟩ := p.split _ _ _ b
  subst k
  have sl : r=s.back.reverse := by simp [hs]
  have tr : l=t.back.reverse := by simp [ht]
  rw [sl,tr]
  exact ⟨s.old,⟨z,i.old,j.old⟩,t.old,(path_old d h).symm.trans ho,rfl,residues d s t z⟩

private theorem cut_unique (d : Data) (h : Signed d) {l l' r r' : List K} {c c' : K}
    (e : d.corners=l++c::r) (e' : d.corners=l'++c'::r') (y : c.atY=c'.atY) :
    l=l' ∧ c=c' ∧ r=r' := by
  classical
  have pos {s : List K} {k : K} {t : List K} (eq : d.corners=s++k::t) :
      (d.corners.map Corner.atY).idxOf k.atY=s.length := by
    have nd := nodes_distinct d h
    rw [eq,List.map_append,List.map_cons] at nd ⊢
    have ne : k.atY∉s.map Corner.atY := fun mem => (List.nodup_append.mp nd).2.2 _ mem _ (.head _) rfl
    simp [List.idxOf_append_of_notMem ne]
  have len := (pos e).symm.trans (y ▸ pos e')
  have ll := congrArg (List.take l.length) (e.symm.trans e')
  simp only [List.take_left] at ll
  rw [len,List.take_left] at ll
  subst l'
  obtain ⟨cc,rr⟩ := List.cons.inj (List.append_cancel_left (e.symm.trans e'))
  exact ⟨rfl,cc,rr⟩

private theorem source_signs (d : Data) (h : Signed d) (l : List K) (c : K) (r : List K)
    (e : d.corners=l++c::r) :
    (c.atY=d.A → rightResidue l c r<0) ∧ (c.atY=d.B → 0<leftResidue l c r) := by
  constructor
  · intro y
    obtain ⟨rfl,rfl,rfl⟩ := cut_unique d h e (corners_horizon d) y
    have q := h.lowerH
    unfold Data.Hminus at q
    linarith
  · intro y
    have edge : d.corners=(d.firstPart++[d.horizonLower])++d.horizonUpper::d.lastPart := by
      rw [corners_horizon,afterH_start,List.append_assoc];rfl
    obtain ⟨rfl,rfl,rfl⟩ := cut_unique d h e edge y
    have q := h.upperH
    unfold Data.Hplus at q
    linarith

theorem signed (d : Data) (h : Signed d) : Signed (mirror d) := by
  let m := mirror d
  have ⟨A,B⟩ := sites d
  refine ⟨(mirror_h d).symm ▸ h.horizon,mirror_axes d h,symmetry d h,?_,?_,?_,?_⟩
  · have cut : m.corners=(m.firstPart++[m.horizonLower])++m.horizonUpper::m.lastPart := by
      rw [corners_horizon,afterH_start,List.append_assoc];rfl
    obtain ⟨s,c,t,eq,y,lr,_⟩ := corresponding_cut d h _ _ _ cut
    change m.B=_ at y
    have atA : c.atY=d.A := by linarith only [y,B]
    have sign := (source_signs d h s c t eq).1 atA
    change 0<2*leftResidue _ _ _
    linarith
  · obtain ⟨s,c,t,eq,y,_,rr⟩ := corresponding_cut d h _ _ _ (corners_horizon m)
    change m.A=_ at y
    have atB : c.atY=d.B := by linarith only [y,A]
    have sign := (source_signs d h s c t eq).2 atB
    change 0< -2*rightResidue _ _ _
    linarith
  · intro l k r cut away
    obtain ⟨s,c,t,eq,y,lr,_⟩ := corresponding_cut d h l k r cut
    have ne : c.atY≠d.A := fun he => away (by rw [y,he,B])
    rw [lr]
    exact neg_neg_of_pos (h.lowerAxis s c t eq ne)
  · intro l k r cut away
    obtain ⟨s,c,t,eq,y,_,rr⟩ := corresponding_cut d h l k r cut
    have ne : c.atY≠d.B := fun he => away (by rw [y,he,A])
    rw [rr]
    exact neg_pos.mpr (h.upperAxis s c t eq ne)

theorem balanced (d : Data) (h : Signed d) (bal : d.Balanced) : (mirror d).Balanced := by
  intro l k r cut a b
  obtain ⟨s,c,t,eq,y,lr,rr⟩ := corresponding_cut d h l k r cut
  have neA : c.atY≠d.A := fun he => b (by rw [y,he,(sites d).2])
  have neB : c.atY≠d.B := fun he => a (by rw [y,he,(sites d).1])
  linarith only [lr,rr,bal s c t eq neA neB]

#print axioms signed
#print axioms balanced
#print axioms corresponding_cut
end
end VacuumBlackHoles.GeneralTransfer.Reversal
