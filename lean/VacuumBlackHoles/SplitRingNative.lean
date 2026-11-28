import VacuumBlackHoles.SplitRingFrameJumps
import VacuumBlackHoles.SplitRingFrameTransfer
import VacuumBlackHoles.RingAdmissibleData

/-! A five-rod ring with one finite axis on each side cannot be fully balanced.
The data are the arbitrary-list signed spectral matrices. The only lattice
hypothesis is the primitive period and ordinary-corner condition. -/
namespace VacuumBlackHoles.Split
noncomputable section
open SameSide Matrix GeneralTransfer

theorem source_corresponds (d : GeneralTransfer.Data) (D E : GeneralTransfer.R) (a b σ τ : ℝ)
    (left : d.leftAxes=[D]) (right : d.rightAxes=[E]) (h : GeneralTransfer.Signed d)
    (sσ : σ^2=1) (sτ : τ^2=1)
    (d1 : D.inv 2 1=σ) (d2 : D.inv 2 2=σ*a) (e1 : E.inv 2 1=τ*b) (e2 : E.inv 2 2=τ) :
    (Order.ofData d D E).Corresponds (normalize d D E a b).order := by
  let p := normalize d D E a b
  have hd := h.axes D (by simp [GeneralTransfer.Data.axes,left,right])
  have he := h.axes E (by simp [GeneralTransfer.Data.axes,left,right])
  obtain ⟨jd,je⟩ := normalized_jumps d D E a b σ τ hd he d1 d2 e1 e2
  obtain ⟨rd,re⟩ := normalized_rows d D E a b σ τ hd he d1 d2 e1 e2
  obtain ⟨L,H,R⟩ := normalized_exteriors d D E a b left right jd.jump je.jump
  refine ⟨L,R,?_,?_⟩
  · intro k
    cases k with
    | D => exact jd
    | E => exact je
    | H => exact FrameChange.Equivalent.refl d.H (horizon_valid _) rfl
  · intro k
    cases k with
    | D => exact ⟨σ,sσ,rd⟩
    | E => exact ⟨τ,sτ,re⟩
    | H => exact ⟨1,by norm_num,fun j => (one_mul _).symm⟩

theorem signed_of_general_source (d : GeneralTransfer.Data) (D E : GeneralTransfer.R) (p : Data)
    (left : d.leftAxes=[D]) (right : d.rightAxes=[E]) (h : GeneralTransfer.Signed d)
    (cor : (Order.ofData d D E).Corresponds p.order) : Signed p := by
  let o := Order.ofData d D E
  have dpos := (h.axes D (by simp [GeneralTransfer.Data.axes,left,right])).positive
  have epos := (h.axes E (by simp [GeneralTransfer.Data.axes,left,right])).positive
  have posD : D.length=p.d := (cor.middle .D).length
  have posE : E.length=p.e := (cor.middle .E).length
  have posH : d.h=p.h := (cor.middle .H).length
  have r (k i) : o.r k i=p.r k i := (cor.residue k i).trans (chart_residue p k i)
  have signs := Order.raw_signs d D E h left right
  change o.r .L .LD<0 ∧ 0<o.r .D .LD ∧ o.r .D .DH<0 ∧ o.r .H .DH<0 ∧
    0<o.r .H .HE ∧ 0<o.r .E .HE ∧ o.r .E .ER<0 ∧ 0<o.r .R .ER at signs
  simp only [r] at signs
  refine ⟨posD ▸ dpos,posH ▸ h.horizon,posE ▸ epos,?_,signs.1,signs.2.1,signs.2.2.1,
    signs.2.2.2.1,signs.2.2.2.2.1,signs.2.2.2.2.2.1,signs.2.2.2.2.2.2.1,signs.2.2.2.2.2.2.2⟩
  intro y
  have raw : d.spectral y=o.spectral y := by
    rw [GeneralTransfer.Data.spectral,Order.spectral,Order.corners d D E left right]
  rw [←chart_spectral,←cor.spectral,←raw]
  exact h.symmetry y

theorem no_balance_from_integer_rows (d : GeneralTransfer.Data) (D E : GeneralTransfer.R)
    (left : d.leftAxes=[D]) (right : d.rightAxes=[E]) (h : GeneralTransfer.Signed d)
    (m n u v : ℤ) (d1 : D.inv 2 1=m) (d2 : D.inv 2 2=n) (e1 : E.inv 2 1=u) (e2 : E.inv 2 2=v)
    (smoothL : m^2=1) (smoothR : v^2=1) (zero : d.index=0) : ¬ d.Balanced := by
  let a := m*n
  let b := v*u
  have σ : (m:ℝ)^2=1 := by exact_mod_cast smoothL
  have τ : (v:ℝ)^2=1 := by exact_mod_cast smoothR
  have hl : (d.leftNeighbor,d.rightNeighbor)=(D,E) := by
    simp [GeneralTransfer.Data.leftNeighbor,GeneralTransfer.Data.rightNeighbor,left,right,Chain.lastRod]
  have low : d.leftNeighbor=D := congrArg Prod.fst hl
  have high : d.rightNeighbor=E := congrArg Prod.snd hl
  have index := index_eq_int d m n u v (by rw [low]; ext i; fin_cases i <;> simp [direction,d1,d2])
    (by rw [high]; ext i; fin_cases i <;> simp [direction,e1,e2])
  have az : (|m*v-n*u| : ℤ)=0 := by exact_mod_cast index.symm.trans zero
  have det := abs_eq_zero.mp az
  have unit : 1-a*b=0 := by
    have mm : m*m=1 := by simpa [sq] using smoothL
    have vv : v*v=1 := by simpa [sq] using smoothR
    have eq : n*u=m*v := by linarith
    dsimp only [a,b]
    rw [show m*n*(v*u)=(n*u)*(m*v) by ring,eq,show m*v*(m*v)=(m*m)*(v*v) by ring,mm,vv]
    norm_num
  let p := normalize d D E a b
  have orientD : D.inv 2 2=(m:ℝ)*(a:ℝ) := by
    rw [d2]; dsimp only [a]; push_cast; rw [←mul_assoc,←sq,σ,one_mul]
  have orientE : E.inv 2 1=(v:ℝ)*(b:ℝ) := by
    rw [e1]; dsimp only [b]; push_cast; rw [←mul_assoc,←sq,τ,one_mul]
  have cor := source_corresponds d D E a b m v left right h σ τ d1 orientD orientE e2
  have reject := five_rod_ring_unbalanced p (signed_of_general_source d D E p left right h cor) a b rfl rfl unit
  intro balanced
  have both := Order.ordinary_balance d D E h balanced left right
  let o := Order.ofData d D E
  change o.r .L .LD+o.r .D .LD=0 ∧ o.r .E .ER+o.r .R .ER=0 at both
  have r (k i) : o.r k i=p.r k i := (cor.residue k i).trans (chart_residue p k i)
  exact reject (by simpa only [r] using both)

end
end VacuumBlackHoles.Split

namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open PublishedGeometry

/-- Index-zero exclusion from the raw original spectra and the ordinary
admissible lattice, at all positive lengths and for both angular momenta. -/
theorem five_rod_split_ring_unbalanced (d : Data) (h : Signed d) (lattice : AdmissibleLattice d)
    (leftCount : d.leftAxes.length=1) (rightCount : d.rightAxes.length=1) (zero : d.index=0) :
    ¬ d.Balanced := by
  obtain ⟨D,left⟩ := List.length_eq_one_iff.mp leftCount
  obtain ⟨E,right⟩ := List.length_eq_one_iff.mp rightCount
  obtain ⟨ls,rs,lsEq,rsEq,ordinaryL,ordinaryR⟩ := lattice
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (by
    simpa [left] using (congrArg List.length lsEq).symm : ls.length=1)
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (by
    simpa [right] using (congrArg List.length rsEq).symm : rs.length=1)
  have Ddir : direction D=v.vector := by simpa [left] using lsEq
  have Edir : direction E=w.vector := by simpa [right] using rsEq
  have ms : v.first.natAbs=1 := by
    simpa [List.isChain_pair,leftExterior,PrimitiveAxis.determinant] using ordinaryL
  have vs : w.second.natAbs=1 := by
    simpa [List.isChain_pair,rightExterior,PrimitiveAxis.determinant] using ordinaryR
  have unit (i : ℤ) (hi : i.natAbs=1) : i^2=1 := by
    have sign : i=1 ∨ i= -1 := by omega
    rcases sign with rfl|rfl <;> decide
  exact Split.no_balance_from_integer_rows d D E left right h v.first v.second w.first w.second
    (congrFun Ddir 0) (congrFun Ddir 1) (congrFun Edir 0) (congrFun Edir 1)
    (unit _ ms) (unit _ vs) zero

#print axioms five_rod_split_ring_unbalanced
end
end VacuumBlackHoles.GeneralTransfer
