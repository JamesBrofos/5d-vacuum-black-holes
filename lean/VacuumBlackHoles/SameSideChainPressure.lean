import VacuumBlackHoles.SameSideChainNodes

/-! The pressure and the first time-skew sign on the complete raw chain. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix
open scoped Matrix

def Data.P (p : Data) := pressure p.charges p.Beta p.S

theorem axes_nonempty (p : Data) : ∃ a rs,p.axes=a::rs := by
  cases eq : p.inner with
  | nil => exact ⟨p.last,[],by simp [Data.axes,eq]⟩
  | cons a rs => exact ⟨a,rs++[p.last],by simp [Data.axes,eq]⟩

theorem junctions_axial (z : ℝ) (a : R) (rs : List R) (ha : Axial a.toFrame)
    (h : ∀ r∈rs,Axial r.toFrame) : ∀ c∈junctions z a rs, axialCorner c := by
  induction rs generalizing a z with
  | nil => simp [junctions]
  | cons b rs ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|q
    · exact ⟨ha,h b (.head _)⟩
    · exact ih _ _ (h b (.head _)) (fun r hr => h r (.tail _ hr)) c q

theorem before_as_steps (p : Data) (a : R) (rs : List R) (eq : p.axes=a::rs) :
    p.before=firstSteps p.charges (p.Beta,p.leftX) a++junctions (p.h+a.length) a rs := by
  simp [Data.before,Data.finite,eq,junctions,firstSteps,Data.h,Data.H,Data.L,SameSide.Data.horizon]

theorem after_as_step (p : Data) (a : R) (rs : List R) (eq : p.axes=a::rs) :
    p.afterLH=⟨p.h,p.H,a⟩::(junctions (p.h+a.length) a rs++[p.terminal]) := by
  have e := first_corners p
  rw [Data.corners,before_as_steps p a rs eq] at e
  exact List.cons.inj (show p.LH::(⟨p.h,p.H,a⟩::(junctions (p.h+a.length) a rs++[p.terminal])) =
      p.LH::p.afterLH from e) |>.2.symm

theorem charge_sign (p : Data) (h : Signed p) : 0≤p.j2*p.Beta := by
  obtain ⟨a,rs,eq⟩ := axes_nonempty p
  let mid := junctions (p.h+a.length) a rs
  let tail := mid++[p.terminal]
  have hf := (h.axes a (eq ▸ List.Mem.head _)).frame
  have hm : ∀ s∈mid,axialCorner s := junctions_axial _ _ _ hf
    (fun r hr => (h.axes _ (eq ▸ List.Mem.tail a hr)).frame)
  have ht : axialCorner p.terminal := ⟨(signed_last p h).frame,right_axial p⟩
  have hs (s : K) (hh : s∈tail) : axialCorner s := by
    rcases List.mem_append.mp hh with q|q
    · exact hm s q
    · have e : s=p.terminal := by simpa using q
      exact e ▸ ht
  have e := before_as_steps p a rs eq
  have source : p.corners=firstSteps p.charges (p.Beta,p.leftX) a++tail := by
    rw [Data.corners,e,List.append_assoc]
  have neq : 0∉tail.map Corner.atY := by
    have nd := nodes_nodup p h
    rw [source,List.map_append] at nd
    exact fun hz => (List.nodup_append.mp nd).2.2 0 (by simp [firstSteps]) 0 hz rfl
  have rel := first_time_relation p.charges (p.Beta,p.leftX) a tail hf hs h.horizon.ne'
    (poleFactors_ne neq) (by simpa only [←source,Data.spectral] using h.symmetry 0)
  have left : leftResidue [] p.LH (⟨p.h,p.H,a⟩::tail)<0 := by
    simpa only [after_as_step p a rs eq] using h.left
  change 2*p.h*leftResidue [] p.LH (⟨p.h,p.H,a⟩::tail)*p.Beta= -p.j2 at rel
  have neg : 2*p.h*leftResidue [] p.LH (⟨p.h,p.H,a⟩::tail)<0 := mul_neg_of_pos_of_neg
    (mul_pos (by norm_num) h.horizon) left
  nlinarith [mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg p.Beta),
    congrArg (fun x : ℝ => x*p.Beta) rel]

theorem terminal_product (p : Data) (h : Signed p) : p.q*p.u=p.t^2*p.P := by
  obtain ⟨a,rs,eq⟩ := axes_nonempty p
  let mid := junctions (p.h+a.length) a rs
  have hf := (h.axes a (eq ▸ List.Mem.head _)).frame
  have hm : ∀ s∈mid,axialCorner s := junctions_axial _ _ _ hf
    (fun r hr => (h.axes _ (eq ▸ List.Mem.tail a hr)).frame)
  have ht : axialCorner p.terminal := ⟨(signed_last p h).frame,right_axial p⟩
  have e := before_as_steps p a rs eq
  have src : p.corners=(firstSteps p.charges (p.Beta,p.leftX) a++mid)++p.terminal::[] := by
    rw [Data.corners,e]
  have zsub : p.Z-p.h=p.S := by linarith [(upper_positions p).2]
  have nz : p.Z-p.h≠0 := by rw [zsub];exact (canonical_positive p h).1.ne'
  have den : poleFactors ((firstSteps p.charges (p.Beta,p.leftX) a++mid)++[]) p.terminal.atY≠0 := by
    change poleFactors ((firstSteps p.charges (p.Beta,p.leftX) a++junctions (p.h+a.length) a rs)++[]) p.Z≠0
    rw [List.append_nil,←e];exact (terminal_den p h).2
  have id := corner_product_of_global_symmetry p.charges (p.Beta,p.leftX) a mid p.terminal [] hf hm ht
    (by simp) (canonical_positive p h).2.1.ne' nz den
    (by simpa only [←src,Data.spectral] using h.symmetry)
  have cross : axisCross p.terminal.left.toFrame p.terminal.right.toFrame= -p.t := by
    simp [Data.terminal,Data.right,Data.t,axisCross]
  dsimp only at id
  rw [←e,cross,neg_sq] at id
  change p.q*p.u=p.t^2*pressure p.charges p.Beta (p.Z-p.h) at id
  rwa [zsub] at id

theorem pressure_lower (p : Data) (h : Signed p) : 1+1/p.S≤p.P ∧ 1<p.P := by
  have s := (canonical_positive p h).1
  have pos : 0<p.h+p.S := add_pos h.horizon s
  have correction : 0≤p.j2*p.Beta/(p.S*(p.h+p.S)) := div_nonneg (charge_sign p h) (mul_pos s pos).le
  change 1+1/p.S≤1+1/p.S+p.j2*p.Beta/(p.S*(p.h+p.S)) ∧
    1<1+1/p.S+p.j2*p.Beta/(p.S*(p.h+p.S))
  constructor <;> linarith [one_div_pos.mpr s]

#print axioms charge_sign
#print axioms terminal_product
#print axioms pressure_lower
end
end VacuumBlackHoles.SameSide.Chain
