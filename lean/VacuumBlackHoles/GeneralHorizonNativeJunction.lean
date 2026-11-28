import VacuumBlackHoles.GeneralHorizonNativeEndpointLimit
import VacuumBlackHoles.GeneralTransferDual
import VacuumBlackHoles.GeneralTransferSources
import VacuumBlackHoles.GeneralRodStatement

/-! One common-endpoint transfer in the physical axial and horizon frames.
The normalized native generator row has its universal simple-pole expression
on either side of the horizon. -/
namespace VacuumBlackHoles.GeneralHorizonNative
noncomputable section
open Matrix Filter General GeneralTransfer SameSide
open scoped Matrix Topology

abbrev direction := GeneralTransfer.direction

def transition (a : R) (u : ℝ×ℝ) (b : R) (v : ℝ×ℝ) (s : ℝ) : M :=
  a.inv*(s⁻¹ • (a.adj u s*b.block v s))*b.basis

theorem transition_upper (c : K) (y : ℝ) : toEarlier c.left c.right [c] y=
    transition c.left c.left.upper c.right c.right.lower (y-c.atY) := by
  simp [toEarlier,transition,forward,Corner.forward]

theorem transition_lower (c : K) (y : ℝ) : toLater c.right c.left [c] y=
    transition c.right c.right.lower c.left c.left.upper (y-c.atY) := by
  simp [toLater,transition,backward,Corner.backward]

theorem axis_transfer_row (d : D) (a : R) (f : ℝ×ℝ) (b s : ℝ) (valid : a.toFrame.Valid)
    (time : a.inv 2 0=0) :
    transition a f d.H (b*d.j1,b*d.j2) s 2=neighborRow (direction a) (spins d) b s := by
  have vf : d.H.inv*d.H.basis=1 := (horizon_valid d.charges).2
  have e : transition a f d.H (b*d.j1,b*d.j2) s=
      s⁻¹ • ((a.inv*a.adj f s)*d.H.basis*core (b*d.j1,b*d.j2) s) := by
    simp only [transition,Matrix.mul_smul,Matrix.smul_mul,Frame.block,Matrix.mul_assoc,vf,Matrix.mul_one]
  rw [e]
  ext k;fin_cases k <;>
    simp [neighborRow,direction,GeneralTransfer.direction,spins,vdot,Matrix.mul_apply,Fin.sum_univ_three,
      native_adj_row a f s valid,GeneralTransfer.Data.H,GeneralTransfer.Data.charges,SameSide.Data.horizon,
      core,time]
  ring_nf
  simp

theorem shift_transfer (d : D) (a : R) (f g : ℝ×ℝ) (P : Rows) {s : ℝ} (nz : s≠0)
    (e : P*adjCore g s=s • constantRows (spins d) d.h) :
    P*transition d.H g a f s=fixedRows d*a.block f s*a.basis := by
  have vf : d.H.inv*d.H.basis=1 := (horizon_valid d.charges).2
  simp only [transition,Matrix.mul_smul,Matrix.smul_mul,Frame.adj]
  rw [show P*(d.H.inv*(d.H.basis*adjCore g s*d.H.inv*a.block f s)*a.basis)=
    P*adjCore g s*d.H.inv*a.block f s*a.basis by simp only [←Matrix.mul_assoc];rw [Matrix.mul_assoc P _ d.H.basis,vf,Matrix.mul_one]]
  rw [e,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,smul_smul,inv_mul_cancel₀ nz,one_smul];rfl

theorem block_continuous (a : R) (f : ℝ×ℝ) (x : ℝ) : Continuous (fun y : ℝ => a.block f (y-x)) := by
  have c : Continuous (fun y : ℝ => core f (y-x)) := by
    apply continuous_matrix;intro i j;fin_cases i <;> fin_cases j <;> simp [core] <;> fun_prop
  exact (continuous_const.mul c).mul continuous_const

theorem incident_limits (d : D) (h : Signed d) (l : List K) (c : K) (r : List K)
    (cut : d.corners=l++c::r) :
    Tendsto (fun y : ℝ => (y-c.atY)*mixed l (c::r) c.left c.left y 2 2)
      (𝓝[≠] c.atY) (𝓝 (2*leftResidue l c r)) ∧
    Tendsto (fun y : ℝ => (y-c.atY)*mixed (l++[c]) r c.right c.right y 2 2)
      (𝓝[≠] c.atY) (𝓝 (2*rightResidue l c r)) := by
  obtain ⟨_,hl,hr⟩ := node_parts d h l c r cut
  obtain ⟨up,lo⟩ := native_sources d h l c r cut
  have L := mixed_upper_pole l [] c r c.left c.left hl (by simp) hr
  have R := mixed_lower_pole l c [] r c.right c.right hl (by simp) hr
  rw [upper_native_mixed,up] at L
  rw [lower_native_mixed,lo] at R
  constructor
  · simpa [nativeColumn,poleSquare] using tendsto_entry L 2 2
  · simpa [nativeColumn,poleSquare] using tendsto_entry R 2 2

theorem matrix_row_unit (A B : M) (i : Fin 3) : (A*B) i=(A i) ᵥ* B := rfl

theorem entry_right_transpose (A B : M) : (A*Bᵀ) 2 2=dotProduct (A 2) (B 2) := rfl

/-- The same local Gram argument applies to both orientations of the common
junction. The two normalized self pairings are read from its mixed matrix. -/
theorem endpoint_from_transfer (d : D) (h : Signed d) (x b a s : ℝ) (ax : R) (f : ℝ×ℝ)
    (outside : x∉exterior d) (nz : a*s≠0) (valid : ax.toFrame.Valid) (time : ax.inv 2 0=0)
    (cross self T U : ℝ→M) (mc : ContinuousAt cross x)
    (axisT : ∀ y,T y=transition ax f d.H (b*d.j1,b*d.j2) (y-x))
    (horizT : ∀ y,U y=transition d.H (b*d.j1,b*d.j2) ax f (y-x))
    (shift : ∀ y,shifted (spins d) (parameter d y)*adjCore (b*d.j1,b*d.j2) (y-x)=
      (y-x) • constantRows (spins d) d.h)
    (crossEq : ∀ᶠ y in 𝓝[≠] x,T y*native d y=cross y)
    (horizEq : ∀ y,native d y=U y*cross y)
    (axisEq : ∀ y,self y=cross y*(T y)ᵀ)
    (sh : Tendsto (fun y => (y-x)*native d y 2 2) (𝓝[≠] x) (𝓝 s))
    (sa : Tendsto (fun y => (y-x)*self y 2 2) (𝓝[≠] x) (𝓝 a)) :
    -angularValue d h x=(1/(a*s)) • outer (perp (direction ax)) := by
  let K := fun y => fixedRows d*ax.block f (y-x)*ax.basis*cross y
  have r (y : ℝ) : (T y) 2=neighborRow (direction ax) (spins d) b (y-x) := by
    rw [axisT,axis_transfer_row d ax f b _ valid time]
  apply endpoint_from_pairings d h x b a s (direction ax) outside nz K cross (fun y => self y 2 2)
    _ mc _ _ _ sh sa
  · exact (tendsto_matrix_product (tendsto_matrix_product (tendsto_matrix_product tendsto_const_nhds
      ((block_continuous ax f x).continuousAt (x:=x)).tendsto) tendsto_const_nhds) mc.tendsto)
  · filter_upwards [self_mem_nhdsWithin (s:={x}ᶜ)] with y hy
    rw [horizEq,←Matrix.mul_assoc,horizT,shift_transfer d ax _ _ _ (sub_ne_zero.mpr hy) (shift y)]
  · filter_upwards [crossEq] with y hy
    rw [←hy,matrix_row_unit,r]
  · exact Eventually.of_forall (fun y => by rw [axisEq,entry_right_transpose,r])

#print axioms incident_limits
#print axioms endpoint_from_transfer
end
end VacuumBlackHoles.GeneralHorizonNative
