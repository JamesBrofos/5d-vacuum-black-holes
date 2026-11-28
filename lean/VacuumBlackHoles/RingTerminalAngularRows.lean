import VacuumBlackHoles.RingTimeJumpFactor
import VacuumBlackHoles.GeneralGramOriginal

/-! Three successive angular rows at the end of a one-sided chain. The
physical spatial jump is used in any choice of finite complementary field. -/
namespace VacuumBlackHoles.GeneralTransfer.TerminalAngular
noncomputable section
open Matrix SameSide SameSide.Chain GeneralGram.Indexed
open scoped Matrix

abbrev Vec := Fin 3 → ℝ

/-- The linear functional expressing the signed dependence of the transported
penultimate, final and right exterior rows. -/
def relation (Y e k l t c x D E R : ℝ) :=
  t*(x-Y)*D+(-k*t*c-l*(x-Y))*E+k*t*(Y+e-x)*R

private theorem native_block_row (a : R) (valid : a.toFrame.Valid) (x : ℝ) (j : Fin 3) :
    (a.inv*a.block a.upper x) 2 j=x*a.inv 2 j := by
  simp only [Frame.block,←Matrix.mul_assoc,valid.2,Matrix.one_mul]
  simp [core,Matrix.mul_apply,Fin.sum_univ_three]

private theorem apply_read (a : R) (b : R) (ys : List R) (z x : ℝ) (u : Vec)
    (valid : a.toFrame.Valid) :
    ((a.inv*backward (junctions z b (ys++[a])) x)*ᵥ u) 2 =
      (x-lastY z ys)⁻¹*(a.inv 2 ⬝ᵥ ((collectedB z ys x*b.block b.upper (x-z))*ᵥ u)) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,native_left_row z b ys a x valid]
  simp [Matrix.mul_apply,Fin.sum_univ_three]
  ring

/-- Lower columns from any earlier pole satisfy the affine relation at their
own coordinate, regardless of the common transport before D. -/
theorem earlier_kernel (D E B : R) (dn : NormalAxis D) (en : NormalAxis E)
    (bv : B.toFrame.Valid) (br : B.inv 2=![0,1,0]) (ez : E.inv 2 1=0)
    (Y x : ℝ) (xy : x≠Y) (xz : x≠Y+E.length) (u : Vec) :
    relation Y E.length (D.inv 2 1) (D.inv 2 2) (E.inv 2 2) (TimeJump.column E 1) x
      ((D.inv*ᵥ u) 2) (((E.inv*backward [⟨Y,D,E⟩] x)*ᵥu) 2)
      (((B.inv*backward [⟨Y,D,E⟩,⟨Y+E.length,E,B⟩] x)*ᵥu) 2) = 0 := by
  let W := D.block D.upper (x-Y)*ᵥu
  have d0 : (x-Y)*((D.inv*ᵥu) 2) = D.inv 2 1*W 1+D.inv 2 2*W 2 := by
    have eq : ((D.inv*D.block D.upper (x-Y))*ᵥ u) 2 = (x-Y)*((D.inv*ᵥu) 2) := by
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,native_block_row D dn.frame.valid]
      ring
    rw [←eq,←Matrix.mulVec_mulVec]
    simp [W,Matrix.mulVec,dotProduct,Fin.sum_univ_three,dn.frame.inv_lower.2]
  have e0 : ((E.inv*backward [⟨Y,D,E⟩] x)*ᵥu) 2=(x-Y)⁻¹*(E.inv 2 2*W 2) := by
    have eq := apply_read E D [] Y x u en.frame.valid
    simpa [junctions,lastY,collectedB,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
      en.frame.inv_lower.2,ez,W] using eq
  have r0 : ((B.inv*backward [⟨Y,D,E⟩,⟨Y+E.length,E,B⟩] x)*ᵥu) 2 =
      (x-(Y+E.length))⁻¹*(W 1-(x-Y)⁻¹*TimeJump.column E 1*(E.inv 2 2*W 2)) := by
    have eq := apply_read B D [E] Y x u bv
    change ((B.inv*backward [⟨Y,D,E⟩,⟨Y+E.length,E,B⟩] x)*ᵥu) 2 =
      (x-(Y+E.length))⁻¹*(B.inv 2 ⬝ᵥ (((1:M)*lowerFactor Y E x*D.block D.upper (x-Y))*ᵥu)) at eq
    rw [Matrix.one_mul,←Matrix.mulVec_mulVec u (lowerFactor Y E x) (D.block D.upper (x-Y)),lower_factor Y E x en.frame.valid en.gauge
      (sub_ne_zero.mpr xy),TimeJump.jump_rank,Matrix.sub_mulVec,Matrix.one_mulVec,
      Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,br] at eq
    simpa [W,dotProduct,Fin.sum_univ_three,TimeJump.generator,en.frame.inv_lower.2,ez,mul_comm,
      mul_left_comm,mul_assoc] using eq
  rw [relation,e0,r0,mul_assoc,d0]
  field_simp [sub_ne_zero.mpr xy,sub_ne_zero.mpr xz]
  ring

private theorem block_native_lower (E : R) (n : NormalAxis E) :
    E.block E.upper (-E.length)*ᵥ (E.basis*ᵥ nativeColumn E.lower) = -(TimeJump.column E) := by
  simp only [Frame.block,←Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec _ E.inv E.basis,n.frame.inv_basis,Matrix.one_mulVec]
  funext i
  simp [n.gauge,core,nativeColumn,TimeJump.column,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

private theorem block_native_upper (E : R) (n : NormalAxis E) :
    E.block E.lower E.length*ᵥ (E.basis*ᵥ nativeColumn E.upper) = TimeJump.column E := by
  simp only [Frame.block,←Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec _ E.inv E.basis,n.frame.inv_basis,Matrix.one_mulVec]
  funext i
  simp [n.gauge,core,nativeColumn,TimeJump.column,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem lower_at_penultimate (E B : R) (en : NormalAxis E) (bv : B.toFrame.Valid)
    (br : B.inv 2=![0,1,0]) (Y : ℝ) :
    ((B.inv*backward [⟨Y+E.length,E,B⟩] Y*E.basis)*ᵥ nativeColumn E.lower) 2 =
      TimeJump.column E 1/E.length := by
  rw [←Matrix.mulVec_mulVec]
  have eq := apply_read B E [] (Y+E.length) Y (E.basis*ᵥ nativeColumn E.lower) bv
  have diff : Y-(Y+E.length) = -E.length := by ring
  simp only [List.nil_append,junctions,lastY,collectedB,Matrix.one_mul,diff,block_native_lower E en,br] at eq
  simpa [dotProduct,Fin.sum_univ_three,div_eq_mul_inv,mul_comm] using eq

theorem upper_at_terminal (D E : R) (dn : NormalAxis D) (en : NormalAxis E) (Y : ℝ) :
    ((D.inv*forward [⟨Y,D,E⟩] (Y+E.length)*E.basis)*ᵥ nativeColumn E.upper) 2 =
      (D.inv 2 1*TimeJump.column E 1+D.inv 2 2*TimeJump.column E 2)/E.length := by
  let u := E.basis*ᵥ nativeColumn E.upper
  rw [←Matrix.mulVec_mulVec]
  have eq (j : Fin 3) := native_right_row Y D [] E (Y+E.length) dn.frame.valid j
  have read : ((D.inv*forward [⟨Y,D,E⟩] (Y+E.length))*ᵥu) 2 =
      E.length⁻¹*((D.inv*E.block E.lower E.length)*ᵥu) 2 := by
    simp only [List.nil_append,junctions,lastY,collectedF,Matrix.mul_one,add_sub_cancel_left] at eq
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,eq]
    ring
  change ((D.inv*forward [⟨Y,D,E⟩] (Y+E.length))*ᵥu) 2=_
  rw [read,←Matrix.mulVec_mulVec,show E.block E.lower E.length*ᵥu=TimeJump.column E from block_native_upper E en]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,dn.frame.inv_lower.2,div_eq_mul_inv,mul_comm]

#print axioms earlier_kernel

end
end VacuumBlackHoles.GeneralTransfer.TerminalAngular
