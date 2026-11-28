import VacuumBlackHoles.RingExteriorGram

/-! Retaining the native time square, first ordinary angular square, and
one opposite pole in the exterior time/axis projection. -/
namespace VacuumBlackHoles.GeneralGram.RingExterior
noncomputable section
open Matrix
open scoped Matrix BigOperators

private theorem probe_value {k : ℕ} (p : Side k) (v : Row k) :
    probe p ⬝ᵥ v=v (axisSlot k)-p.horizonCol (axisSlot k)/p.horizonCol 0*v 0 := by
  simp [probe,add_dotProduct]
  ring

private theorem scalar_projection (P β c : ℝ) (hp : 0<P) :
    P/(1+P*β^2)≤c^2+P*(1-c*β)^2 := by
  apply (div_le_iff₀ (show 0<1+P*β^2 by positivity)).mpr
  nlinarith only [sq_nonneg ((1+P*β^2)*c-P*β)]

theorem first_remote_projection {k r : ℕ} (p : Side k) (hn : Native p) (m : Row k)
    (q : Fin r → ℝ) (u : Fin r → Row k) (hq : ∀ i,0≤q i)
    (mom : Moment p (Fin.cases 1 q) (Fin.cases m u))
    (j : Fin r) (time : u j 0=0) :
    p.nearerWeight 0/(1+p.nearerWeight 0*(p.toward 0 0)^2)+q j*(u j (axisSlot k))^2≤1 := by
  have eq : p.fartherGram=(square 1 (timeSlot k)+∑ i,square (p.nearerWeight i) (p.toward i))+
      square 1 m+∑ i,square (q i) (u i) := by
    rw [farther_squares]
    unfold Moment at mom
    simpa [Fin.sum_univ_succ,add_assoc] using mom
  have projection := probe_farther p hn
  rw [eq,reading_add,reading_add,reading_add,reading_sum,reading_sum] at projection
  simp only [reading_square,one_mul] at projection
  have localTerm := Finset.single_le_sum (f := fun i => p.nearerWeight i*(probe p ⬝ᵥ p.toward i)^2)
    (fun i _ => mul_nonneg (hn.nearer_pos i).le (sq_nonneg _)) (Finset.mem_univ (0 : Fin (k+1)))
  have remoteTerm := Finset.single_le_sum (f := fun i => q i*(probe p ⬝ᵥ u i)^2)
    (fun i _ => mul_nonneg (hq i) (sq_nonneg _)) (Finset.mem_univ j)
  let c := p.horizonCol (axisSlot k)/p.horizonCol 0
  have timeVal : probe p ⬝ᵥ timeSlot k = -c := by simp [probe_value,timeSlot,axisSlot,c]
  have localVal : probe p ⬝ᵥ p.toward 0=1-c*p.toward 0 0 := by
    rw [probe_value,show p.toward 0 (axisSlot k)=1 from hn.toward_pivot 0]
  have remoteVal : probe p ⬝ᵥ u j=u j (axisSlot k) := by rw [probe_value,time,mul_zero,sub_zero]
  rw [timeVal] at projection
  rw [localVal] at localTerm
  rw [remoteVal] at remoteTerm
  nlinarith only [projection,localTerm,remoteTerm,sq_nonneg (probe p ⬝ᵥ m),
    show p.nearerWeight 0/(1+p.nearerWeight 0*(p.toward 0 0)^2)≤c^2+
      p.nearerWeight 0*(1-c*p.toward 0 0)^2 from scalar_projection _ _ _ (hn.nearer_pos 0)]

#print axioms first_remote_projection
end
end VacuumBlackHoles.GeneralGram.RingExterior
