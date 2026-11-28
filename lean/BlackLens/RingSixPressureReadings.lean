import BlackLens.RingOrdinaryDualSquares
import BlackLens.RingSixMiddlePressure
import BlackLens.RingOneSidedBridge
import BlackLens.RingPenultimateHorizon

/-! Read the three balanced pressures and their angular amplitudes in one
native six-rod chart. Compare the indexed rods with the terminal chain. -/
namespace BlackLens.GeneralGram.Indexed.ReturningSix
noncomputable section
open Matrix SameSide GeneralTransfer HorizonRow ExteriorDual
open scoped Matrix

namespace Chart
variable {d : GeneralTransfer.Data} (c : Chart d)
def s := c.A.length+c.D.length
def S := c.s+c.E.length

theorem lengths : c.X=d.h+c.A.length ∧ c.Y=d.h+c.s ∧ c.Z=d.h+c.S := by
  simp only [Z,Y,X,S,s];constructor
  · trivial
  constructor <;> ring

include c in
theorem ordinary_smooth (j : ℕ) (bound : j<3) :
    (axisCross (nodeAt d (j+2)).left.toFrame (nodeAt d (j+2)).right.toFrame)^2=1 := by
  obtain ⟨_,_,x,y,z⟩ := c.sites
  interval_cases j <;> norm_num [x,y,z,axisCross,c.first,c.mid,c.last,GeneralTransfer.Data.right]

include c in
theorem last_count : d.lastPart.length=3 := by
  simp [GeneralTransfer.Data.lastPart,GeneralTransfer.Data.afterH,c.right,junctions]

end Chart

theorem chart_pressures (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d) (bal : d.Balanced)
    (j : ℕ) (hj : j<3) :
    0<upperWeight d (j+2) ∧ lowerWeight d (j+2)=upperWeight d (j+2) ∧
      (upperWeight d (j+2))^2=SixSpin.pressure d.h (d.j2*d.L.upper.1) ((nodeAt d (j+2)).atY-d.h) :=
  (right_ordinary_pressure d h c.left bal j (c.last_count ▸ hj) (c.ordinary_smooth j hj)).2

theorem chart_squares (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d) (bal : d.Balanced) :
    upperWeight d 2*shiftedWeight d 2=1 ∧ upperWeight d 3*shiftedWeight d 3=c.t^2 ∧
    upperWeight d 4*shiftedWeight d 4=c.m^2 := by
  have law (j : ℕ) (hj : j<3) := ordinary_balanced_square d h c.left c.A [c.D,c.E] c.right c.first
    bal j (c.last_count ▸ hj) (c.ordinary_smooth j hj)
  have col := ordinary_columns d h c
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.reduceAdd,upper_own d h 2 (by rw [c.count];decide),one_pow] using law 0 (by decide)
  · simpa only [Nat.reduceAdd,col.2.1,neg_sq] using law 1 (by decide)
  · simpa only [Nat.reduceAdd,col.2.2.2] using law 2 (by decide)

private theorem chain_weights (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d) :
    let p := OneSided.chain d [c.A,c.D] c.E
    p.q=upperWeight d 4 ∧ p.penultimateLower=lowerWeight d 3 ∧ p.Y=c.Y ∧ p.Z=c.Z := by
  let p := OneSided.chain d [c.A,c.D] c.E
  have cc : p.corners=d.corners := OneSided.corners d h _ _ c.left c.right
  have cut : d.corners=p.beforePenultimate++[p.penultimate,p.terminal] := cc.symm.trans (Chain.penultimate_cut p)
  have count : p.beforePenultimate.length=3 := by
    have orig := c.count
    simp only [cut,List.length_append,List.length_cons,List.length_nil] at orig
    omega
  have middle : nodeAt d 3=p.penultimate := by
    simp [nodeAt,cut,←count]
  have last : nodeAt d 4=p.terminal := by
    rw [show 4=p.beforePenultimate.length+1 by omega];simp [nodeAt,cut]
  have py := congrArg Corner.atY (middle.symm.trans c.sites.2.2.2.1)
  have pz := congrArg Corner.atY (last.symm.trans c.sites.2.2.2.2)
  change p.q=_ ∧ p.penultimateLower=_ ∧ _
  refine ⟨?_,?_,py,pz⟩
  · unfold upperWeight
    rw [last,show beforeAt d 4=p.before by
      rw [Chain.before_penultimate,show 4=p.beforePenultimate.length+1 by omega]
      simp [beforeAt,cut,List.take_append],show afterAt d 4=[] by simp [afterAt,cut,List.drop_append,count]]
    rfl
  · unfold lowerWeight
    rw [middle,show beforeAt d 3=p.beforePenultimate by simp [beforeAt,cut,←count],
      show afterAt d 3=[p.terminal] by simp [afterAt,cut,List.drop_append,count]]
    rfl

theorem terminal_pressure_difference (d : GeneralTransfer.Data) (h : Signed d) (c : Chart d)
    (bal : d.Balanced) : c.Z < c.Z*upperWeight d 4-c.Y*upperWeight d 3 := by
  let p := OneSided.chain d [c.A,c.D] c.E
  have hs : Chain.Signed p := OneSided.signed d h _ _ c.left c.right
  have eq := chain_weights d h c
  dsimp only at eq
  change p.q=_ ∧ p.penultimateLower=_ ∧ p.Y=_ ∧ p.Z=_ at eq
  have cmp := Chain.penultimate_comparison p hs (show p.m=0 by change c.E.inv 2 1=0;rw [c.last];rfl)
    (show p.t^2=1 by change (c.E.inv 2 2)^2=1;simp [c.last])
  have zp : 0<c.Z := eq.2.2.2 ▸ (Chain.canonical_positive p hs).2.1
  rw [eq.1,eq.2.1,eq.2.2.1,eq.2.2.2,(chart_pressures d h c bal 1 (by decide)).2.1] at cmp
  have scaled := mul_lt_mul_of_pos_left cmp zp
  field_simp [zp.ne'] at scaled
  linarith only [scaled]

#print axioms chart_squares
#print axioms terminal_pressure_difference
end
end BlackLens.GeneralGram.Indexed.ReturningSix
