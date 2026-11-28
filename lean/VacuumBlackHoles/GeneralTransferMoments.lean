import VacuumBlackHoles.GeneralTransferInfinity
import VacuumBlackHoles.GeneralTransferSources

/-! The infinity coefficient of each assembly of native rows equals the
full global sum of its original simple-pole coefficients. -/
namespace VacuumBlackHoles.GeneralTransfer
noncomputable section
open SameSide Matrix Filter Finset
open scoped Topology Matrix

theorem native_sum (d : Data) (h : Signed d) (l mid r : List K) (a b : R) (i j : Fin 3)
    (cut : d.corners=l++mid++r) (c m : ℝ)
    (scaled : Tendsto (fun y => y*(mixed l r a b y i j-c)) atTop (𝓝 m)) :
    (∑z∈d.nodes,nodeResidue d.nodes (fun y => (padded l mid r a b i j).eval y) z)=m := by
  let f := fun y => fraction d.nodes (padded l mid r a b i j) y
  have eq : ∀ᶠ y in atTop, mixed l r a b y i j=f y :=
    (eventually_outside d.nodes).mono (fun _ hy => (outside_mixed d h _ _ _ _ _ i j cut hy).symm)
  have base := (unscale _ m scaled).add (tendsto_const_nhds (x:=c))
  simp only [zero_add] at base
  have constant : Tendsto f atTop (𝓝 c) := base.congr' (eq.mono (fun _ e => by simpa using e))
  apply sum_of_infinity d.nodes _ c m constant
  apply scaled.congr'
  filter_upwards [eq] with y e
  rw [e]

theorem native_zero_sum (d : Data) (h : Signed d) (l mid r : List K) (a b : R) (i j : Fin 3)
    (cut : d.corners=l++mid++r) (m : ℝ) (scaled : Tendsto (fun y => y*mixed l r a b y i j) atTop (𝓝 m)) :
    (∑z∈d.nodes,nodeResidue d.nodes (fun y => (padded l mid r a b i j).eval y) z)=m :=
  native_sum d h l mid r a b i j cut 0 m (by simpa only [sub_zero] using scaled)

theorem axial_sum (d : Data) (h : Signed d) (l mid r : List K) (a b : R) (i j : Fin 3)
    (cut : d.corners=l++mid++r) (m n p q : ℝ)
    (lh : LeftLimit (leftRow l a i) m n) (rh : RightLimit (rightRow r b j) p q) :
    (∑z∈d.nodes,nodeResidue d.nodes (fun y => (padded l mid r a b i j).eval y) z)=m*p-n*q :=
  native_zero_sum d h l mid r a b i j cut _ (axial_scaled l r a b i j m n p q lh rh)

theorem time_axis_sum (d : Data) (h : Signed d) (mid r : List K) (b : R) (j : Fin 3)
    (cut : d.corners=[]++mid++r) (p q : ℝ) (rh : RightLimit (rightRow r b j) p q) :
    (∑z∈d.nodes,nodeResidue d.nodes (fun y => (padded [] mid r d.L b 0 j).eval y) z)=0 :=
  native_zero_sum d h [] mid r d.L b 0 j cut _ (left_time_axial_scaled d r b j p q rh)

theorem axis_time_sum (d : Data) (h : Signed d) (l mid : List K) (a : R) (i : Fin 3)
    (cut : d.corners=l++mid++[]) (m n : ℝ) (lh : LeftLimit (leftRow l a i) m n) :
    (∑z∈d.nodes,nodeResidue d.nodes (fun y => (padded l mid [] a d.right i 0).eval y) z)=0 :=
  native_zero_sum d h l mid [] a d.right i 0 cut _ (right_time_axial_scaled d l a i m n lh)

#print axioms native_sum
#print axioms axial_sum
end
end VacuumBlackHoles.GeneralTransfer
