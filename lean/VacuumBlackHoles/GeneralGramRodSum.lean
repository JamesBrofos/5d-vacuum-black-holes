import VacuumBlackHoles.GeneralGramRodNodes
import VacuumBlackHoles.GeneralTransferSources

/-! The order in the global simple-pole expansion is physical order.
The two triangular systems use order from each exterior toward the horizon. -/
namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open Matrix SameSide GeneralTransfer Finset
open scoped Matrix BigOperators

private theorem range_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (l r : ℕ) :
    ∑ i ∈ range (l+r+2), f i =
      (∑ i : Fin l, f i) + f l + f (l+1) + (∑ i : Fin r, f (l+r+1-i.val)) := by
  rw [show l+r+2=(l+2)+r by omega,sum_range_add,sum_range_succ,sum_range_succ,
    Fin.sum_univ_eq_sum_range f]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => f (l+r+1-j))]
  rw [← sum_range_reflect (fun j => f (l+2+j)) r]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  congr 1
  omega

theorem raw_node_sum (d : GeneralTransfer.Data) :
    ∑ i ∈ range d.corners.length, rawPole d i =
      (∑ i, (rodSources d).leftNode i) + (rodSources d).horizonLower +
      (rodSources d).horizonUpper + (∑ j, (rodSources d).rightNode j) := by
  rw [corner_count,range_split]
  have lower := horizon_lower_eq d
  have upper := horizon_upper_eq d
  rw [firstPart_length] at lower upper
  rw [lower,upper]
  congr 3
  · apply sum_congr rfl
    intro i _
    exact left_node_eq d i
  · funext i
    exact right_node_eq d i

theorem poleMoment_of_raw (d : GeneralTransfer.Data)
    (s : ∑ i ∈ range d.corners.length, rawPole d i = (rodSources d).infinity) :
    (rodSources d).poleMoment := (raw_node_sum d).symm.trans s

theorem nodes_sum_to_range {M : Type*} [AddCommMonoid M] (d : GeneralTransfer.Data)
    (h : Signed d) (f : ℝ → M) :
    (∑ z ∈ d.nodes, f z) = ∑ i ∈ range d.corners.length, f (nodeAt d i).atY := by
  rw [GeneralTransfer.Data.nodes,←Fin.sum_univ_eq_sum_range (fun i => f (nodeAt d i).atY) d.corners.length,
    List.sum_toFinset f (nodes_distinct d h),List.map_map,
    ←List.ofFn_getElem_eq_map,List.sum_ofFn]
  apply sum_congr rfl
  intro i _
  simp [nodeAt]

end
end VacuumBlackHoles.GeneralGram.Indexed
