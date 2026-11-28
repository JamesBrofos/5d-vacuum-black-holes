import VacuumBlackHoles.SameSideChainMoments
import VacuumBlackHoles.SameSideChainPressure
import VacuumBlackHoles.SameSideDeterminants

/-! The finite terminal time value is fixed by the original determinant.
Its simple-pole interpolation gives a strictly positive time bound for
arbitrary earlier primitive rod vectors and complementary frames. -/
namespace VacuumBlackHoles.SameSide.Chain
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Matrix Topology

def Data.preDen (p : Data) (y : ℝ) := poleFactors p.before y

theorem preDen_eval (p : Data) (h : Signed p) (y : ℝ) :
    (nodeProduct p.earlier).eval y=p.preDen y := by
  rw [nodeProduct,Lagrange.eval_nodal,Data.earlier,List.prod_toFinset _ (before_nodup p h)]
  simp [Data.preDen,poleFactors,List.map_map,Function.comp_def]

private theorem right_det (p : Data) (h : Signed p) (y : ℝ) :
    (p.rightNum y).det= -(p.preDen y*p.delta y)^3 := by
  have du : p.right.inv.det^2=1 := by norm_num [Data.right,Matrix.det_fin_three]
  rw [Data.rightNum,whole_right_det _ _ _ (all_valid p h) du,Data.corners,poleFactors_append]
  simp only [poleFactors_cons,poleFactors_nil,mul_one,Data.preDen,Data.terminal,Data.delta]

private theorem regular_det_away (p : Data) (h : Signed p) (y : ℝ) (hy : p.delta y≠0) :
    (p.regularGram y).det= -p.t^2*(p.preDen y)^3 := by
  have wd : (p.rows y).det=p.t/p.delta y := by simp [Data.rows,Matrix.det_fin_three,div_eq_mul_inv]
  have diag : (diagonal ![p.delta y,(1:ℝ),1]).det=p.delta y := by simp [Matrix.det_diagonal,Fin.prod_univ_three]
  have e := congrArg Matrix.det (gram_congruence p h y hy)
  simp only [Data.gram,Matrix.det_mul,diag,Matrix.det_transpose,wd,right_det p h] at e
  field_simp [hy] at e
  linear_combination e

private theorem regular_continuous (p : Data) (h : Signed p) : Continuous (fun y => (p.regularGram y).det) := by
  have ct (i j : Fin 3) : Continuous (fun y => p.short y i j) := (p.T i j).continuous.congr
    (fun y => short_eval p h y i j)
  have cv (i j : Fin 3) : Continuous (fun y => p.full y i j) := (p.V i j).continuous.congr
    (fun y => full_eval p h y i j)
  simp [Matrix.det_fin_three,Data.regularGram,Data.lastDiagonal,Data.project,Data.delta,Data.timeNum]
  fun_prop

theorem terminal_time (p : Data) (h : Signed p) : p.timeNum p.Z/p.preDen p.Z=1/p.P := by
  have near : ∀ᶠ y in 𝓝[≠] p.Z, (p.regularGram y).det= -p.t^2*(p.preDen y)^3 := by
    filter_upwards [self_mem_nhdsWithin (s:={p.Z}ᶜ)] with y hy
    exact regular_det_away p h y (sub_ne_zero.mpr hy)
  have dp : Continuous p.preDen := (nodeProduct p.earlier).continuous.congr (preDen_eval p h)
  have dc : Continuous (fun y => -p.t^2*(p.preDen y)^3) := by fun_prop
  have det : (p.regularGram p.Z).det= -p.t^2*(p.preDen p.Z)^3 :=
    tendsto_nhds_unique ((regular_continuous p h).continuousAt.continuousWithinAt.tendsto)
      (dc.continuousAt.continuousWithinAt.tendsto.congr' (near.mono fun _ a => a.symm))
  have de : (p.regularGram p.Z).det=p.timeNum p.Z*p.rightNum p.Z 2 2*p.lastNum p.Z 2 2 := by
    obtain ⟨r,e⟩ := diagonals p h p.Z
    simp [Data.regularGram,Data.delta,Matrix.det_fin_three,r,e]
  have nz : p.preDen p.Z≠0 := (terminal_den p h).2
  obtain ⟨r,e⟩ := terminal_physical p
  change p.u=2*(p.rightNum p.Z 2 2/(2*p.preDen p.Z)) at r
  change p.q= -2*(p.lastNum p.Z 2 2/(2*p.preDen p.Z)) at e
  field_simp [nz] at r e
  have rr : p.rightNum p.Z 2 2=p.u*p.preDen p.Z := by linarith only [r]
  have ee : p.lastNum p.Z 2 2= -p.q*p.preDen p.Z := by linarith only [e]
  rw [de,rr,ee] at det
  have time : p.timeNum p.Z*(p.q*p.u)=p.t^2*p.preDen p.Z := by
    apply (mul_right_inj' (pow_ne_zero 2 nz)).mp
    linear_combination -det
  have pres : p.P≠0 := (zero_lt_one.trans (pressure_lower p h).2).ne'
  have qu : p.q*p.u≠0 := mul_ne_zero h.terminal.ne' h.right.ne'
  calc
    _=p.t^2/(p.q*p.u) := (div_eq_div_iff nz qu).2 time
    _=1/p.P := (div_eq_div_iff qu pres).2 (by rw [terminal_product p h,one_mul])

theorem time_residue (p : Data) (h : Signed p) (z : ℝ) (hz : z∈p.earlier) :
    nodeResidue p.earlier (fun x => p.timePoly.eval x) z=p.gramPole z 0 0 := by
  have ne := (before_lt_terminal p h hz).ne
  have nz : p.Z∉p.earlier.erase z := fun hw => terminal_not_earlier p h (Finset.mem_of_mem_erase hw)
  have den : p.den z=(z-p.Z)*∏x∈p.earlier.erase z,(z-x) := by
    rw [Data.den,split_nodes,Finset.erase_insert_of_ne ne.symm,Finset.prod_insert nz]
  rw [Data.gramPole,den]
  simp [nodeResidue,Data.gram,Data.regularGram,Matrix.diagonal_mul,Data.delta,time_eval p h,
    div_eq_mul_inv,_root_.mul_inv_rev,sub_ne_zero.mpr ne,mul_assoc,mul_left_comm,mul_comm]

theorem time_partial (p : Data) (h : Signed p) :
    p.timeNum p.Z/p.preDen p.Z=1+∑z∈p.earlier,p.gramPole z 0 0/(p.Z-z) := by
  have card := (counts p h).1
  have diff := (time_two p h).sub ((nodal_two_top p.earlier (p.inner.length+1) card).scale 1)
  simp only [one_mul,sub_self] at diff
  have degree : (p.timePoly-C 1*nodeProduct p.earlier).degree<(p.earlier.card : WithBot ℕ) := by
    apply (degree_lt_iff_coeff_zero _ _).2
    intro k hk
    simpa only [map_one,one_mul] using diff.lower.higher k (by omega)
  have eq := simple_pole_quotient p.earlier p.timePoly 1 p.Z degree (terminal_not_earlier p h)
  rw [time_eval p h,preDen_eval p h] at eq
  rw [eq]
  congr 1
  exact Finset.sum_congr rfl (fun z hz => by rw [time_residue p h z hz])

theorem positive_time_pole (p : Data) (h : Signed p) {z : ℝ} (hz : z∈p.earlier) (pos : z≠0) :
    0≤p.gramPole z 0 0 := by
  obtain ⟨l,c,r,rw,loc⟩ := earlier_decomposition p hz
  obtain ⟨v,hv⟩ := gram_lower_square p h l c r rw
  have sg := h.axialLower l c r rw (loc ▸ pos)
  rw [←loc,hv]
  exact mul_nonneg (by linarith only [sg]) (mul_self_nonneg _)

theorem time_lower (p : Data) (h : Signed p) : p.Z*(1-1/p.P)≤1-p.alpha^2 := by
  have e := time_partial p h
  rw [terminal_time p h] at e
  have summ : p.Z*(1/p.P-1)=∑z∈p.earlier,p.Z/(p.Z-z)*p.gramPole z 0 0 := by
    rw [e,add_sub_cancel_left,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have inf := congrArg (fun A : M => A 0 0) (finite_moment p h)
  change (∑z∈p.earlier,p.gramPole z) 0 0=p.alpha^2-1 at inf
  rw [Matrix.sum_apply] at inf
  have le : (∑ z∈p.earlier,p.gramPole z 0 0)≤∑ z∈p.earlier,p.Z/(p.Z-z)*p.gramPole z 0 0 := by
    apply Finset.sum_le_sum
    intro z hz
    by_cases ez : z=0
    · subst z;simp [(canonical_positive p h).2.1.ne']
    · have ratio : 1≤p.Z/(p.Z-z) := (le_div_iff₀ (sub_pos.mpr (before_lt_terminal p h hz))).2
        (by linarith [earlier_nonneg p h hz])
      exact le_mul_of_one_le_left (positive_time_pole p h hz ez) ratio
  rw [inf,←summ] at le
  linarith

theorem time_length_bound (p : Data) (h : Signed p) : (p.h+p.S)/(1+p.S)≤1-p.alpha^2 := by
  have pos := canonical_positive p h
  have den : 0<1+p.S := by linarith [pos.1]
  have inv : 1/p.P≤p.S/(1+p.S) := by
    calc
      _≤1/(1+1/p.S) := one_div_le_one_div_of_le (by linarith [one_div_pos.mpr pos.1]) (pressure_lower p h).1
      _= _ := (div_eq_div_iff (by linarith [one_div_pos.mpr pos.1] : 1+1/p.S≠0) den.ne').2
        (by field_simp [pos.1.ne'];ring)
  have ratio : 1-p.S/(1+p.S)=1/(1+p.S) := by field_simp [den.ne'];ring
  rw [←(upper_positions p).2,div_eq_mul_one_div,←ratio]
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left inv 1) pos.2.1.le) (time_lower p h)

#print axioms terminal_time
#print axioms time_partial
#print axioms time_length_bound
end
end VacuumBlackHoles.SameSide.Chain
