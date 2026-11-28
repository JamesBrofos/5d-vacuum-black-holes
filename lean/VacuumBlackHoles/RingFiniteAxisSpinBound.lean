import VacuumBlackHoles.RingFiniteAxisSpinMoment
import VacuumBlackHoles.RingReversalSigned
import VacuumBlackHoles.RingSplitSpinWeightedSums

/-! Distance-weighted restriction of the mixed spin moment of each finite
axis on the left of the horizon. All earlier lower spatial poles are kept. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
noncomputable section
open Matrix SameSide GeneralTransfer HorizonRow ReturningRow Spin Finset
open scoped Matrix

def active (d : GeneralTransfer.Data) (p : ℕ) := (range (d.firstPart.length+1)).filter (p≤·)
def axisTimeMass (d : GeneralTransfer.Data) (p : ℕ) := ∑i∈active d p,distance d i*timeWeight d i
def pastTime (d : GeneralTransfer.Data) (p : ℕ) := 1+∑i∈range p,timeWeight d i
def axisConstant (d : GeneralTransfer.Data) (p : ℕ) := (rodAt d p).inv 2 2^2-(rodAt d p).inv 2 1^2+
  ∑i∈range p,lowerWeight d i*(lowerCol d i p 2)^2

private theorem cauchy_head (S : Finset ℕ) (o : ℕ) (out : o∉S) (a b f : ℕ→ℝ)
    (A B F : ℝ) (ap : 0≤A) (bp : 0≤B) (head : F^2≤A*B)
    (na : ∀i∈S,0≤a i) (nb : ∀i∈S,0≤b i) (tail : ∀i∈S,(f i)^2≤a i*b i) :
    (F+∑i∈S,f i)^2≤(A+∑i∈S,a i)*(B+∑i∈S,b i):=by
  let extend (v : ℝ) (g : ℕ→ℝ) (i : ℕ):=if i=o then v else g i
  have pos (v : ℝ) (g : ℕ→ℝ) (hv : 0≤v) (hg : ∀i∈S,0≤g i) (i : ℕ) (hi : i∈insert o S) :
      0≤extend v g i:=by
    rcases mem_insert.mp hi with rfl|hm
    · simpa [extend] using hv
    · simpa [extend,show i≠o from fun e=>out (e ▸ hm)] using hg i hm
  have each (i : ℕ) (hi : i∈insert o S) : extend F f i^2≤extend A a i*extend B b i:=by
    rcases mem_insert.mp hi with rfl|hm
    · simpa [extend] using head
    · simpa [extend,show i≠o from fun e=>out (e ▸ hm)] using tail i hm
  have C:=sum_sq_le_sum_mul_sum_of_sq_le_mul (insert o S) (pos A a ap na) (pos B b bp nb) each
  have added (v : ℝ) (g : ℕ→ℝ) : (∑i∈insert o S,extend v g i)=v+∑i∈S,g i:=by
    rw [sum_insert out,show extend v g o=v by simp [extend]]
    congr 1
    exact sum_congr rfl fun i hi=>by simp [extend,show i≠o from fun e=>out (e ▸ hi)]
  rwa [added,added,added] at C

theorem finite_axis_spin_bound (d : GeneralTransfer.Data) (h : Signed d) (pre : List R) (a : R) (rest : List R)
    (eq : d.leftAxes=pre++a::rest) :
    let p:=pre.length+1
    let U:=axisTimeMass d p
    let D:=pastTime d p
    let C:=axisConstant d p
    0<D ∧ 0≤C ∧ (momentum d a)^2≤C*(U^2/D+∑i∈active d p,(distance d i)^2*timeWeight d i) ∧
      C*(U^2/D+∑i∈active d p,(distance d i)^2*timeWeight d i)≤C*U*(U/D+distance d p):=by
  let p:=pre.length+1
  let N:=d.firstPart.length
  let H:=N+1
  let S:=range d.corners.length
  let I:=active d p
  let V:=S.erase H
  let w:=upperWeight d
  let t:=fun i=>upperCol d i 0 0
  let b:=fun i=>upperCol d i p 2
  let D:=pastTime d p
  let C:=axisConstant d p
  let U:=axisTimeMass d p
  let J:=momentum d a
  have pN : p≤N:=by simp [p,N,firstPart_length,eq]
  have hn : H<d.corners.length:=horizon_index_lt d
  have top : p<d.corners.length:=by omega
  have rod : rodAt d p=a:=by
    change ((d.finite++[d.right]).getD pre.length d.L)=_
    simp [GeneralTransfer.Data.finite,eq,List.append_assoc]
  have ax : Axial (rodAt d p).toFrame:=rod ▸ (h.axes a (by simp [GeneralTransfer.Data.axes,eq])).frame
  have hs : H∈S:=mem_range.mpr hn
  have subset : I⊆S:=fun i hi=>mem_range.mpr (by have v:=mem_range.mp (mem_filter.mp hi).1;omega)
  have posV (i : ℕ) (hi : i∈V) : 0≤w i :=(ordinary_weight End.left d h i
    (mem_range.mp (mem_of_mem_erase hi)) (ne_of_mem_erase hi)).le
  have posI (i : ℕ) (hi : i∈I) : 0≤w i:=by
    have x:=mem_range.mp (mem_filter.mp hi).1
    exact posV i (mem_erase.mpr ⟨by dsimp [H,N];omega,subset hi⟩)
  have nonD : 0<D:=by
    apply zero_lt_one.trans_le (le_add_of_nonneg_right (sum_nonneg ?_))
    intro i hi
    have n:=mem_range.mp hi
    apply mul_nonneg _ (sq_nonneg _)
    exact posV i (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩)
  obtain ⟨mix,spin⟩:=finite_spin_moment d h pre a rest eq
  have tt:=(exterior_moments End.left d h).1
  change (∑i∈S,w i*(t i)^2)= -1 at tt
  change (∑i∈S,w i*t i*b i)=0 at mix
  change (∑i∈S,distance d i*(w i*t i*b i))=J at spin
  have angular:=axial_pair_sum d h (le_refl p) top.le ax ax
  have low (i : ℕ) (hi : i∈S) (off : i∉range p) :
      lowerWeight d i*(lowerCol d i p 2)^2=0:=by
    rw [lower_outside d i p 2 (by simpa using off)];ring
  have inc : range p⊆S:=fun _ hi=>mem_range.mpr ((mem_range.mp hi).trans_le top.le)
  have reduce:=sum_subset inc low
  have diag : (∑i∈S,w i*(b i)^2)=C:=by
    simp only [HorizonRow.pair,←sq,sum_sub_distrib] at angular
    dsimp only [C,axisConstant]
    rw [reduce]
    linarith only [angular]
  have piv : t H≠0:=by
    have col : t H=d.leftPivot:=left_horizon_col d
    obtain ⟨lb,rb⟩:=exterior_time_bounds d h (original_poleMoment d h)
    have v:=(horizon_time_pivots d h lb rb).1
    intro z;rw [←col,z,mul_zero] at v;norm_num at v
  let k:=b H/t H
  let g:=fun i=>b i-k*t i
  have exc : g H=0:=by rw [show g H=b H-b H/t H*t H from rfl,div_mul_cancel₀ _ piv,sub_self]
  have schur : k^2+∑i∈V,w i*(g i)^2=C:=by
    have all : (∑i∈S,w i*(g i)^2)=C-k^2:=by
      calc
        _ = (∑i∈S,w i*(b i)^2)-2*k*(∑i∈S,w i*t i*b i)+k^2*∑i∈S,w i*(t i)^2:=by
          simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
          exact sum_congr rfl fun _ _=>by dsimp [g];ring
        _ = _:=by rw [mix,tt,diag];ring
    rw [←add_sum_erase _ _ hs,exc] at all
    change k^2+_=_;linarith only [all]
  have preZero (i : ℕ) (hi : i∈range p) : b i=0:=upper_outside d i p 2 (mem_range.mp hi)
  have preres : (∑i∈range p,w i*(g i)^2)=k^2*(∑i∈range p,timeWeight d i):=by
    rw [mul_sum];exact sum_congr rfl fun i hi=>by dsimp [g];rw [preZero i hi];dsimp [timeWeight,t,w];ring
  have dis: Disjoint (range p) I:=by
    rw [disjoint_left];intro i hi ii;exact (mem_range.mp hi).not_ge (mem_filter.mp ii).2
  have cover : range p∪I⊆V:=by
    intro i hi
    rcases mem_union.mp hi with old|live
    · have :=mem_range.mp old;exact mem_erase.mpr ⟨by omega,inc old⟩
    · have :=mem_range.mp (mem_filter.mp live).1
      exact mem_erase.mpr ⟨by dsimp [H,N];omega,subset live⟩
  have retain:=sum_le_sum_of_subset_of_nonneg cover (fun i hi _=>mul_nonneg (posV i hi) (sq_nonneg (g i)))
  rw [sum_union dis,preres] at retain
  have cap : D*k^2+∑i∈I,w i*(g i)^2≤C:=by
    dsimp only [D,pastTime];nlinarith only [retain,schur]
  have cp : 0≤C:=by rw [←schur];exact add_nonneg (sq_nonneg _) (sum_nonneg fun i hi=>mul_nonneg (posV i hi) (sq_nonneg _))
  have keep : (∑i∈I,distance d i*(w i*t i*b i))=J:=by
    apply (sum_subset subset ?_).trans spin
    intro i hi off
    by_cases early : i<p
    · rw [show b i=0 from upper_outside d i p 2 early];ring
    · have hiN : N < i :=by
        by_contra! lo
        exact off (mem_filter.mpr ⟨mem_range.mpr (by dsimp [N] at lo;omega),Nat.le_of_not_gt early⟩)
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hiN) with late|stage
      · have nil:=later_time_zero d h (mem_range.mp hi) late
        change _*(w i*upperCol d i 0 0*b i)=0;rw [nil];ring
      · have dst : distance d i=0:=by rw [←stage];simp [distance,N,node_horizon_upper,GeneralTransfer.Data.horizonUpper]
        rw [dst,zero_mul]
  let f:=fun i=>distance d i*w i*t i*g i
  let E:=∑i∈I,(distance d i)^2*timeWeight d i
  have read : k*U+∑i∈I,f i=J:=by
    rw [←keep]
    dsimp only [U,axisTimeMass];rw [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _=>by dsimp [f,g,w,t,timeWeight];ring
  have Hout : H∉I:=by simp [I,active,H,N]
  have ac:=cauchy_head I H Hout (fun i=>w i*(g i)^2) (fun i=>(distance d i)^2*timeWeight d i) f
    (D*k^2) (U^2/D) (k*U) (mul_nonneg nonD.le (sq_nonneg _)) (div_nonneg (sq_nonneg _) nonD.le)
    (le_of_eq (by field_simp [nonD.ne'])) (fun i hi=>mul_nonneg (posI i hi) (sq_nonneg _))
    (fun i hi=>mul_nonneg (sq_nonneg _) (mul_nonneg (posI i hi) (sq_nonneg _)))
    (fun i _=>le_of_eq (by dsimp [f,timeWeight,w,t];ring))
  rw [read] at ac
  have epos : 0≤E:=sum_nonneg fun i hi=>mul_nonneg (sq_nonneg _) (mul_nonneg (posI i hi) (sq_nonneg _))
  have reach : E≤U*distance d p:=by
    dsimp only [E,U,axisTimeMass]
    rw [sum_mul]
    apply sum_le_sum;intro i hi
    have pi:=(mem_filter.mp hi).2
    have inn:=mem_range.mp (mem_filter.mp hi).1
    have bound : distance d i≤distance d p:=by
      rcases lt_or_eq_of_le pi with lt|rfl
      · exact sub_le_sub_left (ordered d h _ _ (mem_range.mp (subset hi)) lt).le _
      · rfl
    have y : 0≤distance d i:=by
      apply sub_nonneg.mpr
      have ord:=ordered d h i H hn (by dsimp [H,N];omega)
      simpa [H,N,node_horizon_upper,GeneralTransfer.Data.horizonUpper] using ord.le
    have weight : 0≤timeWeight d i:=mul_nonneg (posI i hi) (sq_nonneg (t i))
    have chk:=mul_le_mul_of_nonneg_left bound (mul_nonneg y weight)
    linarith only [show distance d i*timeWeight d i*distance d i=distance d i^2*timeWeight d i by ring,chk]
  change 0<D ∧ 0≤C ∧ J^2≤C*(U^2/D+E) ∧ C*(U^2/D+E)≤C*U*(U/D+distance d p)
  exact ⟨nonD,cp,ac.trans (mul_le_mul_of_nonneg_right cap (add_nonneg (div_nonneg (sq_nonneg _) nonD.le) epos)),
    by convert mul_le_mul_of_nonneg_left (add_le_add_right reach (U^2/D)) cp using 1; ring⟩

private theorem right_chart (d : GeneralTransfer.Data) (pre : List R) (a : R) (rest : List R)
    (eq : d.rightAxes=pre++a::rest) :
    (Reversal.mirror d).leftAxes=rest.reverse.map Reversal.axis++Reversal.axis a::pre.reverse.map Reversal.axis:=by
  simp [Reversal.mirror,eq,List.reverse_append,List.reverse_cons,List.append_assoc]

private theorem right_momentum (d : GeneralTransfer.Data) (a : R) :
    momentum (Reversal.mirror d) (Reversal.axis a)=momentum d a:=by
  simp [momentum,Reversal.axis,Reversal.swap,Reversal.mirror,Matrix.mul_apply,Fin.sum_univ_three,add_comm]

/-- Both finite-axis moments on the right, with distances measured from that exterior. -/
theorem finite_right_spin_moment (d : GeneralTransfer.Data) (h : Signed d)
    (pre : List R) (a : R) (rest : List R) (eq : d.rightAxes=pre++a::rest) :
    let m:=Reversal.mirror d
    let p:=rest.length+1
    let f:=fun i=>upperWeight m i*upperCol m i 0 0*upperCol m i p 2
    (∑i∈range m.corners.length,f i)=0 ∧ (∑i∈range m.corners.length,distance m i*f i)=momentum d a:=by
  have Q:=finite_spin_moment (Reversal.mirror d) (Reversal.signed d h) _ _ _ (right_chart d pre a rest eq)
  simpa only [List.length_map,List.length_reverse,right_momentum,distance] using Q

/-- A right rod is read from its own exterior in the reflected chart. Its
projected angular momentum is the physical one in the original chart. -/
theorem finite_right_axis_spin_bound (d : GeneralTransfer.Data) (h : Signed d)
    (pre : List R) (a : R) (rest : List R) (eq : d.rightAxes=pre++a::rest) :
    let m:=Reversal.mirror d
    let p:=rest.length+1
    let U:=axisTimeMass m p
    let D:=pastTime m p
    let C:=axisConstant m p
    0<D ∧ 0≤C ∧ (momentum d a)^2≤C*(U^2/D+∑i∈active m p,(distance m i)^2*timeWeight m i) ∧
      C*(U^2/D+∑i∈active m p,(distance m i)^2*timeWeight m i)≤C*U*(U/D+distance m p):=by
  have Q:=finite_axis_spin_bound (Reversal.mirror d) (Reversal.signed d h) _ _ _ (right_chart d pre a rest eq)
  simpa only [List.length_map,List.length_reverse,right_momentum] using Q

#print axioms finite_right_spin_moment
#print axioms finite_right_axis_spin_bound
#print axioms finite_axis_spin_bound
end
end VacuumBlackHoles.GeneralGram.Indexed.ProjectedSpin
