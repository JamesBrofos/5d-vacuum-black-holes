import VacuumBlackHoles.RingReversalPaths

/-! Assemble the normalized exterior gauges, horizon and arbitrary axis frames
into one path. Both paths use the coordinates of the original native system. -/
namespace VacuumBlackHoles.GeneralTransfer.Reversal
noncomputable section
open SameSide Matrix
open scoped Matrix

def leftEnd (d : Data) : Pair := ofFlip d.L 0 (left_valid _)
def rightEnd (d : Data) : Pair := ofFlip d.right 0 (right_valid d)
def horizonPair (d : Data) : Pair := (ofFlip d.H d.H.upper (horizon_valid _)).permuted

@[simp] theorem horizon_old (d : Data) : (horizonPair d).old=d.H := rfl
@[simp] theorem horizon_new (d : Data) : (horizonPair d).newRod=(mirror d).H := by
  rw [mirror_horizon]
  change permute (flip d.H d.H.upper)=_
  rw [flip_axis _ rfl]

@[simp] theorem left_new (d : Data) : (leftEnd d).newRod=(mirror d).right := by
  change flip d.L 0=(mirror d).right
  simp [flip,axis,Data.L,leftRod,Data.right,mirror_jump,swap,Matrix.mul_apply,Fin.sum_univ_three]
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_three]
@[simp] theorem right_new (d : Data) : (rightEnd d).newRod=(mirror d).L := by
  change flip d.right 0=(mirror d).L
  change (⟨⟨swap*swap,swap*swap⟩,0,(0 : ℝ × ℝ)-(0,0),
    (0 : ℝ × ℝ)-(-d.totalJump 0 1,-d.totalJump 2 1)⟩ : R)=_
  rw [swap_sq]
  simp [Data.L,leftRod,mirror_jump,swap,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three]


def axisPairs (xs : List R) (h : ∀ a∈xs,Chain.NormalAxis a) : List Pair :=
  xs.attach.map (fun t => ofFlip t.val t.val.upper (h _ t.property).frame.valid)

@[simp] theorem axes_old (xs : List R) (h : ∀ a∈xs,Chain.NormalAxis a) :
    (axisPairs xs h).map Pair.old=xs := by simp [axisPairs,ofFlip]
@[simp] theorem axes_new (xs : List R) (h : ∀ a∈xs,Chain.NormalAxis a) :
    (axisPairs xs h).map Pair.newRod=xs.map axis := by
  simp only [axisPairs,List.map_map,Function.comp_def]
  have id (a : {x // x∈xs}) : (ofFlip a.val a.val.upper (h _ a.property).frame.valid).newRod=axis a.val :=
    flip_axis _ (h _ a.property).gauge
  simp [id]

def inside (d : Data) (h : Signed d) : List Pair :=
  axisPairs d.leftAxes (fun a ha => h.axes a (List.mem_append_left _ ha)) ++ horizonPair d ::
  axisPairs d.rightAxes (fun a ha => h.axes a (List.mem_append_right _ ha))

@[simp] theorem inside_old (d : Data) (h : Signed d) : (inside d h).map Pair.old=d.finite := by
  simp [inside,Data.finite]
@[simp] theorem inside_new (d : Data) (h : Signed d) :
    ((inside d h).map Pair.newRod).reverse=(mirror d).finite := by
  simp [inside,Data.finite,mirror,List.map_reverse,List.append_assoc]

def trace (Z z : ℝ) (a : Pair) (xs : List Pair) (b : Pair) : Path Z a b :=
  match xs with
  | [] => .cons z (.nil b)
  | t::ts => .cons z (trace Z (z+t.old.length) t ts b)

theorem trace_old (Z z : ℝ) (a : Pair) (xs : List Pair) (b : Pair) :
    (trace Z z a xs b).old=junctions z a.old (xs.map Pair.old++[b.old]) := by
  induction xs generalizing z a with
  | nil => rfl
  | cons t ts ih => simp [trace,Path.old,junctions,ih]

def lengthSum (xs : List Pair) : ℝ := (xs.map (fun p => p.old.length)).sum

theorem trace_back (Z z : ℝ) (a : Pair) (xs : List Pair) (b : Pair) :
    (trace Z z a xs b).back.reverse=
      junctions (Z-z-lengthSum xs) b.newRod ((xs.map Pair.newRod).reverse++[a.newRod]) := by
  induction xs generalizing z a with
  | nil => simp [trace,Path.back,junctions,lengthSum]
  | cons t ts ih =>
    let rs := (ts.map Pair.newRod).reverse
    let u := Z-(z+t.old.length)-lengthSum ts
    have eu : Z-z-lengthSum (t::ts)=u := by simp [u,lengthSum];ring
    have ey : Chain.lastY u (rs++[t.newRod])=Z-z := by
      simp [rs,Chain.lastY_value,u,lengthSum,List.map_reverse,List.map_map,Function.comp_def,
        Pair.len]
      ring
    have er : Chain.lastRod b.newRod (rs++[t.newRod])=t.newRod := by
      simp [Chain.lastRod_append,Chain.lastRod]
    simp only [trace,Path.back,List.reverse_cons,ih,List.map_cons,eu]
    change junctions u b.newRod (rs++[t.newRod])++[_]=junctions u b.newRod ((rs++[t.newRod])++[a.newRod])
    rw [Chain.junctions_append _ _ (rs++[t.newRod]),er,ey]
    rfl

def path (d : Data) (h : Signed d) := trace d.Z 0 (leftEnd d) (inside d h) (rightEnd d)

@[simp] theorem path_old (d : Data) (h : Signed d) : (path d h).old=d.corners := by
  simp [path,trace_old,Data.corners,leftEnd,rightEnd,ofFlip]
@[simp] theorem path_new (d : Data) (h : Signed d) : (path d h).back.reverse=(mirror d).corners := by
  have len : lengthSum (inside d h)=d.Z := by
    simp [lengthSum,←Function.comp_def Rod.length Pair.old,←List.map_map,Data.Z,Chain.lastY_value]
  rw [path,trace_back,len,sub_zero,sub_self,inside_new,right_new,left_new,Data.corners]

theorem sites (d : Data) : (mirror d).A=d.Z-d.B ∧ (mirror d).B=d.Z-d.A := by
  simp only [Data.A,Data.B,Data.Z,Chain.lastY_value,Data.finite,List.map_append,
    List.sum_append,List.map_cons,List.sum_cons,mirror,List.map_map,Function.comp_def,axis,
    List.map_reverse,List.sum_reverse,zero_add]
  change _ ∧ _+ (mirror d).h=_
  change (d.rightAxes.map Rod.length).sum=(_+(d.h+_))-(_+d.h) ∧ _+ (mirror d).h=_
  rw [mirror_h]
  constructor <;> ring_nf
  rfl

end
end VacuumBlackHoles.GeneralTransfer.Reversal
