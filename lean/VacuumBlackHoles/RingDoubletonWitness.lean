import VacuumBlackHoles.RingFirstAxisReturn

/-! The exact signed eight-rod doubleton of
`https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/notes/ring-smaller-doubleton-classification.md`. Its two interior opposite
nodes have distinct, nonzero spatial readings in the two native rows. -/
namespace VacuumBlackHoles.GeneralTransfer.DoubletonWitness
noncomputable section
open SameSide Matrix GeneralGram.Indexed SpatialPeriod PublishedGeometry
open scoped Matrix

private def L : Frame ℝ := ⟨1,1⟩
private def Rf : Frame ℝ := ⟨!![1,0,0;0,0,1;0,1,0],!![1,0,0;0,0,1;0,1,0]⟩
private def axis (f : Frame ℝ) (s : ℝ) : R := ⟨f,s,(0,0),(0,0)⟩
private def a := axis Rf (2/7)
private def b := axis L (3/5)
private def c := axis L (1/4)
private def e := axis Rf (5/11)
private def f := axis L (2/9)
def data : GeneralTransfer.Data := ⟨0,0,0,0,[a,b],[c,e,f]⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem normal (g : Frame ℝ) (which : g=L ∨ g=Rf) (s : ℝ) (p : 0<s) : Chain.NormalAxis (axis g s) := by
  rcases which with rfl|rfl <;> refine ⟨?_,rfl,rfl,p⟩ <;> constructor
  all_goals first
    | (ext i j;fin_cases i <;> fin_cases j <;> norm_num [axis,L,Rf,Matrix.mul_apply,Fin.sum_univ_three])
    | norm_num [axis,L,Rf,upperTimeZero,lowerTimeZero,spatialDet]

private theorem normals (v : R) (hv : v∈data.axes) : Chain.NormalAxis v := by
  simp only [data,Data.axes,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl <;> apply normal <;> first | exact .inl rfl | exact .inr rfl | norm_num

private def k₀ : K := ⟨0,data.L,a⟩
private def k₁ : K := ⟨2/7,a,b⟩
private def k₂ : K := ⟨31/35,b,data.H⟩
private def k₃ : K := ⟨66/35,data.H,c⟩
private def k₄ : K := ⟨299/140,c,e⟩
private def k₅ : K := ⟨3989/1540,e,f⟩
private def k₆ : K := ⟨38981/13860,f,data.right⟩

private theorem nodes : data.corners=[k₀,k₁,k₂,k₃,k₄,k₅,k₆] := by
  norm_num [Data.corners,Data.finite,data,junctions,k₀,k₁,k₂,k₃,k₄,k₅,k₆,a,b,c,e,f,axis,
    Data.H,Data.charges,SameSide.Data.horizon,SameSide.Data.h]

private theorem ends : data.L = axis L 0 ∧ data.right = axis Rf 0 := by
  constructor <;> norm_num [data,Data.L,Data.right,Data.totalJump,Data.finite,Data.H,Data.charges,
    forwardJump,Chain.jump,Chain.jumpCore,SameSide.Data.horizon,SameSide.Data.h,leftRod,a,b,c,e,f,axis,L,Rf,
    Matrix.mul_apply,Fin.sum_univ_three]

private def blockEntry (k i : Fin 3) (y : ℝ) : ℝ := if i=k then y else -1
private def adjEntry (k i : Fin 3) (y : ℝ) : ℝ := if i=k then 1 else -y

private def Coordinate (r : R) (k : Fin 3) :=
  r.lower=(0,0) ∧ r.upper=(0,0) ∧ ∀ y : ℝ,
  r.block (0,0) y=diagonal (fun i => blockEntry k i y) ∧
  r.adj (0,0) y=diagonal (fun i => adjEntry k i y)

local macro "coordinate" : tactic => `(tactic|(
  refine ⟨rfl,rfl,fun y => ?_⟩
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [axis,L,Rf,data,Data.H,Data.charges,SameSide.Data.horizon,Frame.block,Frame.adj,
      adjCore,core,diagonal,adjEntry,blockEntry,Matrix.mul_apply,Fin.sum_univ_three]))

private theorem coordL (s : ℝ) : Coordinate (axis L s) 2 := by coordinate
private theorem coordR (s : ℝ) : Coordinate (axis Rf s) 1 := by coordinate
private theorem coordH : Coordinate data.H 0 := by coordinate

private def forwardValue (i j : Fin 3) (x y : ℝ) : M :=
  diagonal fun k => adjEntry i k (y-x)*blockEntry j k (y-x)
private def backwardValue (i j : Fin 3) (x y : ℝ) : M :=
  diagonal fun k => adjEntry j k (y-x)*blockEntry i k (y-x)

private theorem factors (p q : R) (i j : Fin 3) (x y : ℝ) (hp : Coordinate p i) (hq : Coordinate q j) :
    (⟨x,p,q⟩ : K).forward y=forwardValue i j x y ∧ (⟨x,p,q⟩ : K).backward y=backwardValue i j x y := by
  change p.adj p.upper (y-x)*q.block q.lower (y-x)=_ ∧ q.adj q.lower (y-x)*p.block p.upper (y-x)=_
  rw [hp.2.1,hq.1,(hp.2.2 _).2,(hq.2.2 _).1,(hq.2.2 _).2,(hp.2.2 _).1]
  simp only [diagonal_mul_diagonal,forwardValue,backwardValue,and_self]

private theorem exteriorForm : (infinityForm : M)=diagonal ![-1,1,-1] := by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [infinityForm,diagonal]

private theorem factors₀ (y : ℝ) : k₀.forward y=forwardValue 2 1 (0) y ∧
    k₀.backward y=backwardValue 2 1 (0) y :=
  factors _ _ _ _ _ _ (ends.1 ▸ coordL 0) (coordR _)
private theorem factors₁ (y : ℝ) : k₁.forward y=forwardValue 1 2 (2/7) y ∧
    k₁.backward y=backwardValue 1 2 (2/7) y :=
  factors _ _ _ _ _ _ (coordR _) (coordL _)
private theorem factors₂ (y : ℝ) : k₂.forward y=forwardValue 2 0 (31/35) y ∧
    k₂.backward y=backwardValue 2 0 (31/35) y :=
  factors _ _ _ _ _ _ (coordL _) (coordH)
private theorem factors₃ (y : ℝ) : k₃.forward y=forwardValue 0 2 (66/35) y ∧
    k₃.backward y=backwardValue 0 2 (66/35) y :=
  factors _ _ _ _ _ _ (coordH) (coordL _)
private theorem factors₄ (y : ℝ) : k₄.forward y=forwardValue 2 1 (299/140) y ∧
    k₄.backward y=backwardValue 2 1 (299/140) y :=
  factors _ _ _ _ _ _ (coordL _) (coordR _)
private theorem factors₅ (y : ℝ) : k₅.forward y=forwardValue 1 2 (3989/1540) y ∧
    k₅.backward y=backwardValue 1 2 (3989/1540) y :=
  factors _ _ _ _ _ _ (coordR _) (coordL _)
private theorem factors₆ (y : ℝ) : k₆.forward y=forwardValue 2 1 (38981/13860) y ∧
    k₆.backward y=backwardValue 2 1 (38981/13860) y :=
  factors _ _ _ _ _ _ (coordL _) (ends.2 ▸ coordR 0)

local macro "diagonal_products" : tactic => `(tactic|(
  simp only [forwardProduct,backwardProduct,List.reverse_cons,List.reverse_nil,List.map_append,List.map_cons,List.map_nil,
    List.prod_append,List.prod_cons,List.prod_nil,Matrix.one_mul,Matrix.mul_one,(factors₀ _).1,(factors₀ _).2,(factors₁ _).1,(factors₁ _).2,(factors₂ _).1,(factors₂ _).2,(factors₃ _).1,(factors₃ _).2,(factors₄ _).1,(factors₄ _).2,(factors₅ _).1,(factors₅ _).2,(factors₆ _).1,(factors₆ _).2,
    exteriorForm,forwardValue,backwardValue,diagonal_mul_diagonal,diagonal_transpose,Matrix.transpose_one]))

private theorem symmetry (y : ℝ) : (data.spectral y).IsSymm := by
  unfold Data.spectral
  rw [nodes]
  diagonal_products
  apply isSymm_diagonal

private theorem join_diagonal (F : M) (x y : Fin 3 → ℝ) :
    F*diagonal x*diagonal y=F*diagonal (fun i => x i*y i) := by rw [Matrix.mul_assoc,diagonal_mul_diagonal]

private theorem readL (s : ℝ) (v : Fin 3 → ℝ) :
    ((axis L s).inv*diagonal v*(axis L s).invᵀ) 2 2=v 2 := by
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal,axis,L,Fin.sum_univ_three]

private theorem readR (s : ℝ) (v : Fin 3 → ℝ) :
    ((axis Rf s).inv*diagonal v*(axis Rf s).invᵀ) 2 2=v 1 := by
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal,axis,Rf,Fin.sum_univ_three]

private theorem readH (v : Fin 3 → ℝ) :
    (data.H.inv*diagonal v*data.H.invᵀ) 2 2=v 0 := by
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal,Data.H,Data.charges,data,SameSide.Data.horizon,Fin.sum_univ_three]

local macro "original_rods" : tactic => `(tactic|(
  simp only [leftResidue,rightResidue,numerator,List.cons_append,List.nil_append]
  diagonal_products
  simp only [join_diagonal,k₀,k₁,k₂,k₃,k₄,k₅,k₆,ends.1,ends.2,a,b,c,e,f,Matrix.neg_apply,readL,readR,readH]
  norm_num [poleFactors,adjEntry,blockEntry]))

private def upper : Fin 7 → ℝ :=
  ![94778640/361314889,1295777/182520,5580/5341,-1,67275/17353,26026/59835,284678243/40394222]
private def lower : Fin 7 → ℝ :=
  ![11655319/1436040,486720/1295777,-1,9207/2569,17353/13455,4487625/806806,770462/2611727]

private theorem reading₀ : upperWeight data 0=94778640/361314889 ∧ lowerWeight data 0=11655319/1436040 := by
  have cuts : beforeAt data 0=[] ∧ nodeAt data 0=k₀ ∧ afterAt data 0=[k₁,k₂,k₃,k₄,k₅,k₆] := by
    simp [beforeAt,nodeAt,afterAt,nodes]
  rw [upperWeight,lowerWeight,cuts.1,cuts.2.1,cuts.2.2]
  constructor <;> original_rods

private theorem reading₁ : upperWeight data 1=1295777/182520 ∧ lowerWeight data 1=486720/1295777 := by
  have cuts : beforeAt data 1=[k₀] ∧ nodeAt data 1=k₁ ∧ afterAt data 1=[k₂,k₃,k₄,k₅,k₆] := by
    simp [beforeAt,nodeAt,afterAt,nodes]
  rw [upperWeight,lowerWeight,cuts.1,cuts.2.1,cuts.2.2]
  constructor <;> original_rods

private theorem reading₂ : upperWeight data 2=5580/5341 ∧ lowerWeight data 2=-1 := by
  have cuts : beforeAt data 2=[k₀,k₁] ∧ nodeAt data 2=k₂ ∧ afterAt data 2=[k₃,k₄,k₅,k₆] := by
    simp [beforeAt,nodeAt,afterAt,nodes]
  rw [upperWeight,lowerWeight,cuts.1,cuts.2.1,cuts.2.2]
  constructor <;> original_rods

private theorem reading₃ : upperWeight data 3=-1 ∧ lowerWeight data 3=9207/2569 := by
  have cuts : beforeAt data 3=[k₀,k₁,k₂] ∧ nodeAt data 3=k₃ ∧ afterAt data 3=[k₄,k₅,k₆] := by
    simp [beforeAt,nodeAt,afterAt,nodes]
  rw [upperWeight,lowerWeight,cuts.1,cuts.2.1,cuts.2.2]
  constructor <;> original_rods

private theorem reading₄ : upperWeight data 4=67275/17353 ∧ lowerWeight data 4=17353/13455 := by
  have cuts : beforeAt data 4=[k₀,k₁,k₂,k₃] ∧ nodeAt data 4=k₄ ∧ afterAt data 4=[k₅,k₆] := by
    simp [beforeAt,nodeAt,afterAt,nodes]
  rw [upperWeight,lowerWeight,cuts.1,cuts.2.1,cuts.2.2]
  constructor <;> original_rods

private theorem reading₅ : upperWeight data 5=26026/59835 ∧ lowerWeight data 5=4487625/806806 := by
  have cuts : beforeAt data 5=[k₀,k₁,k₂,k₃,k₄] ∧ nodeAt data 5=k₅ ∧ afterAt data 5=[k₆] := by
    simp [beforeAt,nodeAt,afterAt,nodes]
  rw [upperWeight,lowerWeight,cuts.1,cuts.2.1,cuts.2.2]
  constructor <;> original_rods

private theorem reading₆ : upperWeight data 6=284678243/40394222 ∧ lowerWeight data 6=770462/2611727 := by
  have cuts : beforeAt data 6=[k₀,k₁,k₂,k₃,k₄,k₅] ∧ nodeAt data 6=k₆ ∧ afterAt data 6=[] := by
    simp [beforeAt,nodeAt,afterAt,nodes]
  rw [upperWeight,lowerWeight,cuts.1,cuts.2.1,cuts.2.2]
  constructor <;> original_rods

private theorem readings (i : Fin 7) : upperWeight data i=upper i ∧ lowerWeight data i=lower i := by
  fin_cases i
  · exact reading₀
  · exact reading₁
  · exact reading₂
  · exact reading₃
  · exact reading₄
  · exact reading₅
  · exact reading₆

private theorem horizonSites : data.A=31/35 ∧ data.B=66/35 := by
  constructor <;> norm_num [Data.A,Data.B,data,a,b,axis,Chain.lastY,Data.h,Data.charges,SameSide.Data.h]

private theorem signs (i : Fin 7) :
    ((nodeAt data i).atY≠data.B → 0<upperWeight data i) ∧
    ((nodeAt data i).atY≠data.A → 0<lowerWeight data i) := by
  rw [(readings i).1,(readings i).2,horizonSites.1,horizonSites.2]
  fin_cases i <;> norm_num [upper,lower,nodeAt,nodes,k₀,k₁,k₂,k₃,k₄,k₅,k₆]

private theorem cut {p s : List K} {v : K} (eq : data.corners=p++v::s) :
    ∃ i : Fin 7, beforeAt data i=p ∧ nodeAt data i=v ∧ afterAt data i=s := by
  have len := congrArg List.length eq
  simp only [nodes,List.length_append,List.length_cons,List.length_nil] at len
  refine ⟨⟨p.length,by omega⟩,?_,?_,?_⟩
  · simp [beforeAt,eq]
  · simp [nodeAt,eq]
  · simp [afterAt,eq,List.drop_append]

private theorem signed : Signed data := by
  have head : data.firstPart.length=2 := rfl
  have hi := (weights_horizon_upper data).1
  have lo := (weights_horizon_lower data).2
  rw [head] at hi lo
  have hLower := (readings 2).2
  have hUpper := (readings 3).1
  change lowerWeight data 2 = -1 at hLower
  change upperWeight data 3 = -1 at hUpper
  refine ⟨by norm_num [Data.h,Data.charges,SameSide.Data.h,data],normals,symmetry,by linarith,by linarith,?_,?_⟩
  · intro p v s eq away
    obtain ⟨i,pre,atV,post⟩ := cut eq
    have pos := (signs i).1 (atV ▸ away)
    rw [upperWeight,pre,atV,post] at pos
    linarith
  · intro p v s eq away
    obtain ⟨i,pre,atV,post⟩ := cut eq
    have pos := (signs i).2 (atV ▸ away)
    rw [lowerWeight,pre,atV,post] at pos
    linarith

private theorem lattice : AdmissibleLattice data := by
  refine ⟨[rightExterior,leftExterior],[leftExterior,rightExterior,leftExterior],?_,?_,by decide,by decide⟩ <;>
    simp [data,a,b,c,e,f,axis,L,Rf,direction,PrimitiveAxis.vector,leftExterior,rightExterior]

private theorem component (c : ℝ) (v : Fin 3 → ℝ) :
    ((Rf.inv*(c • diagonal v)*Rf.basis)*ᵥnativeColumn (0,0)) 2=c*v 1 := by
  simp [Rf,nativeColumn,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.vecMul_apply_eq_sum,
    Fin.sum_univ_three]

/-- The two interior opposite nodes support distinct nonzero angular squares. -/
theorem opposite_readings :
    rightSquare data 4=11655/20033 ∧ firstSquare data 5=308000/18201807 := by
  have a₁ : rodAt data 1=a := rfl
  have a₇ : rodAt data 7=data.right := rodAt_end data
  have n₄ : nodeAt data 4=k₄ := by simp [nodeAt,nodes]
  have n₅ : nodeAt data 5=k₅ := by simp [nodeAt,nodes]
  have p₄ : between data 5 7=[k₅,k₆] := by simp [between,nodes]
  have p₅ : between data 1 5=[k₁,k₂,k₃,k₄] := by simp [between,nodes]
  have r : (lowerCol data 4 7 2)^2=(45/67:ℝ)^2 := by
    simp only [lowerCol,ite_eq_left (by decide : 4<7),n₄,show 4+1=5 by decide,p₄,a₇,toLater,backward]
    diagonal_products
    simp only [k₄,k₅,k₆,ends.2,e,axis,component]
    norm_num [poleFactors,adjEntry,blockEntry]
  have l : (upperCol data 5 1 2)^2=(100/507:ℝ)^2 := by
    simp only [upperCol,ite_eq_left (by decide : 1≤5),n₅,p₅,a₁,toEarlier,forward]
    diagonal_products
    simp only [k₁,k₂,k₃,k₄,k₅,a,e,axis,component]
    norm_num [poleFactors,adjEntry,blockEntry]
  change lowerWeight data 4*(lowerCol data 4 7 2)^2=_ ∧ upperWeight data 5*(upperCol data 5 1 2)^2=_
  rw [reading₄.2,reading₅.1,r,l]
  norm_num

/-- A native primitive index-zero datum with the smaller outer pivot at the
left doubleton and three genuine axes on the other side. The first gap is nonzero. -/
theorem control : Signed data ∧ AdmissibleLattice data ∧ data.index=0 ∧
    data.leftAxes.length=2 ∧ data.rightAxes.length=3 ∧
    upperWeight data 0 < lowerWeight data (lastRightSite data) ∧ ¬ data.Balanced := by
  have u := (readings 0).1
  have q := (readings 6).2
  change upperWeight data 0=94778640/361314889 at u
  change lowerWeight data 6=770462/2611727 at q
  refine ⟨signed,lattice,?_,rfl,rfl,?_,?_⟩
  · norm_num [Data.index,Data.leftNeighbor,Data.rightNeighbor,General.wedge,direction,Chain.lastRod,data,b,c,axis,L]
  · change upperWeight data 0<lowerWeight data 6
    rw [u,q]; norm_num
  · intro full
    have l := (readings 0).2
    change lowerWeight data 0=11655319/1436040 at l
    have gap := full _ _ _ (cutAt data 0 (by rw [nodes];decide))
      (by rw [horizonSites.1];norm_num [nodeAt,nodes,k₀])
      (by rw [horizonSites.2];norm_num [nodeAt,nodes,k₀])
    unfold upperWeight at u
    unfold lowerWeight at l
    linarith only [gap,u,l]

#print axioms opposite_readings
#print axioms control
end
end VacuumBlackHoles.GeneralTransfer.DoubletonWitness
