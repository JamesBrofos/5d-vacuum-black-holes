import VacuumBlackHoles.FiveRodCornerLimit

/-! The physical nonextremal Myers–Perry double deletion and the rescaled
original corner equations used as the two finite rods shrink. -/

namespace VacuumBlackHoles.FiveRod.DoubleCollapse
noncomputable section
open CornerSpatial Filter
open scoped Topology

def myersPerry (w v : ℝ) : Data :=
  ⟨⟨0,0,0,w*(1-v^2)/(1-w^2*v^2),v*(1-w^2)/(1-w^2*v^2),w,v⟩,0,0,0⟩
def pc (p : Data) (y : ℝ) (u : Vec) := pr p y u/y
def qc (n : ℝ) (p : Data) (y : ℝ) (u : Vec) := qr n p y u/y
def spatialForm (n : ℝ) (p : Data) (y : ℝ) (u v : Vec) := bilinear n p y u v/y
def pressureScale (p : Data) := S p+1+p.j2*leftTime p/(Z p)
def innerRatio (p : Data) := X p/p.lamD
def outerRatio (p : Data) := X p/S p
def r (n : ℝ) (p : Data) := 2*residue n p .E .DE
def u (n : ℝ) (p : Data) := 2*residue n p .R .ER

theorem physical_block (w v : ℝ) (hw : w^2<1) (hv : v^2<1) (n : ℝ) :
    let z := myersPerry w v
    0<z.h ∧ pressureScale z = 1/(1-v^2) ∧
    pc z z.h (D n)-pc z z.h (E n) = 1/(1-w^2) ∧
    (∀ a : Vec, qc n z z.h a = a.2*((1-w^2)/(1-v^2))) ∧
    (∀ a b : Vec, spatialForm n z z.h a b = a.2*b.2*((1-w^2)/(1-v^2))) := by
  dsimp only
  have ha : 0<1-w^2 := by linarith
  have hb : 0<1-v^2 := by linarith
  have hc : 0<1-w^2*v^2 := by nlinarith [mul_nonneg ha.le (sq_nonneg v)]
  have hl : (myersPerry w v).h = (1-w^2)*(1-v^2)/(1-w^2*v^2) := by
    unfold myersPerry Data.h lamH
    dsimp
    field_simp [hc.ne']
    ring
  have hi : 0<(myersPerry w v).h := by rw [hl]; positivity
  refine ⟨hi, ?_, ?_, ?_, ?_⟩
  · have zr : Z (myersPerry w v) = (myersPerry w v).h := by simp [Z,Y,myersPerry]
    have sr : S (myersPerry w v) = 0 := by simp [S,myersPerry]
    rw [pressureScale,zr,sr,hl]
    simp only [myersPerry,leftTime,sub_zero,zero_add]
    field_simp [ha.ne',hb.ne',hc.ne']
    ring_nf
    field_simp [show 1-v^2*w^2≠0 by rw [mul_comm]; exact hc.ne']
    ring
  all_goals
    try intro a
    try intro b
    simp only [pc,qc,spatialForm,bilinear,qr,pr,H1,timeTerm,
      Z,Y,D,E,hl]
    dsimp [myersPerry]
    try simp
    field_simp [ha.ne',hb.ne',hc.ne']
    ring

theorem two_spin_control :
    (myersPerry (1/3) (-1/2)).h = 24/35 ∧
    qc 0 (myersPerry (1/3) (-1/2)) (24/35) (D 0) = 32/27 ∧
    pc (myersPerry (1/3) (-1/2)) (24/35) R = 9/8 := by
  norm_num [myersPerry,Data.h,lamH,qc,pc,pr,qr,H1,timeTerm,D,R]

theorem actual_relations (n : ℝ) (p : Data) (d : SignedCorners n p) :
    0<spatialForm n p (Y p) (E n) (E n)-innerRatio p*spatialForm n p (Y p) (D n) (E n) ∧
    (qc n p (Z p) (E n)-outerRatio p*qc n p (Z p) (D n))*u n p =
      (p.e/S p)*pressureScale p ∧
    r n p*u n p = r n p*((p.e/S p)*pc p (Z p) (D n))+
      (r n p-(innerRatio p*pc p (Y p) (D n)-pc p (Y p) (E n)))*
        (outerRatio p*pc p (Z p) (D n)-pc p (Z p) (E n)) := by
  have hd := d.inner
  have he := d.outer
  have hy : 0<Y p := add_pos d.horizon hd
  have hg : 0<S p := add_pos hd he
  have hz : 0<Z p := add_pos hy he
  have hz' : p.h+S p=Z p := by unfold Z Y S; ring
  have de : other p .DE (endpoint p .DE) = -(p.lamD*p.e*Y p) := by simp [other,endpoint,Y]; ring
  have er : other p .ER (endpoint p .ER) = p.e*S p*Z p := by simp [other,endpoint,Z,Y,S];ring
  have i := (inner_entries n p).2.1
  have o := (outer_entries n p).1
  unfold top at i o
  have lin : bilinear n p (Y p) (lambda n p p.lamD) (E n) =
      p.lamD*bilinear n p (Y p) (E n) (E n)-X p*bilinear n p (Y p) (D n) (E n) := by
    unfold bilinear qr pr lambda D E; dsimp; ring
  have lout : qr n p (Z p) (lambda n p (S p)) =
      S p*qr n p (Z p) (E n)-X p*qr n p (Z p) (D n) := by
    unfold qr lambda D E; dsimp; ring
  have H := d.eMinus
  change 0 < numerator n p .E (endpoint p .DE) 2 2 / (2*other p .DE (endpoint p .DE)) at H
  rw [i, de, mul_neg, neg_div_neg_eq] at H
  have hl : 0<bilinear n p (Y p) (lambda n p p.lamD) (E n) := by
    rcases (div_pos_iff.mp H) with h | h
    · exact h.1
    · exfalso; linarith [mul_pos (by norm_num : (0:ℝ)<2) (mul_pos (mul_pos hd he) hy)]
  have oprod := (corner_products_of_spectral_symmetry n p d.horizon hd he d.symmetry).2
  change (-2*(numerator n p .E (endpoint p .ER) 2 2/(2*other p .ER (endpoint p .ER))))*u n p = _ at oprod
  rw [o,er] at oprod
  have pp : S p*cornerPressure p (S p)=pressureScale p := by
    unfold cornerPressure pressureScale; rw [hz'];field_simp [hg.ne',hz.ne']
  have q (s : ℝ) (hs : 0<s) (y : ℝ) (h : p.h+s=y) (hy' : 0<y) :
      cornerQ n p s = (X p/s)*pc p y (D n)-pc p y (E n) := by
    unfold cornerQ pc pr lambda D E
    rw [h]; dsimp; field_simp [hs.ne',hy'.ne'];ring
  refine ⟨?_,?_,?_⟩
  · unfold spatialForm innerRatio
    field_simp [hd.ne', hy.ne']
    linarith only [lin,hl]
  · unfold qc outerRatio
    rw [← pp]
    field_simp [hg.ne',hz.ne',he.ne'] at oprod ⊢
    rw [lout] at oprod
    linear_combination oprod
  · have hc := corner_coupling_of_spectral_symmetry n p d.horizon hd he d.symmetry
    rw [q _ hd _ rfl hy,q _ hg _ hz' hz] at hc
    have shift : cornerShift n p = p.e/S p*pc p (Z p) (D n) := by
      unfold cornerShift pc; ring
    simpa only [shift,innerRatio,outerRatio,r,u,Y] using hc

#print axioms physical_block
#print axioms actual_relations
#print axioms two_spin_control
end
end VacuumBlackHoles.FiveRod.DoubleCollapse
