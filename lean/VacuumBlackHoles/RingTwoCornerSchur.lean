import VacuumBlackHoles.RingReturnAngularBudgets
import VacuumBlackHoles.RingFirstInteriorPressure

/-! The two ordinary time readings and the two exterior-facing angular
rows before the horizon. All remaining signed native residues are retained
until the unique upper horizon time pivot is eliminated. -/
namespace VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
noncomputable section
open GeneralTransfer SameSide Spin ProjectedSpin Finset ReturningRow

/-- Ratios of original residue-column components, in the native first-axis
frame. The spatial reading carries the sign of the left exterior component. -/
def firstSpatialJump (d : GeneralTransfer.Data) := -upperCol d 1 0 2
def firstInteriorTime (d : GeneralTransfer.Data) := upperCol d 1 0 0

private theorem three_cauchy {P r : ℝ} (pp : 0 < P) (rp : 0 < r) (k t g h u v : ℝ) :
    (t*k+u*g+v*h)^2 ≤ (t^2+u^2/P+v^2/r)*(k^2+P*g^2+r*h^2) := by
  apply (mul_le_mul_iff_right₀ (mul_pos pp rp)).mp
  have clear : P*r*((t^2+u^2/P+v^2/r)*(k^2+P*g^2+r*h^2)-(t*k+u*g+v*h)^2)=
      r*(P*t*g-u*k)^2+P*(r*t*h-v*k)^2+(P*v*g-r*u*h)^2 := by
    field_simp;ring
  nlinarith only [clear,mul_nonneg rp.le (sq_nonneg (P*t*g-u*k)),
    mul_nonneg pp.le (sq_nonneg (r*t*h-v*k)),sq_nonneg (P*v*g-r*u*h)]

private theorem two_pole_projection (S : Finset ℕ) (H : ℕ) (w t a : ℕ → ℝ) (D : ℝ)
    (hH : H∈S) (sub : ({0,1} : Finset ℕ)⊆S.erase H) (pos : ∀ i∈S.erase H, 0≤w i)
    (p : 0 < w 0) (r : 0 < w 1)
    (tt : (∑ i∈S, w i*(t i)^2)= -1) (ta : (∑ i∈S,w i*t i*a i)=0)
    (aa : (∑ i∈S,w i*(a i)^2)=D) (u v : ℝ) :
    (u*a 0+v*a 1)^2 ≤
      ((u*t 0+v*t 1)^2+u^2/w 0+v^2/w 1)*D := by
  have inv : t H≠0 := by
    intro z
    have good := sum_nonneg (s:=S.erase H) (fun i hi => mul_nonneg (pos i hi) (sq_nonneg (t i)))
    rw [←add_sum_erase _ _ hH,z,zero_pow (by decide : 2≠0),mul_zero,zero_add] at tt
    linarith only [good,tt]
  let k := a H/t H
  let g := fun i => a i-k*t i
  have hz : g H=0 := by simp [g,k,inv]
  have all : (∑ i∈S, w i*(g i)^2)=D-k^2 := by
    calc _ = (∑ i∈S,w i*(a i)^2)-2*k*(∑ i∈S,w i*t i*a i)+k^2*(∑ i∈S,w i*(t i)^2) := by
               simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
               exact sum_congr rfl fun i _ => by dsimp [g];ring
         _ = _ := by rw [tt,ta,aa];ring
  rw [←add_sum_erase _ _ hH,hz,zero_pow (by decide : 2≠0),mul_zero,zero_add] at all
  have keep := sum_le_sum_of_subset_of_nonneg (f:=fun i => w i*(g i)^2) sub
    (fun i hi _ => mul_nonneg (pos i hi) (sq_nonneg (g i)))
  simp only [sum_insert (by decide : (0:ℕ)∉({1} : Finset ℕ)),sum_singleton,all] at keep
  have bound : k^2+w 0*(g 0)^2+w 1*(g 1)^2≤D := by linarith only [keep]
  have times : 0≤(u*t 0+v*t 1)^2+u^2/w 0+v^2/w 1 := by positivity
  have main := (three_cauchy p r k (u*t 0+v*t 1) (g 0) (g 1) u v).trans
    (mul_le_mul_of_nonneg_left bound times)
  convert main using 1
  dsimp only [g];ring

private theorem first_row_moments (d : GeneralTransfer.Data) (h : Signed d) (left : 0 < d.leftAxes.length)
    (unit : ((rodAt d 1).inv 2 1)^2=1) (x y : ℝ) :
    let S := range d.corners.length
    let w := upperWeight d
    let t := fun i => upperCol d i 0 0
    let f := fun i => x*upperCol d i 0 2+y*upperCol d i 1 2
    (∑ i∈S,w i*t i*f i)=0 ∧
    (∑ i∈S,w i*(f i)^2)=(x+(rodAt d 1).inv 2 2*y)^2+(lowerWeight d 0-1)*y^2 := by
  let S := range d.corners.length
  let w := upperWeight d
  let t := fun i => upperCol d i 0 0
  let L := fun i => upperCol d i 0 2
  let A := fun i => upperCol d i 1 2
  let a := (rodAt d 1).inv 2 2
  have ex := exterior_moments End.left d h
  have tm : (∑ i∈S,w i*t i*L i)=0 := ex.2.1
  have lm : (∑ i∈S,w i*(L i)^2)=1 := ex.2.2
  obtain ⟨v,tail,order⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp left)
  have fm : (∑ i∈S,w i*t i*A i)=0 := (finite_spin_moment d h [] v tail (by simpa using order)).1
  have top : 1 < d.corners.length := by rw [corner_count];omega
  have ax := first_axis_axial d h left
  have lx : Axial (rodAt d 0).toFrame := (exterior_axial d).1
  have cross := axial_pair_sum d h (a:=0) (b:=1) (by decide) top.le lx ax
  have own := axial_pair_sum d h (a:=1) (b:=1) le_rfl top.le ax ax
  have first (i : ℕ) : lowerCol d i 0 2=0 := lower_outside d i 0 2 (Nat.zero_le _)
  have normA : (∑ i∈S,lowerWeight d i*(lowerCol d i 1 2)^2)=lowerWeight d 0 := by
    rw [sum_eq_single 0]
    · rw [lower_own d h 0 (by omega)];ring
    · intro i _ neq; simp [lower_outside d i 1 2 (Nat.pos_of_ne_zero neq)]
    · exact fun off => (off (mem_range.mpr (by omega))).elim
  have la : (∑ i∈S,w i*(L i*A i))=a := by
    simp only [HorizonRow.pair,first,zero_mul,mul_zero,zero_sub,sum_neg_distrib,rodAt_left] at cross
    change -(∑ i∈S,w i*(L i*A i))=0*(rodAt d 1).inv 2 1-1*a at cross
    linarith only [cross]
  have aa : (∑ i∈S,w i*(A i)^2)=lowerWeight d 0-1+a^2 := by
    simp only [HorizonRow.pair,←sq,sum_sub_distrib,unit] at own
    change (∑ i∈S,lowerWeight d i*(lowerCol d i 1 2)^2)-(∑ i∈S,w i*(A i)^2)=1-a^2 at own
    rw [normA] at own
    linarith only [own]
  constructor
  · calc (∑ i∈S,w i*t i*(x*L i+y*A i))=x*(∑ i∈S,w i*t i*L i)+y*(∑ i∈S,w i*t i*A i) := by
           simp only [mul_sum,←sum_add_distrib]
           exact sum_congr rfl fun i _ => by ring
         _ = _ := by rw [tm,fm];ring
  · calc (∑ i∈S,w i*(x*L i+y*A i)^2)=x^2*(∑ i∈S,w i*(L i)^2)+
          2*x*y*(∑ i∈S,w i*(L i*A i))+y^2*(∑ i∈S,w i*(A i)^2) := by
           simp only [mul_sum,←sum_add_distrib]
           exact sum_congr rfl fun i _ => by ring
         _ = _ := by rw [lm,la,aa];change _=(x+a*y)^2+_*y^2;ring

set_option maxHeartbeats 500000 in
/-- The full two-node Schur inequality in either sign of the first
primitive generator. Its probes may be chosen after reading both time ratios. -/
theorem two_corner_schur_nonempty (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 0 < d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (u v : ℝ) :
    let P := upperWeight d 0
    let r := upperWeight d 1
    let a := (rodAt d 1).inv 2 2
    let b := u-firstSpatialJump d*v
    b^2+(v-a*b)^2/(P-1) ≤
      (u*d.L.upper.1+v*firstInteriorTime d)^2+u^2/P+v^2/r := by
  let S := range d.corners.length
  let H := d.firstPart.length+1
  let P := upperWeight d 0
  let r := upperWeight d 1
  let a := (rodAt d 1).inv 2 2
  let z := firstSpatialJump d
  let b := u-z*v
  let y := (v-a*b)/(P-1)
  let x := b-a*y
  let ang := fun i => x*upperCol d i 0 2+y*upperCol d i 1 2
  let D := b^2+(v-a*b)^2/(P-1)
  let C := (u*d.L.upper.1+v*firstInteriorTime d)^2+u^2/P+v^2/r
  obtain ⟨lu,ru⟩ := split_lattice_units d lat (by omega) right
  obtain ⟨lb,rb⟩ := extreme_balances d h bal (by omega) right
  have pg := (split_pressure_squares d h (by omega) right lu ru lb rb).2.2.1
  have ppos : 0 < P := zero_lt_one.trans pg
  have rpos : 0 < r := ordinary_weight End.left d h 1 (by rw [corner_count];omega)
    (by change 1≠d.firstPart.length+1;rw [firstPart_length];omega)
  have pp : 0 < P-1 := sub_pos.mpr pg
  have tt := (exterior_moments End.left d h).1
  obtain ⟨ta,aa⟩ := first_row_moments d h (by omega) lu x y
  have norm : (x+a*y)^2+(lowerWeight d 0-1)*y^2=D := by
    rw [←lb];dsimp only [D,x,y];field_simp;ring
  change (∑ i∈S,upperWeight d i*(ang i)^2)=_ at aa
  rw [norm] at aa
  have top : H < d.corners.length := horizon_index_lt d
  have low : 0 < d.firstPart.length := by rw [firstPart_length];omega
  have sel : ({0,1} : Finset ℕ)⊆S.erase H := by
    intro i hi
    rcases (show i=0 ∨ i=1 by simpa using hi) with rfl|rfl <;>
      exact mem_erase.mpr ⟨by dsimp only [H];omega, mem_range.mpr (by omega)⟩
  have proj := two_pole_projection S H (upperWeight d) (fun i => upperCol d i 0 0) ang D
    (mem_range.mpr top) sel (fun i hi => (ordinary_weight End.left d h i
      (mem_range.mp (mem_of_mem_erase hi)) (ne_of_mem_erase hi)).le)
    ppos rpos tt ta aa u v
  have f₀ : ang 0=x := by dsimp only [ang];rw [(initial_shift d h).2.1,upper_outside d 0 1 2 (by decide)];ring
  have f₁ : ang 1= -z*x+y := by
    dsimp only [ang,z,firstSpatialJump];rw [upper_own d h 1 (by omega)];ring
  have scaled : u*ang 0+v*ang 1=D := by
    rw [f₀,f₁];dsimp only [D,x,y,b];field_simp;ring
  rw [scaled,(initial_shift d h).1] at proj
  change D^2≤C*D at proj
  have dn : 0≤D := add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) pp.le)
  have cn : 0≤C := add_nonneg (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) ppos.le)) (div_nonneg (sq_nonneg _) rpos.le)
  change D≤C
  rcases dn.lt_or_eq with dp|zero
  · exact (mul_le_mul_iff_left₀ dp).mp (by simpa only [sq] using proj)
  · rw [←zero];exact cn

/-- On a left list with two finite axes, both selected nodes are ordinary. -/
theorem two_corner_schur (d : GeneralTransfer.Data) (h : Signed d) (lat : AdmissibleLattice d)
    (bal : d.Balanced) (left : 2≤d.leftAxes.length) (right : 0 < d.rightAxes.length)
    (u v : ℝ) :
    let P := upperWeight d 0
    let r := upperWeight d 1
    let a := (rodAt d 1).inv 2 2
    let b := u-firstSpatialJump d*v
    b^2+(v-a*b)^2/(P-1) ≤
      (u*d.L.upper.1+v*firstInteriorTime d)^2+u^2/P+v^2/r :=
  two_corner_schur_nonempty d h lat bal (by omega) right u v

#print axioms two_corner_schur_nonempty
#print axioms two_corner_schur
end
end VacuumBlackHoles.GeneralGram.Indexed.SpatialPeriod
