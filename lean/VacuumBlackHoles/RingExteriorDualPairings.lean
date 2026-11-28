import VacuumBlackHoles.RingFirstAxisDualRow

/-! The original mixed pairing of the left exterior and the first finite
axis is minus the right exterior angular pairing with its shifted time row.
The same identity holds at every ordinary residue, with its native weight. -/
namespace VacuumBlackHoles.GeneralTransfer.ExteriorDual
noncomputable section
open Matrix SameSide GeneralGram.Indexed Filter
open scoped Matrix Topology

theorem native_pairings (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1])
    {y : ℝ} (hy : y∉d.nodes) :
    let F := leftForm d y
    let R := rightForm d y
    let M := mixed [] (d.corners.drop 2) d.L a y
    let A := mixed (beforeAt d 2) (d.corners.drop 2) a a y
    F 0 0*F 2 2=(F 0 2)^2-R 2 2 ∧
    M 2 2= -(R 2 2+d.w1*R 0 2) ∧
    A 2 2=d.w1^2-F 0 0*(R 2 2+2*d.w1*R 0 2+d.w1^2*R 0 0) := by
  let l := beforeAt d 2
  let r := d.corners.drop 2
  let T := toLater a d.L l y
  let F := leftForm d y
  let W := mixed [] r d.L a y
  have source : d.corners=l++r := (List.take_append_drop _ _).symm
  have cut : d.corners=[]++l++r := source
  have frame := (h.axes a (by simp [GeneralTransfer.Data.axes,order])).frame.valid
  have valid := (valid_parts d h [] l r cut).2.1
  have non := (outside_parts d [] l r cut hy).2.1
  have inv := path_inverse l d.L a y (left_valid _) frame valid non
  have raw := earlier_self [] l r d.L a y frame
  change mixed [] (l++r) d.L d.L y=W*(toEarlier d.L a l y)ᵀ at raw
  rw [←source] at raw
  have link : W=F*Tᵀ := by
    rw [show F=W*(toEarlier d.L a l y)ᵀ from raw,Matrix.mul_assoc,←Matrix.transpose_mul]
    change W=W*(toLater a d.L l y*toEarlier d.L a l y)ᵀ
    rw [inv,Matrix.transpose_one,Matrix.mul_one]
  have self : mixed l r a a y=T*W := later_self [] l r d.L a y (left_valid _)
  have row : T 2= ![-F 0 2,-d.w1*F 0 2,F 0 0+d.w1*F 0 1] := by
    simpa [T,toLater,GeneralTransfer.Data.L,leftRod,l,leftRow,F] using first_native_row d h left a rest order dir hy
  obtain ⟨sym,det,rr,rt,tt⟩ := exterior_forms d h hy
  change F.IsSymm at sym
  change F.det= -1 at det
  obtain ⟨ll,la,aa⟩ := cofactor_readings F d.w1 sym det
  change F⁻¹ 1 1=_ at rr
  change F⁻¹ 0 1=_ at rt
  change F⁻¹ 0 0=_ at tt
  rw [rr] at ll
  rw [rr,rt] at la
  rw [rr,rt,tt] at aa
  have mixedVal : W 2 2=(F 0 0+d.w1*F 0 1)*F 2 2-F 0 2*(F 2 0+d.w1*F 2 1) := by
    rw [link]
    simp [Matrix.mul_apply,Fin.sum_univ_three,row]
    ring
  have f (i j : Fin 3) : F j i=F i j := congrFun (congrFun sym.eq i) j
  have selfVal : mixed l r a a y 2 2=
      (F 0 0+d.w1*F 0 1)^2*F 2 2-2*(F 0 0+d.w1*F 0 1)*F 0 2*(F 2 0+d.w1*F 2 1)+
      (F 0 2)^2*(F 0 0+2*d.w1*F 0 1+d.w1^2*F 1 1) := by
    rw [self,link]
    simp [Matrix.mul_apply,Fin.sum_univ_three,row,f 0 1,f 0 2,f 1 2]
    ring
  exact ⟨ll,by change W 2 2=_;rw [mixedVal,la];ring,by rw [selfVal,aa];ring⟩

/-- Extracting residues uses equality only on the punctured set of actual
native non-nodes. In particular there is no cancellation at a zero amplitude. -/
theorem entry_limit (d : GeneralTransfer.Data) (h : Signed d) {a b i : ℕ} (ab : a≤b)
    (hi : i<d.corners.length) (u v : Fin 3) :
    let z := (nodeAt d i).atY
    Tendsto (fun y=> (y-z)*mixed (beforeAt d a) (d.corners.drop b) (rodAt d a) (rodAt d b) y u v)
      (𝓝[≠] z) (𝓝 (entryResidue d a b u v z)) := by
  let z := (nodeAt d i).atY
  have mem : z∈d.nodes := (node_parts d h _ _ _ (cutAt d i hi)).1
  apply (ordinary_residue d.nodes (entryNumerator d a b u v) mem).congr'
  filter_upwards [eventually_away_poles d.nodes z] with y hy
  rw [show fraction d.nodes (entryNumerator d a b u v) y=_ from outside_mixed d h _ _ _ _ _ u v (full_path d ab) hy]

theorem native_mixed_pole (d : GeneralTransfer.Data) (h : Signed d) (left : d.leftAxes=[])
    (a : R) (rest : List R) (order : d.rightAxes=a::rest) (dir : a.inv 2=![0,0,1])
    {i : ℕ} (hi : i<d.corners.length) :
    let n := d.corners.length
    entryResidue d 0 2 2 2 (nodeAt d i).atY =
      -(entryResidue d n n 2 2 (nodeAt d i).atY+d.w1*entryResidue d n n 0 2 (nodeAt d i).atY) := by
  let z := (nodeAt d i).atY
  let n := d.corners.length
  have p : rodAt d 2=a := by simp [rodAt,rods,GeneralTransfer.Data.finite,left,order,List.getD]
  have U := entry_limit d h (a:=0) (b:=2) (by decide) hi 2 2
  have R := entry_limit d h (a:=n) (b:=n) (le_refl _) hi 2 2
  have T := entry_limit d h (a:=n) (b:=n) (le_refl _) hi 0 2
  dsimp only at U R T ⊢
  simp only [beforeAt,List.take_zero,rodAt_left,p] at U
  simp only [n,beforeAt,List.take_length,List.drop_length,rodAt_end] at R T
  apply tendsto_nhds_unique U
  apply ((R.add (T.const_mul d.w1)).neg).congr'
  filter_upwards [eventually_away_poles d.nodes z] with y hy
  have E := (native_pairings d h left a rest order dir hy).2.1
  rw [E]
  unfold rightForm
  ring

#print axioms native_pairings
#print axioms native_mixed_pole
end
end VacuumBlackHoles.GeneralTransfer.ExteriorDual
