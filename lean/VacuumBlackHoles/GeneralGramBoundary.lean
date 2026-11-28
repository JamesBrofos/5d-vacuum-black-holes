import VacuumBlackHoles.GeneralGramRodColumns

/-! The endpoint and exterior-time entries in the indexed arrays agree with
the native matrices and weights on the two physical horizon corners. -/

namespace VacuumBlackHoles.GeneralGram.Indexed
noncomputable section
open Matrix SameSide GeneralTransfer
open scoped Matrix BigOperators

theorem cut_horizon_lower (d : GeneralTransfer.Data) :
    beforeAt d d.firstPart.length=d.firstPart ∧ afterAt d d.firstPart.length=d.afterH := by
  simp [beforeAt,afterAt,corners_horizon d]

theorem cut_horizon_upper (d : GeneralTransfer.Data) :
    beforeAt d (d.firstPart.length+1)=d.firstPart++[d.horizonLower] ∧
      afterAt d (d.firstPart.length+1)=d.lastPart := by
  let a := d.firstPart++[d.horizonLower]
  have len : d.firstPart.length+1=a.length := by simp [a]
  have cut : d.corners=a++d.horizonUpper::d.lastPart := by
    simp [a,corners_horizon d,afterH_start d]
  change beforeAt d (d.firstPart.length+1)=a ∧ _
  rw [len]
  simp [beforeAt,afterAt,cut]

theorem weights_horizon_lower (d : GeneralTransfer.Data) :
    upperWeight d d.firstPart.length=d.Dplus ∧ lowerWeight d d.firstPart.length = -d.Hminus := by
  simp [upperWeight,lowerWeight,(cut_horizon_lower d).1,(cut_horizon_lower d).2,
    node_horizon_lower,GeneralTransfer.Data.Dplus,GeneralTransfer.Data.Hminus]

theorem weights_horizon_upper (d : GeneralTransfer.Data) :
    upperWeight d (d.firstPart.length+1) = -d.Hplus ∧
      lowerWeight d (d.firstPart.length+1) = d.Rminus := by
  simp [upperWeight,lowerWeight,(cut_horizon_upper d).1,(cut_horizon_upper d).2,
    node_horizon_upper,GeneralTransfer.Data.Hplus,GeneralTransfer.Data.Rminus]

theorem left_horizon_col (d : GeneralTransfer.Data) :
    (leftSide d).horizonCol 0 =
      (toEarlier d.L d.H (d.firstPart++[d.horizonLower]) d.B *ᵥ nativeColumn d.H.upper) 0 := by
  have first : between d 0 (d.firstPart.length+1)=d.firstPart++[d.horizonLower] := by
    simpa [between,beforeAt] using (cut_horizon_upper d).1
  simp [leftSide,leftPos,localRow,upperCol,node_horizon_upper,rodAt_left,first,
    GeneralTransfer.Data.horizonUpper]

theorem right_horizon_col (d : GeneralTransfer.Data) :
    (rightSide d).horizonCol 0 =
      (toLater d.right d.H d.afterH d.A *ᵥ nativeColumn d.H.lower) 0 := by
  let n := d.leftAxes.length+d.rightAxes.length+2
  have count : d.corners.length=n := corner_count d
  have size : n=d.firstPart.length+1+d.afterH.length := by
    rw [←count,corners_horizon,List.length_append,List.length_cons];omega
  have pos : d.firstPart.length<n := by omega
  have after : between d (d.firstPart.length+1) n=d.afterH := by
    have len : n-(d.firstPart.length+1)=d.afterH.length := by omega
    simp [between,len,show d.corners.drop (d.firstPart.length+1)=d.afterH from (cut_horizon_lower d).2]
  change lowerCol d d.firstPart.length n 0=_
  simp [lowerCol,node_horizon_lower,pos,after,show rodAt d n=d.right from rodAt_right d,
    GeneralTransfer.Data.horizonLower]

def leftRatios (d : GeneralTransfer.Data) : ℝ :=
  ∏ i : Fin d.leftAxes.length, upperWeight d i/lowerWeight d i

def rightRatios (d : GeneralTransfer.Data) : ℝ :=
  ∏ i : Fin d.rightAxes.length, lowerWeight d (rightSite d i.castSucc)/upperWeight d (rightSite d i.castSucc)

/-- Both bounds on the original rod chain, once its mixed-pairing moment
and native exterior horizon time entries have been computed. -/
theorem native_principal_bounds (d : GeneralTransfer.Data) (h : Signed d)
    (timeL : (d.Hplus*(toEarlier d.L d.H (d.firstPart++[d.horizonLower]) d.B *ᵥ
      nativeColumn d.H.upper) 0)^2=1)
    (timeR : (d.Hminus*(toLater d.right d.H d.afterH d.A *ᵥ nativeColumn d.H.lower) 0)^2=1)
    (mom : (rodSources d).poleMoment) :
    d.Dplus*d.Hplus*leftRatios d≤1 ∧ d.Rminus*d.Hminus*rightRatios d≤1 := by
  rw [←left_horizon_col] at timeL
  rw [←right_horizon_col] at timeR
  have result := (rodSources d).principal_bounds (native_left d h timeL) (native_right d h timeR) mom
  change
    (upperWeight d (leftSite d (Fin.last _))*d.Hplus)*leftRatios d≤1 ∧
    (lowerWeight d (rightSite d (Fin.last _))*d.Hminus)*rightRatios d≤1 at result
  rwa [leftSite_last,rightSite_last,(weights_horizon_lower d).1,(weights_horizon_upper d).2] at result

#print axioms native_principal_bounds

end
end VacuumBlackHoles.GeneralGram.Indexed
