import BlackLens.FiveRodExtremalEquations

/-! The twenty winding-one chart observables are obtained from the original
five-rod matrix products. Clearing their denominators and substituting the
positive-length chart gives the normalized polynomials used by the IFT. -/
namespace BlackLens.FiveRod.Extremal
noncomputable section
open Matrix
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem physical_fraction (o : Observable) (q : Physical)
    (hh : 0<q.h) (hd : 0<q.d) (he : 0<q.e) (hj : 0<q.j) :
    o.original q.data=o.num q / o.den q := by
  have first : q.data.j2=0 := rfl
  have hY : q.d+q.h≠0 := by positivity
  have hZ : q.d+q.e+q.h≠0 := by positivity
  have hs : q.d+q.e≠0 := by positivity
  have hy : q.h+q.d≠0 := by positivity
  have hz : q.h+q.d+q.e≠0 := by positivity
  have hn : -q.h-q.d≠0 := by linarith
  have hnz : -q.h-q.d-q.e≠0 := by linarith
  have hdn : -q.d-q.h≠0 := by linarith
  have hne : -q.d-q.e≠0 := by linarith
  cases o
  all_goals
    simp only [Observable.original,Observable.num,Observable.den,innerGap,outerGap,skew,
      residue,entry,polePivot,other_physical q hj.ne',physicalOther]
    simp only [spectralNumerator,numerator,adapt,product,forward_eq q.data first,backward_eq q.data first]
    simp only [forward,backward,endpoint,phys_h q hj.ne',leftPotential,rightPotential]
    norm_num [Physical.data,basisInv,FourRod.basisInv,frame,winding,FourRod.infinityMatrix,
      Matrix.mul_apply,Matrix.vecMul_apply_eq_sum,Matrix.transpose_apply,Fin.sum_univ_three]
    field_simp [hj.ne',hh.ne',hd.ne',he.ne',hY,hZ,hs,hy,hz,hn,hnz,hne,hdn]
    first
    | ring1
    | ring_nf
      field_simp [hj.ne',hh.ne',hd.ne',he.ne',hY,hZ,hs,hy,hz,hn,hnz,hne,hdn]
      ring

namespace Chart

theorem cleared (o : Observable) (a : Point ℝ) :
    o.num (physicalInput a)=a.1^(numeratorOrder o)*Expr.eval a (numerator o) ∧
    o.den (physicalInput a)=a.1^(denominatorOrder o)*Expr.eval a (denominator o) := by
  cases o <;> constructor <;> norm_num [Observable.num,Observable.den,physicalInput,
    numerator,denominator,numeratorOrder,denominatorOrder,Expr.eval] <;> ring

theorem fraction (o : Observable) (a : Point ℝ) (hs : 0<a.1) (hb : 0<a.2 6)
    (hj : 0<(physicalInput a).j) :
    o.original (physicalInput a).data=
      (a.1^(numeratorOrder o)*Expr.eval a (numerator o)) /
      (a.1^(denominatorOrder o)*Expr.eval a (denominator o)) := by
  have hh : 0<(physicalInput a).h := by dsimp [physicalInput]; positivity
  have hd : 0<(physicalInput a).d := by dsimp [physicalInput]; positivity
  have he : 0<(physicalInput a).e := by dsimp [physicalInput]; positivity
  rw [physical_fraction o _ hh hd he hj,(cleared o a).1,(cleared o a).2]

#print axioms fraction
end Chart
end
end BlackLens.FiveRod.Extremal
