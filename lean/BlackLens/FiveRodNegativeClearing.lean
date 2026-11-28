import BlackLens.FiveRodCircuitOperations
import BlackLens.FiveRodNegativePolynomials

/-! Exact clearing of the negative-winding chart. The original homogeneous numerator
and its factorization are compared as four-variable polynomial expressions. -/
namespace BlackLens.FiveRod.Winding.Negative
open PolynomialDigits
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Formula
private def delta (a b z : Circuit) : Circuit :=
  b-a*z+a*z^2

private def horizonNum (n b z : Circuit) : Circuit :=
  1-b+(n-1)*z

private def lengthScale (a b z : Circuit) : Circuit :=
  (1-a^2)*(1-b^2)*delta a b z

private def dNum (a b z : Circuit) : Circuit :=
  a^2*(1-b^2)*delta a b z

private def eNum (a b z : Circuit) : Circuit :=
  (b^2-a^2)*delta a b z

private def yNum (n a b z : Circuit) : Circuit :=
  (b^2-a^2)*horizonNum n b z

private def spatialP (n d e x t : Circuit) : Circuit :=
  n*d+(n-1)*e+(n^2-1)*x+n*(n-2)*t

private def timeNum (unit n d e Y u x t a : Circuit) : Circuit :=
  a*u*(d+unit)*(spatialP n d e x t+(n-1)*e)+a*x*Y^2+d*e*Y

private def atD (unit n d e Y u x t a : Circuit) : Circuit :=
  let h := Y-d
  let K := timeNum unit n d e Y u x t a
  let L := d*t+(d+t)*x
  (a*u*(h^2+n^3*unit*(t+x))-n*K)*L+unit*a*u*(
    n^2*(2*d^2*t+2*d^2*x+2*d*e*t+2*d*e*x-2*d*t^2+2*e*t*x-2*t^2*x)+
    n*(d^3+2*d^2*e-d^2*t+d*e^2-2*d*e*t-2*d*t*x-d*x^2+e^2*x-2*e*t*x-t*x^2))

private def atE (unit n d e Y u x t a b : Circuit) : Circuit :=
  let s := d+e
  let Z := Y+e
  let K := timeNum unit n d e Y u x t a
  b*((n-1)*e-u)*(a*u*(s+unit)*spatialP n d e x t-K)+a*u*(b*(e-x)*Z^2-e*s*Z)

private def coeffP0 (a b m : Circuit) : Circuit :=
  (((((((1)*b + (-1))*b + (-2))*b + (2))*b + (1))*b + (-1))*a + (((((-1)*m + (-1))*b^2 + ((2)*m + (2)))*b^2 + ((-1)*m + (-1)))*b))*a^2

private def coeffP1 (a b m : Circuit) : Circuit :=
  (((((((((-2)*b + (1))*b + (((-1)*m + (-3))*m + (4)))*b + (-4))*b + (((1)*m + (3))*m + (-2)))*b + (3))*a + ((((((3)*m + (4))*b + (1))*b + ((-6)*m + (-9)))*b + (-1))*b + ((3)*m + (5))))*a + ((((((((3)*m + (9))*m + (5))*b + (2))*b + (((-5)*m + (-15))*m + (-10)))*b + (-2))*b + (((2)*m + (6))*m + (5)))*b))*a + (((((-1)*b + (1))*b + (1))*b + (-1))*b^2))*a

private def coeffP2 (a b m : Circuit) : Circuit :=
  ((((((((((1)*b + (1))*b + (((2)*m + (4))*m + (-4)))*b + ((2)*m + (4)))*b + (((-2)*m + (-5))*m + (2)))*b + ((-1)*m + (-4)))*a + (((((((1)*m + (1))*b + ((-2)*m + (-3)))*b + ((((2)*m + (10))*m + (10))*m + (-2)))*b + ((8)*m + (13)))*b + ((((-2)*m + (-10))*m + (-11))*m + (3)))*b + ((-6)*m + (-12))))*a + ((((((((-3)*m + (-6))*m + (-1))*b + (((-3)*m + (-14))*m + (-15)))*b + (((4)*m + (12))*m + (8)))*b + (((6)*m + (23))*m + (22)))*b + (((-1)*m + (-4))*m + (-5)))*b + (((-3)*m + (-11))*m + (-9))))*a + (((((((((-3)*m + (-15))*m + (-22))*m + (-8))*b + ((-4)*m + (-7)))*b + ((((4)*m + (20))*m + (32))*m + (13)))*b + ((4)*m + (11)))*b + ((((-1)*m + (-5))*m + (-10))*m + (-9)))*b))*a + ((((((-3)*m + (-3))*b + ((2)*m + (1)))*b + ((2)*m + (2)))*b + ((-1)*m))*b^2))*a + ((((1)*b + (-2))*b + (1))*b^3)

private def coeffP3 (a b m : Circuit) : Circuit :=
  (((((((((-1)*b + (((-1)*m + (-2))*m + (1)))*b^2 + (((1)*m + (1))*m + (-2)))*b + ((1)*m + (2)))*a + ((((((-1)*m + (-2))*b + ((((-2)*m + (-8))*m + (-6))*m + (5)))*b + (((-6)*m + (-20))*m + (-15)))*b + ((((2)*m + (10))*m + (12))*m + (-5)))*b + (((3)*m + (12))*m + (15))))*a + ((((((((1)*m + (2))*m)*b + (((1)*m + (2))*m + (3)))*b + (((((-1)*m + (-7))*m + (-17))*m + (-11))*m + (1)))*b + (((-4)*m + (-16))*m + (-15)))*b + (((((1)*m + (7))*m + (16))*m + (9))*m + (-3)))*b + (((3)*m + (14))*m + (14))))*a + (((((((((2)*m + (8))*m + (8))*m + (1))*b + ((((1)*m + (16))*m + (45))*m + (33)))*b + ((((-2)*m + (-13))*m + (-25))*m + (-11)))*b + ((((-2)*m + (-17))*m + (-41))*m + (-37)))*b + (((1)*m + (5))*m + (10)))*b + ((((1)*m + (7))*m + (14))*m + (8))))*a + ((((((((((1)*m + (7))*m + (17))*m + (17))*m + (6))*b + (((2)*m + (11))*m + (10)))*b + (((((-1)*m + (-7))*m + (-18))*m + (-23))*m + (-10)))*b + (((-2)*m + (-14))*m + (-17)))*b + (((1)*m + (9))*m + (11)))*b))*a + (((((((3)*m + (9))*m + (4))*b + (((-6)*m + (-18))*m + (-8)))*b + (((-1)*m + (-3))*m + (-4)))*b + (((3)*m + (9))*m + (6)))*b^2))*a + ((((2)*m + (4))*b + ((-2)*m + (-4)))*b^3)

private def coeffP4 (a b m : Circuit) : Circuit :=
  ((((((((((1)*b + (-2))*b + (((2)*m + (4))*m + (1)))*b + (((1)*m + (6))*m + (9)))*b + (((-2)*m + (-7))*m + (-7)))*a + ((((((2)*m + (2))*b + ((-2)*m + (-4)))*b + ((((6)*m + (30))*m + (43))*m + (18)))*b + ((((-1)*m + (-5))*m + (-1))*m + (9)))*b + ((((-3)*m + (-15))*m + (-26))*m + (-17))))*a + (((((((-3)*m + (-6))*m + (-4))*b + (((-4)*m + (-18))*m + (-15)))*b + (((5)*m + (19))*m + (19)))*b + (((3)*m + (10))*m + (5)))*b + (((-2)*m + (-7))*m + (-5))))*a + ((((((((-8)*m + (-40))*m + (-63))*m + (-30))*b + ((((2)*m + (10))*m + (12))*m + (2)))*b + ((((3)*m + (15))*m + (33))*m + (28)))*b + ((-6)*m + (-12)))*b + ((((-1)*m + (-5))*m + (-8))*m + (-4))))*a + ((((((((-1)*m + (-2))*m)*b + (((-1)*m + (-8))*m + (-9)))*b + (((5)*m + (18))*m + (13)))*b + (((1)*m + (5))*m + (4)))*b + (((-5)*m + (-18))*m + (-14)))*b))*a + ((((((((-1)*m + (-5))*m + (-7))*m + (-3))*b + ((((4)*m + (20))*m + (27))*m + (7)))*b + ((4)*m + (8)))*b + ((((-1)*m + (-5))*m + (-8))*m + (-4)))*b^2))*a + ((((1)*m + (4))*m + (4))*b^3)

private def coeffP5 (a b m : Circuit) : Circuit :=
  ((((((((((-1)*m)*b + ((((-2)*m + (-8))*m + (-8))*m + (-1)))*b + ((((-1)*m + (-10))*m + (-23))*m + (-17)))*b + ((((1)*m + (7))*m + (13))*m + (8)))*a + (((((((-2)*m + (-14))*m + (-34))*m + (-34))*m + (-12))*b + (((-2)*m + (-8))*m + (-8)))*b + (((((1)*m + (7))*m + (17))*m + (17))*m + (6))))*a + ((((((((2)*m + (8))*m + (8))*m + (1))*b + ((((2)*m + (18))*m + (42))*m + (27)))*b + (((-7)*m + (-21))*m + (-17)))*b + (((2)*m + (6))*m + (7)))*b + (((1)*m + (3))*m + (2))))*a + ((((((((2)*m + (14))*m + (34))*m + (34))*m + (12))*b + (((2)*m + (8))*m + (8)))*b^2 + (((2)*m + (8))*m + (8)))*b))*a + (((((((-1)*m^2 + (8))*m + (9))*b + ((((-2)*m + (-18))*m + (-41))*m + (-27)))*b + (((-1)*m + (-3))*m + (-2)))*b + ((((1)*m + (8))*m + (17))*m + (10)))*b))*a + (((((((-1)*m + (-7))*m + (-17))*m + (-17))*m + (-6))*b + (((-2)*m + (-8))*m + (-8)))*b^3))*a

private def coeffP6 (a b m : Circuit) : Circuit :=
  ((((((1)*m + (1))*b^2 + ((((4)*m + (20))*m + (31))*m + (16)))*b + ((((-1)*m + (-5))*m + (-7))*m + (-3)))*a^2 + (((((((-5)*m + (-25))*m + (-41))*m + (-22))*b + ((((2)*m + (10))*m + (14))*m + (6)))*b + ((((-3)*m + (-15))*m + (-23))*m + (-12)))*b))*a^2 + (((((((-1)*m + (-5))*m + (-7))*m + (-3))*b + ((((5)*m + (25))*m + (40))*m + (21)))*b^2 + ((((-1)*m + (-5))*m + (-8))*m + (-4)))*b))*a^2

private def coeffP7 (a b m : Circuit) : Circuit :=
  ((((((((-1)*m + (-7))*m + (-17))*m + (-17))*m + (-6))*b)*a^2 + (((((((1)*m + (7))*m + (17))*m + (17))*m + (6))*b^2 + (((((1)*m + (7))*m + (17))*m + (17))*m + (6)))*b))*a^2 + ((((((-1)*m + (-7))*m + (-17))*m + (-17))*m + (-6))*b^3))*a^2

private def polyP (a b z m : Circuit) : Circuit :=
  (coeffP0 a b m) + (coeffP1 a b m)*z^1 + (coeffP2 a b m)*z^2 + (coeffP3 a b m)*z^3 + (coeffP4 a b m)*z^4 + (coeffP5 a b m)*z^5 + (coeffP6 a b m)*z^6 + (coeffP7 a b m)*z^7

private def coeffQ0 (a b m : Circuit) : Circuit :=
  ((((-1)*b + (1))*b + (1))*b + (-1))*a + ((((1)*m + (1))*b^2 + ((-1)*m + (-1)))*b)

private def coeffQ1 (a b m : Circuit) : Circuit :=
  ((((1)*b^2 + (((1)*m + (3))*m + (-1)))*b + (2))*a + (((-2)*m + (-3))*b^2 + ((2)*m + (3))))*a + ((((((-2)*m + (-6))*m + (-3))*b + (-2))*b + (((1)*m + (3))*m + (3)))*b)

private def coeffQ2 (a b m : Circuit) : Circuit :=
  (((((-1)*b + (((-1)*m + (-2))*m + (1)))*b + ((-1)*m + (-2)))*a + (((((-1)*m + (-5))*m + (-6))*m)*b + ((-2)*m + (-4))))*a + ((((((1)*m + (2))*m)*b + (((1)*m + (5))*m + (6)))*b + (-1))*b + (((-1)*m + (-4))*m + (-3))))*a + (((((((1)*m + (5))*m + (7))*m + (3))*b + ((2)*m + (4)))*b + ((-1)*m + (-3)))*b)

private def coeffQ3 (a b m : Circuit) : Circuit :=
  (((((1)*b + (-2))*b + (((2)*m + (6))*m + (5)))*a + (((-1)*m + (-2))*b))*a + (((((-3)*m + (-9))*m + (-8))*b + (2))*b + (((1)*m + (3))*m + (2))))*a + (((1)*m + (2))*b)

private def coeffQ4 (a b m : Circuit) : Circuit :=
  (((1)*b + ((((-1)*m + (-5))*m + (-7))*m + (-3)))*a^2 + ((((((1)*m + (5))*m + (7))*m + (3))*b + (-1))*b))*a

private def polyQ (a b z m : Circuit) : Circuit :=
  (coeffQ0 a b m) + (coeffQ1 a b m)*z^1 + (coeffQ2 a b m)*z^2 + (coeffQ3 a b m)*z^3 + (coeffQ4 a b m)*z^4

private def differenceD (a b z m : Circuit) : Circuit :=
  let n := -1-m
  let l := n*lengthScale a b z
  let d := dNum a b z
  let e := eNum a b z
  let y := yNum n a b z
  let u := a*y*z
  atD l n (n*d) (n*e) (n*y) (n*u) (u-d) (n*e*z) a -
    b*(b-1)*(b+1)*(-horizonNum n b z)*(a-b)^2*(a+b)^2*(delta a b z)^2*
    (m+1)^4*a^4*polyP a b z m

private def differenceE (a b z m : Circuit) : Circuit :=
  let n := -1-m
  let l := n*lengthScale a b z
  let d := dNum a b z
  let e := eNum a b z
  let y := yNum n a b z
  let u := a*y*z
  atE l n (n*d) (n*e) (n*y) (n*u) (u-d) (n*e*z) a b -
    b*(-horizonNum n b z)*(delta a b z)*(a*(b+m+1)*z-(m+2)*b)*a^2*
    (m+1)^3*(a-b)^3*(a+b)^3*polyQ a b z m

end Formula

private theorem clearD (a b z m : ℝ) :
    let n := -1-m
    let l := n*lengthScale a b z
    let d := dNum a b z
    let e := eNum a b z
    let y := yNum n a b z
    let u := a*y*z
    atD l n (n*d) (n*e) (n*y) (n*u) (u-d) (n*e*z) a =
      b*(b-1)*(b+1)*(-horizonNum n b z)*(a-b)^2*(a+b)^2*(delta a b z)^2*
      (m+1)^4*a^4*polyP a b z m := by
  have ok : packed4 (Formula.differenceD (Circuit.v 0) (Circuit.v 1) (Circuit.v 2) (Circuit.v 3)) (2^30) (2^504) (2^7870) (2^99794) := by decide +kernel
  have h := decode4 (Formula.differenceD (Circuit.v 0) (Circuit.v 1) (Circuit.v 2) (Circuit.v 3)) _ _ _ _ ok a b z m
  apply sub_eq_zero.mp
  have val1 : score (1:Circuit) (quad a b z m)=(1:ℝ) := by change ((1:ℕ):ℝ)=1; norm_num
  have val2 : score (2:Circuit) (quad a b z m)=(2:ℝ) := by change ((2:ℕ):ℝ)=2; norm_num
  have val3 : score (3:Circuit) (quad a b z m)=(3:ℝ) := by change ((3:ℕ):ℝ)=3; norm_num
  have val4 : score (4:Circuit) (quad a b z m)=(4:ℝ) := by change ((4:ℕ):ℝ)=4; norm_num
  have val5 : score (5:Circuit) (quad a b z m)=(5:ℝ) := by change ((5:ℕ):ℝ)=5; norm_num
  have val6 : score (6:Circuit) (quad a b z m)=(6:ℝ) := by change ((6:ℕ):ℝ)=6; norm_num
  have val7 : score (7:Circuit) (quad a b z m)=(7:ℝ) := by change ((7:ℕ):ℝ)=7; norm_num
  have val8 : score (8:Circuit) (quad a b z m)=(8:ℝ) := by change ((8:ℕ):ℝ)=8; norm_num
  have val9 : score (9:Circuit) (quad a b z m)=(9:ℝ) := by change ((9:ℕ):ℝ)=9; norm_num
  have val10 : score (10:Circuit) (quad a b z m)=(10:ℝ) := by change ((10:ℕ):ℝ)=10; norm_num
  have val11 : score (11:Circuit) (quad a b z m)=(11:ℝ) := by change ((11:ℕ):ℝ)=11; norm_num
  have val12 : score (12:Circuit) (quad a b z m)=(12:ℝ) := by change ((12:ℕ):ℝ)=12; norm_num
  have val13 : score (13:Circuit) (quad a b z m)=(13:ℝ) := by change ((13:ℕ):ℝ)=13; norm_num
  have val14 : score (14:Circuit) (quad a b z m)=(14:ℝ) := by change ((14:ℕ):ℝ)=14; norm_num
  have val15 : score (15:Circuit) (quad a b z m)=(15:ℝ) := by change ((15:ℕ):ℝ)=15; norm_num
  have val16 : score (16:Circuit) (quad a b z m)=(16:ℝ) := by change ((16:ℕ):ℝ)=16; norm_num
  have val17 : score (17:Circuit) (quad a b z m)=(17:ℝ) := by change ((17:ℕ):ℝ)=17; norm_num
  have val18 : score (18:Circuit) (quad a b z m)=(18:ℝ) := by change ((18:ℕ):ℝ)=18; norm_num
  have val19 : score (19:Circuit) (quad a b z m)=(19:ℝ) := by change ((19:ℕ):ℝ)=19; norm_num
  have val20 : score (20:Circuit) (quad a b z m)=(20:ℝ) := by change ((20:ℕ):ℝ)=20; norm_num
  have val21 : score (21:Circuit) (quad a b z m)=(21:ℝ) := by change ((21:ℕ):ℝ)=21; norm_num
  have val22 : score (22:Circuit) (quad a b z m)=(22:ℝ) := by change ((22:ℕ):ℝ)=22; norm_num
  have val23 : score (23:Circuit) (quad a b z m)=(23:ℝ) := by change ((23:ℕ):ℝ)=23; norm_num
  have val25 : score (25:Circuit) (quad a b z m)=(25:ℝ) := by change ((25:ℕ):ℝ)=25; norm_num
  have val26 : score (26:Circuit) (quad a b z m)=(26:ℝ) := by change ((26:ℕ):ℝ)=26; norm_num
  have val27 : score (27:Circuit) (quad a b z m)=(27:ℝ) := by change ((27:ℕ):ℝ)=27; norm_num
  have val28 : score (28:Circuit) (quad a b z m)=(28:ℝ) := by change ((28:ℕ):ℝ)=28; norm_num
  have val30 : score (30:Circuit) (quad a b z m)=(30:ℝ) := by change ((30:ℕ):ℝ)=30; norm_num
  have val31 : score (31:Circuit) (quad a b z m)=(31:ℝ) := by change ((31:ℕ):ℝ)=31; norm_num
  have val32 : score (32:Circuit) (quad a b z m)=(32:ℝ) := by change ((32:ℕ):ℝ)=32; norm_num
  have val33 : score (33:Circuit) (quad a b z m)=(33:ℝ) := by change ((33:ℕ):ℝ)=33; norm_num
  have val34 : score (34:Circuit) (quad a b z m)=(34:ℝ) := by change ((34:ℕ):ℝ)=34; norm_num
  have val37 : score (37:Circuit) (quad a b z m)=(37:ℝ) := by change ((37:ℕ):ℝ)=37; norm_num
  have val40 : score (40:Circuit) (quad a b z m)=(40:ℝ) := by change ((40:ℕ):ℝ)=40; norm_num
  have val41 : score (41:Circuit) (quad a b z m)=(41:ℝ) := by change ((41:ℕ):ℝ)=41; norm_num
  have val42 : score (42:Circuit) (quad a b z m)=(42:ℝ) := by change ((42:ℕ):ℝ)=42; norm_num
  have val43 : score (43:Circuit) (quad a b z m)=(43:ℝ) := by change ((43:ℕ):ℝ)=43; norm_num
  have val45 : score (45:Circuit) (quad a b z m)=(45:ℝ) := by change ((45:ℕ):ℝ)=45; norm_num
  have val63 : score (63:Circuit) (quad a b z m)=(63:ℝ) := by change ((63:ℕ):ℝ)=63; norm_num
  simp only [Formula.differenceD,Formula.delta,Formula.horizonNum,Formula.lengthScale,Formula.dNum,Formula.eNum,Formula.yNum,Formula.spatialP,Formula.timeNum,Formula.atD,Formula.coeffP0,Formula.coeffP1,Formula.coeffP2,Formula.coeffP3,Formula.coeffP4,Formula.coeffP5,Formula.coeffP6,Formula.coeffP7,Formula.polyP,Circuit.score_add,Circuit.score_mul,Circuit.score_neg,Circuit.score_sub,Circuit.score_pow,Circuit.score_var,quad,val1,val2,val3,val4,val5,val6,val7,val8,val9,val10,val11,val12,val13,val14,val15,val16,val17,val18,val19,val20,val21,val22,val23,val25,val26,val27,val28,val30,val31,val32,val33,val34,val37,val40,val41,val42,val43,val45,val63] at h
  simp only [delta,horizonNum,lengthScale,dNum,eNum,yNum,spatialP,timeNum,atD,coeffP0,coeffP1,coeffP2,coeffP3,coeffP4,coeffP5,coeffP6,coeffP7,polyP]
  exact h

private theorem clearE (a b z m : ℝ) :
    let n := -1-m
    let l := n*lengthScale a b z
    let d := dNum a b z
    let e := eNum a b z
    let y := yNum n a b z
    let u := a*y*z
    atE l n (n*d) (n*e) (n*y) (n*u) (u-d) (n*e*z) a b =
      b*(-horizonNum n b z)*(delta a b z)*(a*(b+m+1)*z-(m+2)*b)*a^2*
      (m+1)^3*(a-b)^3*(a+b)^3*polyQ a b z m := by
  have ok : packed4 (Formula.differenceE (Circuit.v 0) (Circuit.v 1) (Circuit.v 2) (Circuit.v 3)) (2^26) (2^358) (2^4845) (2^47023) := by decide +kernel
  have h := decode4 (Formula.differenceE (Circuit.v 0) (Circuit.v 1) (Circuit.v 2) (Circuit.v 3)) _ _ _ _ ok a b z m
  apply sub_eq_zero.mp
  have val1 : score (1:Circuit) (quad a b z m)=(1:ℝ) := by change ((1:ℕ):ℝ)=1; norm_num
  have val2 : score (2:Circuit) (quad a b z m)=(2:ℝ) := by change ((2:ℕ):ℝ)=2; norm_num
  have val3 : score (3:Circuit) (quad a b z m)=(3:ℝ) := by change ((3:ℕ):ℝ)=3; norm_num
  have val4 : score (4:Circuit) (quad a b z m)=(4:ℝ) := by change ((4:ℕ):ℝ)=4; norm_num
  have val5 : score (5:Circuit) (quad a b z m)=(5:ℝ) := by change ((5:ℕ):ℝ)=5; norm_num
  have val6 : score (6:Circuit) (quad a b z m)=(6:ℝ) := by change ((6:ℕ):ℝ)=6; norm_num
  have val7 : score (7:Circuit) (quad a b z m)=(7:ℝ) := by change ((7:ℕ):ℝ)=7; norm_num
  have val8 : score (8:Circuit) (quad a b z m)=(8:ℝ) := by change ((8:ℕ):ℝ)=8; norm_num
  have val9 : score (9:Circuit) (quad a b z m)=(9:ℝ) := by change ((9:ℕ):ℝ)=9; norm_num
  simp only [Formula.differenceE,Formula.delta,Formula.horizonNum,Formula.lengthScale,Formula.dNum,Formula.eNum,Formula.yNum,Formula.spatialP,Formula.timeNum,Formula.atE,Formula.coeffQ0,Formula.coeffQ1,Formula.coeffQ2,Formula.coeffQ3,Formula.coeffQ4,Formula.polyQ,Circuit.score_add,Circuit.score_mul,Circuit.score_neg,Circuit.score_sub,Circuit.score_pow,Circuit.score_var,quad,val1,val2,val3,val4,val5,val6,val7,val8,val9] at h
  simp only [delta,horizonNum,lengthScale,dNum,eNum,yNum,spatialP,timeNum,atE,coeffQ0,coeffQ1,coeffQ2,coeffQ3,coeffQ4,polyQ]
  exact h

theorem polynomials_zero (m : ℝ) (c : Axes) (a b z : ℝ) (hm : 0≤m)
    (J : JointAxes (-1-m) c a b z) : polyP a b z m=0 ∧ polyQ a b z m=0 := by
  let n := -1-m
  let l := n*lengthScale a b z
  obtain ⟨d,e,y,u,x,t⟩ := scaled_axes n c a b z J
  obtain ⟨zd,ze⟩ := zero_components n c a b z J
  have D := (homogeneousD l n c.d c.e c.Y (c.u n) c.x c.t a).trans (by rw [zd,mul_zero])
  have E := (homogeneousE l n c.d c.e c.Y (c.u n) c.x c.t a b).trans (by rw [ze,mul_zero])
  change l*c.d=_ at d
  change l*c.e=_ at e
  change l*c.Y=_ at y
  change l*c.u n=_ at u
  change l*c.x=_ at x
  change l*c.t=_ at t
  rw [d,e,y,u,x,t] at D E
  have d0 := (clearD a b z m).symm.trans D
  have e0 := (clearE a b z m).symm.trans E
  have ha := J.apos
  have hb := ha.trans J.increasing
  have bb := (sub_neg.mpr J.bone).ne
  have ab := (sub_neg.mpr J.increasing).ne
  have del := (delta_pos ha J.increasing z).ne'
  have hor := (neg_neg_of_pos (horizonNum_pos n c a b z J)).ne
  have mp : m+1≠0 := by positivity
  have lin := linearFactor_ne m c a b z hm J
  have bp : b+1≠0 := by positivity
  have ap : a+b≠0 := by positivity
  exact ⟨(mul_eq_zero.mp d0).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb.ne' bb) bp) hor) (pow_ne_zero 2 ab)) (pow_ne_zero 2 ap)) (pow_ne_zero 2 del)) (pow_ne_zero 4 mp)) (pow_ne_zero 4 ha.ne')),
    (mul_eq_zero.mp e0).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb.ne' hor) del) lin) (pow_ne_zero 2 ha.ne')) (pow_ne_zero 3 mp)) (pow_ne_zero 3 ab)) (pow_ne_zero 3 ap))⟩

end BlackLens.FiveRod.Winding.Negative
