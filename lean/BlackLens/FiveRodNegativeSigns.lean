import Mathlib.Tactic

/-! The sixteen resultant factors on the negative-winding chart.
The changes to positive coordinates are checked one coefficient in m at a time. -/
namespace BlackLens.FiveRod.Winding.Negative
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false

def f0c0 (a b : ℝ) : ℝ :=
  ((1)*b + (-1))*a + ((-1)*b)

def f0c1 (a b : ℝ) : ℝ :=
  (-1)*b

def factor0 (a b m : ℝ) : ℝ := (f0c0 a b) + (f0c1 a b)*m^1

def f1c0 (a b : ℝ) : ℝ :=
  1

def f1c1 (a b : ℝ) : ℝ :=
  (1)*a

def f1c2 (a b : ℝ) : ℝ :=
  ((1)*b)*a

def factor1 (a b m : ℝ) : ℝ := (f1c0 a b) + (f1c1 a b)*m^1 + (f1c2 a b)*m^2

def f2c0 (a b : ℝ) : ℝ :=
  ((4)*b + (-2))*a + (1)

def f2c1 (a b : ℝ) : ℝ :=
  ((4)*b + (-1))*a

def f2c2 (a b : ℝ) : ℝ :=
  ((1)*b)*a

def factor2 (a b m : ℝ) : ℝ := (f2c0 a b) + (f2c1 a b)*m^1 + (f2c2 a b)*m^2

def f3c0 (a b : ℝ) : ℝ :=
  (((1)*b + (2))*b + (1))*a^2 + ((((-3)*b + (-6))*b + (-3))*b)

def f3c1 (a b : ℝ) : ℝ :=
  ((4)*b)*a^2 + ((((-4)*b + (-4))*b + (-4))*b)

def f3c2 (a b : ℝ) : ℝ :=
  ((1)*b)*a^2 + ((((-1)*b + (-1))*b + (-1))*b)

def factor3 (a b m : ℝ) : ℝ := (f3c0 a b) + (f3c1 a b)*m^1 + (f3c2 a b)*m^2

def f4c0 (a b : ℝ) : ℝ :=
  ((((((-1)*b^2 + (3))*a + ((4)*b^2 + (-7)))*a + (((3)*b^2 + (-19))*b^2 + (12)))*a + (((-7)*b^2 + (16))*b^2 + (-3)))*a + (((12)*b^2 + (-10))*b^2))*a + ((-3)*b^4)

def f4c1 (a b : ℝ) : ℝ :=
  (((((2)*a^2 + ((-6)*b^2 + (-2)))*a + ((-18)*b^2 + (18)))*a + (((2)*b^2 + (10))*b^2 + (-2)))*a + (((18)*b^2 + (-18))*b^2))*a + ((-4)*b^4)

def f4c2 (a b : ℝ) : ℝ :=
  (((((1)*a^2 + ((-4)*b^2 + (1)))*a + ((-11)*b^2 + (11)))*a + ((3)*b^4))*a + (((11)*b^2 + (-11))*b^2))*a + ((-1)*b^4)

def f4c3 (a b : ℝ) : ℝ :=
  (((-2)*b^2 + (2))*a^2 + (((2)*b^2 + (-2))*b^2))*a

def factor4 (a b m : ℝ) : ℝ := (f4c0 a b) + (f4c1 a b)*m^1 + (f4c2 a b)*m^2 + (f4c3 a b)*m^3

def f5c0 (a b : ℝ) : ℝ :=
  (((((((((((((((((-1)*b + (2))*b + (1))*b + (4))*b + (9))*b + (-6))*b + (-9))*a + (((((((-1)*b + (2))*b^2 + (21))*b + (-17))*b + (-92))*b + (-30))*b + (21)))*a + (((((-84)*b + (-60))*b + (96))*b + (36))*b + (-36)))*a + ((((((((((-1)*b + (2))*b + (5))*b + (-31))*b + (-9))*b + (221))*b + (259))*b + (-9))*b + (-62))*b + (9)))*a + (((((((((6)*b + (12))*b + (82))*b + (96))*b + (-38))*b + (-36))*b + (46))*b + (24))*b))*a + ((((((((((9)*b + (-9))*b + (-29))*b + (-199))*b + (-309))*b + (-79))*b + (21))*b + (-1))*b + (20))*b))*a + ((((((((((-24)*b + (-40))*b + (-84))*b + (32))*b + (100))*b + (-168))*b + (-148))*b + (32))*b + (12))*b))*a + (((((((((((3)*b + (-5))*b + (91))*b + (307))*b + (141))*b + (-171))*b + (-31))*b + (73))*b + (-12))*b + (-12))*b))*a + ((((((((((-9)*b + (66))*b + (37))*b + (-132))*b + (13))*b + (186))*b + (67))*b + (-24))*b + (-12))*b^2))*a + ((((((((3)*b + (-87))*b + (-90))*b + (42))*b + (15))*b + (-3))*b + (24))*b^4))*a + ((((((24)*b + (-12))*b + (-60))*b^2 + (12))*b + (-12))*b^4))*a + (((((12)*b + (12))*b + (-12))*b + (-12))*b^5)

def f5c1 (a b : ℝ) : ℝ :=
  ((((((((((((((((6)*b + (-4))*b + (16))*b + (-12))*b + (-6))*a + ((((((-2)*b + (2))*b + (30))*b + (-94))*b + (-20))*b + (-12)))*a + (((((((-20)*b + (14))*b + (-36))*b + (-58))*b + (-138))*b + (-148))*b + (34)))*a + ((((((((4)*b + (6))*b + (-34))*b + (190))*b + (-140))*b + (202))*b + (130))*b + (-102)))*a + (((((((((14)*b + (6))*b + (124))*b + (2))*b + (300))*b + (1078))*b + (40))*b + (-174))*b + (18)))*a + ((((((((((-2)*b + (2))*b + (22))*b + (-334))*b + (322))*b + (-54))*b + (-306))*b + (242))*b + (44))*b))*a + ((((((((((-2)*b + (-132))*b + (-46))*b + (-332))*b + (-1474))*b + (-176))*b + (34))*b + (-64))*b + (80))*b))*a + ((((((((((-24)*b + (222))*b + (-256))*b + (106))*b + (404))*b + (-694))*b + (-216))*b + (62))*b + (12))*b))*a + (((((((((((22)*b + (10))*b + (178))*b + (1102))*b + (284))*b + (-226))*b + (6))*b + (46))*b + (6))*b + (-20))*b))*a + ((((((((((-72)*b + (118))*b + (10))*b + (-338))*b + (286))*b + (292))*b + (180))*b + (-32))*b + (-28))*b^2))*a + (((((((22)*b + (-282))*b + (-218))*b + (22))*b + (36))*b + (68))*b^5))*a + (((((((74)*b + (-60))*b + (-96))*b + (-40))*b + (14))*b + (-20))*b^4))*a + (((((28)*b + (12))*b + (-12))*b + (-28))*b^5)

def f5c2 (a b : ℝ) : ℝ :=
  ((((((((((((((((3)*b + (18))*b + (28))*b + (-38))*b + (-11))*a + ((((((-1)*b + (-2))*b + (-3))*b + (-255))*b + (-52))*b + (-3)))*a + (((((((-10)*b + (-65))*b + (-127))*b + (-47))*b + (-63))*b + (-228))*b + (12)))*a + ((((((((2)*b + (16))*b + (92))*b + (815))*b + (-1))*b + (156))*b + (165))*b + (-117)))*a + (((((((((7)*b + (86))*b + (302))*b + (114))*b + (81))*b + (1549))*b + (171))*b + (-209))*b + (11)))*a + ((((((((((-1)*b + (-12))*b + (-157))*b + (-1270))*b + (99))*b + (94))*b + (-453))*b + (308))*b + (40))*b))*a + ((((((((((-35)*b + (-265))*b + (-117))*b + (-79))*b + (-2407))*b + (-381))*b + (119))*b + (-83))*b + (80))*b))*a + ((((((((((66)*b + (886))*b + (-35))*b + (-64))*b + (553))*b + (-878))*b + (-159))*b + (76))*b + (3))*b))*a + (((((((((((58)*b + (34))*b + (30))*b + (1667))*b + (421))*b + (-139))*b + (48))*b + (-11))*b + (15))*b + (-11))*b))*a + ((((((((((-218)*b + (-3))*b + (-35))*b + (-371))*b + (562))*b + (190))*b + (134))*b + (-8))*b + (-23))*b^2))*a + (((((((((58)*b + (-405))*b + (-247))*b + (-15))*b + (17))*b + (84))*b + (-16))*b + (-4))*b^3))*a + (((((((94)*b + (-87))*b + (-63))*b + (-72))*b + (3))*b + (-11))*b^4))*a + (((((23)*b + (3))*b + (-3))*b + (-23))*b^5)

def f5c3 (a b : ℝ) : ℝ :=
  (((((((((((((((16)*b + (46))*b + (-56))*b + (-6))*a + (((((-2)*b + (-36))*b + (-340))*b + (-42))*b))*a + ((((((-58)*b + (-206))*b + (20))*b + (22))*b + (-192))*b + (-2)))*a + (((((((8)*b + (180))*b + (1240))*b + (84))*b + (68))*b + (96))*b + (-68)))*a + ((((((((68)*b + (370))*b + (104))*b + (-134))*b + (1268))*b + (114))*b + (-128))*b + (2)))*a + (((((((((-6)*b + (-252))*b + (-1888))*b + (-144))*b + (134))*b + (-276))*b + (188))*b + (12))*b))*a + ((((((((((-26)*b + (-278))*b + (-104))*b + (206))*b + (-2144))*b + (-250))*b + (96))*b + (-26))*b + (30))*b))*a + (((((((((108)*b + (1298))*b + (204))*b + (-144))*b + (324))*b + (-550))*b + (-36))*b + (44))*b^2))*a + (((((((((((68)*b + (22))*b + (-156))*b + (1468))*b + (262))*b + (-12))*b + (14))*b + (-4))*b + (4))*b + (-2))*b))*a + (((((((((-320)*b + (-102))*b + (-18))*b + (-204))*b + (432))*b + (36))*b + (52))*b^2 + (-8))*b^2))*a + (((((((((68)*b + (-344))*b + (-124))*b + (-40))*b + (2))*b + (30))*b + (-4))*b + (-4))*b^3))*a + ((((((60)*b + (-62))*b + (-12))*b + (-56))*b^2 + (-2))*b^4))*a + (((8)*b^3 + (-8))*b^5)

def f5c4 (a b : ℝ) : ℝ :=
  (((((((((((((((3)*b + (34))*b + (-36))*b + (-1))*a + ((((-23)*b + (-253))*b + (-15))*b))*a + ((((((-11)*b + (-141))*b + (31))*b + (32))*b + (-92))*b + (-1)))*a + ((((((98)*b + (976))*b + (48))*b + (18))*b + (24))*b + (-19)))*a + ((((((((13)*b + (222))*b + (43))*b + (-131))*b + (607))*b + (20))*b + (-46))*b))*a + ((((((((-127)*b + (-1474))*b + (-111))*b + (56))*b + (-63))*b + (48))*b + (1))*b))*a + ((((((((((-5)*b + (-153))*b + (-44))*b + (196))*b + (-1083))*b + (-45))*b + (40))*b + (-2))*b + (4))*b))*a + (((((((((52)*b + (1000))*b + (138))*b + (-70))*b + (72))*b + (-154))*b + (-2))*b + (14))*b^2))*a + ((((((((38)*b + (4))*b + (-134))*b + (745))*b + (46))*b + (28))*b + (1))*b^4))*a + ((((((((-250)*b + (-60))*b^2 + (-51))*b + (138))*b + (1))*b + (8))*b^2 + (-1))*b^2))*a + (((((((38)*b + (-169))*b + (-20))*b + (-34))*b^2 + (4))*b^2 + (-1))*b^3))*a + ((((18)*b + (-19))*b^2 + (-18))*b^6))*a + (((1)*b^3 + (-1))*b^5)

def f5c5 (a b : ℝ) : ℝ :=
  ((((((((((((((10)*b + (-10))*b)*a + ((((-4)*b + (-106))*b + (-2))*b))*a + (((((-40)*b + (10))*b + (10))*b + (-22))*b))*a + ((((((16)*b + (420))*b + (8))*b + (2))*b + (2))*b + (-2)))*a + ((((((60)*b + (10))*b + (-40))*b + (148))*b^2 + (-10))*b))*a + (((((((-20)*b + (-632))*b + (-20))*b + (8))*b + (-4))*b + (4))*b^2))*a + ((((((-40)*b + (-10))*b + (60))*b + (-272))*b^2 + (10))*b^3))*a + ((((((((8)*b + (424))*b + (24))*b + (-10))*b + (4))*b + (-16))*b^2 + (2))*b^2))*a + (((((10)*b^2 + (-40))*b + (188))*b^2 + (10))*b^5))*a + (((((-106)*b + (-10))*b^2 + (-4))*b + (16))*b^6))*a + ((((10)*b + (-42))*b^2 + (-10))*b^7))*a + ((((2)*b + (-2))*b^2 + (-2))*b^6))*a

def f5c6 (a b : ℝ) : ℝ :=
  (((((((((((((1)*b + (-1))*b)*a + ((-23)*b^2))*a + (((((-4)*b + (1))*b + (1))*b + (-2))*b))*a + ((92)*b^4))*a + ((((((6)*b + (1))*b + (-4))*b + (14))*b^2 + (-1))*b))*a + ((-138)*b^6))*a + ((((((-4)*b + (-1))*b + (6))*b + (-26))*b^2 + (1))*b^3))*a + ((92)*b^8))*a + (((((1)*b^2 + (-4))*b + (18))*b^2 + (1))*b^5))*a + ((-23)*b^10))*a + ((((1)*b + (-4))*b^2 + (-1))*b^7))*a^2

def f5c7 (a b : ℝ) : ℝ :=
  ((((((-2)*b^2)*a^2 + ((8)*b^4))*a^2 + ((-12)*b^6))*a^2 + ((8)*b^8))*a^2 + ((-2)*b^10))*a^3

def factor5 (a b m : ℝ) : ℝ := (f5c0 a b) + (f5c1 a b)*m^1 + (f5c2 a b)*m^2 + (f5c3 a b)*m^3 + (f5c4 a b)*m^4 + (f5c5 a b)*m^5 + (f5c6 a b)*m^6 + (f5c7 a b)*m^7

def f6c0 (a b : ℝ) : ℝ :=
  (1)*b + (1)

def factor6 (a b m : ℝ) : ℝ := (f6c0 a b)

def f7c0 (a b : ℝ) : ℝ :=
  (1)*a

def factor7 (a b m : ℝ) : ℝ := (f7c0 a b)

def f8c0 (a b : ℝ) : ℝ :=
  (1)*a + ((-1)*b)

def factor8 (a b m : ℝ) : ℝ := (f8c0 a b)

def f9c0 (a b : ℝ) : ℝ :=
  (1)*a + ((1)*b)

def factor9 (a b m : ℝ) : ℝ := (f9c0 a b)

def f10c0 (a b : ℝ) : ℝ :=
  ((1)*b^2 + (-1))*a + ((4)*b)

def f10c1 (a b : ℝ) : ℝ :=
  ((1)*b + (-1))*a + ((4)*b)

def f10c2 (a b : ℝ) : ℝ :=
  (1)*b

def factor10 (a b m : ℝ) : ℝ := (f10c0 a b) + (f10c1 a b)*m^1 + (f10c2 a b)*m^2

def f11c0 (a b : ℝ) : ℝ :=
  (1)*b + (-1)

def factor11 (a b m : ℝ) : ℝ := (f11c0 a b)

def f12c0 (a b : ℝ) : ℝ :=
  1

def f12c1 (a b : ℝ) : ℝ :=
  1

def factor12 (a b m : ℝ) : ℝ := (f12c0 a b) + (f12c1 a b)*m^1

def f13c0 (a b : ℝ) : ℝ :=
  (1)*b

def factor13 (a b m : ℝ) : ℝ := (f13c0 a b)

def f14c0 (a b : ℝ) : ℝ :=
  (1)*a + (-1)

def factor14 (a b m : ℝ) : ℝ := (f14c0 a b)

def f15c0 (a b : ℝ) : ℝ :=
  (1)*a + (1)

def factor15 (a b m : ℝ) : ℝ := (f15c0 a b)

private def f0c0r0 (b : ℝ) : ℝ :=
  (1)*b
private theorem f0c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f0c0r0 b := by
  have id : f0c0r0 b = 1*b^2 + 1*b^1*(1-b)^1 := by unfold f0c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f0c0r1 (b : ℝ) : ℝ :=
  ((-1)*b + (2))*b
private theorem f0c0r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f0c0r1 b := by
  have id : f0c0r1 b = 1*b^2 + 2*b^1*(1-b)^1 := by unfold f0c0r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f0c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f0c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^1*(-1*f0c0 a b)=(a^0*(b-a)^1)*(f0c0r0 b) + (a^1*(b-a)^0)*(f0c0r1 b) := by
    unfold f0c0 f0c0r0 f0c0r1
    ring
  apply pos_of_mul_pos_right (a := b^1) _ (by positivity)
  rw [h]
  have s0 := f0c0r0_pos b bp hb
  have s1 := f0c0r1_pos b bp hb
  positivity

private def f0c1r0 (b : ℝ) : ℝ :=
  (1)*b
private theorem f0c1r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f0c1r0 b := by
  have id : f0c1r0 b = 1*b^2 + 1*b^1*(1-b)^1 := by unfold f0c1r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f0c1r1 (b : ℝ) : ℝ :=
  (1)*b
private theorem f0c1r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f0c1r1 b := by
  have id : f0c1r1 b = 1*b^2 + 1*b^1*(1-b)^1 := by unfold f0c1r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f0c1_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f0c1 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^1*(-1*f0c1 a b)=(a^0*(b-a)^1)*(f0c1r0 b) + (a^1*(b-a)^0)*(f0c1r1 b) := by
    unfold f0c1 f0c1r0 f0c1r1
    ring
  apply pos_of_mul_pos_right (a := b^1) _ (by positivity)
  rw [h]
  have s0 := f0c1r0_pos b bp hb
  have s1 := f0c1r1_pos b bp hb
  positivity

theorem factor0_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor0 a b m≠0 := by
  have t0 := f0c0_sign a b ha hab hb
  have t1 := f0c1_sign a b ha hab hb
  have eq : -1*factor0 a b m=(-1*f0c0 a b) + (-1*f0c1 a b)*m^1 := by unfold factor0; ring
  have pos : 0 < -1*factor0 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

private def f1c0r0 (b : ℝ) : ℝ :=
  1
private theorem f1c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f1c0r0 b := by
  have id : f1c0r0 b = 1*b^2 + 2*b^1*(1-b)^1 + 1*(1-b)^2 := by unfold f1c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f1c0r1 (b : ℝ) : ℝ :=
  1
private theorem f1c0r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f1c0r1 b := by
  have id : f1c0r1 b = 1*b^2 + 2*b^1*(1-b)^1 + 1*(1-b)^2 := by unfold f1c0r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f1c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0<1*f1c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^1*(1*f1c0 a b)=(a^0*(b-a)^1)*(f1c0r0 b) + (a^1*(b-a)^0)*(f1c0r1 b) := by
    unfold f1c0 f1c0r0 f1c0r1
    ring
  apply pos_of_mul_pos_right (a := b^1) _ (by positivity)
  rw [h]
  have s0 := f1c0r0_pos b bp hb
  have s1 := f1c0r1_pos b bp hb
  positivity

private def f1c1r1 (b : ℝ) : ℝ :=
  (1)*b
private theorem f1c1r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f1c1r1 b := by
  have id : f1c1r1 b = 1*b^2 + 1*b^1*(1-b)^1 := by unfold f1c1r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f1c1_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0<1*f1c1 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^1*(1*f1c1 a b)=(a^1*(b-a)^0)*(f1c1r1 b) := by
    unfold f1c1 f1c1r1
    ring
  apply pos_of_mul_pos_right (a := b^1) _ (by positivity)
  rw [h]
  have s1 := f1c1r1_pos b bp hb
  positivity

private def f1c2r1 (b : ℝ) : ℝ :=
  (1)*b^2
private theorem f1c2r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f1c2r1 b := by
  have id : f1c2r1 b = 1*b^2 := by unfold f1c2r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f1c2_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0<1*f1c2 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^1*(1*f1c2 a b)=(a^1*(b-a)^0)*(f1c2r1 b) := by
    unfold f1c2 f1c2r1
    ring
  apply pos_of_mul_pos_right (a := b^1) _ (by positivity)
  rw [h]
  have s1 := f1c2r1_pos b bp hb
  positivity

theorem factor1_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor1 a b m≠0 := by
  have t0 := f1c0_sign a b ha hab hb
  have t1 := f1c1_sign a b ha hab hb
  have t2 := f1c2_sign a b ha hab hb
  have eq : 1*factor1 a b m=(1*f1c0 a b) + (1*f1c1 a b)*m^1 + (1*f1c2 a b)*m^2 := by unfold factor1; ring
  have pos : 0<1*factor1 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

theorem factor2_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor2 a b m≠0 := by
  have h : factor2 a b m = ((m+2)*a-1/2)^2+3/4+(m+2)^2*a*(b-a) := by
    unfold factor2 f2c0 f2c1 f2c2
    ring
  rw [h]
  have pos := sub_pos.mpr hab
  positivity

private def f3c0r0 (b : ℝ) : ℝ :=
  (((3)*b + (6))*b + (3))*b
private theorem f3c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f3c0r0 b := by
  have id : f3c0r0 b = 12*b^4 + 24*b^3*(1-b)^1 + 15*b^2*(1-b)^2 + 3*b^1*(1-b)^3 := by unfold f3c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f3c0r1 (b : ℝ) : ℝ :=
  (((6)*b + (12))*b + (6))*b
private theorem f3c0r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f3c0r1 b := by
  have id : f3c0r1 b = 24*b^4 + 48*b^3*(1-b)^1 + 30*b^2*(1-b)^2 + 6*b^1*(1-b)^3 := by unfold f3c0r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f3c0r2 (b : ℝ) : ℝ :=
  ((((-1)*b + (1))*b + (5))*b + (3))*b
private theorem f3c0r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f3c0r2 b := by
  have id : f3c0r2 b = 8*b^4 + 20*b^3*(1-b)^1 + 14*b^2*(1-b)^2 + 3*b^1*(1-b)^3 := by unfold f3c0r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f3c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f3c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^2*(-1*f3c0 a b)=(a^0*(b-a)^2)*(f3c0r0 b) + (a^1*(b-a)^1)*(f3c0r1 b) + (a^2*(b-a)^0)*(f3c0r2 b) := by
    unfold f3c0 f3c0r0 f3c0r1 f3c0r2
    ring
  apply pos_of_mul_pos_right (a := b^2) _ (by positivity)
  rw [h]
  have s0 := f3c0r0_pos b bp hb
  have s1 := f3c0r1_pos b bp hb
  have s2 := f3c0r2_pos b bp hb
  positivity

private def f3c1r0 (b : ℝ) : ℝ :=
  (((4)*b + (4))*b + (4))*b
private theorem f3c1r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f3c1r0 b := by
  have id : f3c1r0 b = 12*b^4 + 24*b^3*(1-b)^1 + 16*b^2*(1-b)^2 + 4*b^1*(1-b)^3 := by unfold f3c1r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f3c1r1 (b : ℝ) : ℝ :=
  (((8)*b + (8))*b + (8))*b
private theorem f3c1r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f3c1r1 b := by
  have id : f3c1r1 b = 24*b^4 + 48*b^3*(1-b)^1 + 32*b^2*(1-b)^2 + 8*b^1*(1-b)^3 := by unfold f3c1r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f3c1r2 (b : ℝ) : ℝ :=
  ((4)*b + (4))*b
private theorem f3c1r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f3c1r2 b := by
  have id : f3c1r2 b = 8*b^4 + 20*b^3*(1-b)^1 + 16*b^2*(1-b)^2 + 4*b^1*(1-b)^3 := by unfold f3c1r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f3c1_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f3c1 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^2*(-1*f3c1 a b)=(a^0*(b-a)^2)*(f3c1r0 b) + (a^1*(b-a)^1)*(f3c1r1 b) + (a^2*(b-a)^0)*(f3c1r2 b) := by
    unfold f3c1 f3c1r0 f3c1r1 f3c1r2
    ring
  apply pos_of_mul_pos_right (a := b^2) _ (by positivity)
  rw [h]
  have s0 := f3c1r0_pos b bp hb
  have s1 := f3c1r1_pos b bp hb
  have s2 := f3c1r2_pos b bp hb
  positivity

private def f3c2r0 (b : ℝ) : ℝ :=
  (((1)*b + (1))*b + (1))*b
private theorem f3c2r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f3c2r0 b := by
  have id : f3c2r0 b = 3*b^4 + 6*b^3*(1-b)^1 + 4*b^2*(1-b)^2 + 1*b^1*(1-b)^3 := by unfold f3c2r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f3c2r1 (b : ℝ) : ℝ :=
  (((2)*b + (2))*b + (2))*b
private theorem f3c2r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f3c2r1 b := by
  have id : f3c2r1 b = 6*b^4 + 12*b^3*(1-b)^1 + 8*b^2*(1-b)^2 + 2*b^1*(1-b)^3 := by unfold f3c2r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f3c2r2 (b : ℝ) : ℝ :=
  ((1)*b + (1))*b
private theorem f3c2r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f3c2r2 b := by
  have id : f3c2r2 b = 2*b^4 + 5*b^3*(1-b)^1 + 4*b^2*(1-b)^2 + 1*b^1*(1-b)^3 := by unfold f3c2r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f3c2_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f3c2 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^2*(-1*f3c2 a b)=(a^0*(b-a)^2)*(f3c2r0 b) + (a^1*(b-a)^1)*(f3c2r1 b) + (a^2*(b-a)^0)*(f3c2r2 b) := by
    unfold f3c2 f3c2r0 f3c2r1 f3c2r2
    ring
  apply pos_of_mul_pos_right (a := b^2) _ (by positivity)
  rw [h]
  have s0 := f3c2r0_pos b bp hb
  have s1 := f3c2r1_pos b bp hb
  have s2 := f3c2r2_pos b bp hb
  positivity

theorem factor3_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor3 a b m≠0 := by
  have t0 := f3c0_sign a b ha hab hb
  have t1 := f3c1_sign a b ha hab hb
  have t2 := f3c2_sign a b ha hab hb
  have eq : -1*factor3 a b m=(-1*f3c0 a b) + (-1*f3c1 a b)*m^1 + (-1*f3c2 a b)*m^2 := by unfold factor3; ring
  have pos : 0 < -1*factor3 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

private def f4c0r0 (b : ℝ) : ℝ :=
  (3)*b^4
private theorem f4c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c0r0 b := by
  have id : f4c0r0 b = 3*b^7 + 9*b^6*(1-b)^1 + 9*b^5*(1-b)^2 + 3*b^4*(1-b)^3 := by unfold f4c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c0r1 (b : ℝ) : ℝ :=
  (((-12)*b + (18))*b + (10))*b^3
private theorem f4c0r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c0r1 b := by
  have id : f4c0r1 b = 16*b^7 + 70*b^6*(1-b)^1 + 102*b^5*(1-b)^2 + 58*b^4*(1-b)^3 + 10*b^3*(1-b)^4 := by unfold f4c0r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c0r2 (b : ℝ) : ℝ :=
  (((((7)*b + (-60))*b + (29))*b + (50))*b + (3))*b^2
private theorem f4c0r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c0r2 b := by
  have id : f4c0r2 b = 29*b^7 + 189*b^6*(1-b)^1 + 357*b^5*(1-b)^2 + 259*b^4*(1-b)^3 + 65*b^3*(1-b)^4 + 3*b^2*(1-b)^5 := by unfold f4c0r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c0r3 (b : ℝ) : ℝ :=
  ((((((-3)*b + (28))*b + (-101))*b + (-4))*b + (88))*b + (12))*b^2
private theorem f4c0r3_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c0r3 b := by
  have id : f4c0r3 b = 20*b^7 + 226*b^6*(1-b)^1 + 535*b^5*(1-b)^2 + 468*b^4*(1-b)^3 + 148*b^3*(1-b)^4 + 12*b^2*(1-b)^5 := by unfold f4c0r3; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c0r4 (b : ℝ) : ℝ :=
  ((((((-9)*b + (38))*b + (-63))*b + (-44))*b + (64))*b + (18))*b^2
private theorem f4c0r4_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c0r4 b := by
  have id : f4c0r4 b = 4*b^7 + 126*b^6*(1-b)^1 + 369*b^5*(1-b)^2 + 392*b^4*(1-b)^3 + 154*b^3*(1-b)^4 + 18*b^2*(1-b)^5 := by unfold f4c0r4; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c0r5 (b : ℝ) : ℝ :=
  ((((((-8)*b + (20))*b + (-6))*b + (-32))*b + (14))*b + (12))*b^2
private theorem f4c0r5_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c0r5 b := by
  have id : f4c0r5 b = 28*b^6*(1-b)^1 + 102*b^5*(1-b)^2 + 144*b^4*(1-b)^3 + 74*b^3*(1-b)^4 + 12*b^2*(1-b)^5 := by unfold f4c0r5; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c0r6 (b : ℝ) : ℝ :=
  ((((((-2)*b + (3))*b + (4))*b + (-6))*b + (-2))*b + (3))*b^2
private theorem f4c0r6_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c0r6 b := by
  have id : f4c0r6 b = 4*b^5*(1-b)^2 + 16*b^4*(1-b)^3 + 13*b^3*(1-b)^4 + 3*b^2*(1-b)^5 := by unfold f4c0r6; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f4c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f4c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^6*(-1*f4c0 a b)=(a^0*(b-a)^6)*(f4c0r0 b) + (a^1*(b-a)^5)*(f4c0r1 b) + (a^2*(b-a)^4)*(f4c0r2 b) + (a^3*(b-a)^3)*(f4c0r3 b) + (a^4*(b-a)^2)*(f4c0r4 b) + (a^5*(b-a)^1)*(f4c0r5 b) + (a^6*(b-a)^0)*(f4c0r6 b) := by
    unfold f4c0 f4c0r0 f4c0r1 f4c0r2 f4c0r3 f4c0r4 f4c0r5 f4c0r6
    ring
  apply pos_of_mul_pos_right (a := b^6) _ (by positivity)
  rw [h]
  have s0 := f4c0r0_pos b bp hb
  have s1 := f4c0r1_pos b bp hb
  have s2 := f4c0r2_pos b bp hb
  have s3 := f4c0r3_pos b bp hb
  have s4 := f4c0r4_pos b bp hb
  have s5 := f4c0r5_pos b bp hb
  have s6 := f4c0r6_pos b bp hb
  positivity

private def f4c1r0 (b : ℝ) : ℝ :=
  (4)*b^4
private theorem f4c1r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c1r0 b := by
  have id : f4c1r0 b = 4*b^7 + 12*b^6*(1-b)^1 + 12*b^5*(1-b)^2 + 4*b^4*(1-b)^3 := by unfold f4c1r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c1r1 (b : ℝ) : ℝ :=
  (((-18)*b + (24))*b + (18))*b^3
private theorem f4c1r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c1r1 b := by
  have id : f4c1r1 b = 24*b^7 + 108*b^6*(1-b)^1 + 162*b^5*(1-b)^2 + 96*b^4*(1-b)^3 + 18*b^3*(1-b)^4 := by unfold f4c1r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c1r2 (b : ℝ) : ℝ :=
  (((((-2)*b + (-90))*b + (50))*b + (90))*b + (2))*b^2
private theorem f4c1r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c1r2 b := by
  have id : f4c1r2 b = 50*b^7 + 338*b^6*(1-b)^1 + 620*b^5*(1-b)^2 + 430*b^4*(1-b)^3 + 100*b^3*(1-b)^4 + 2*b^2*(1-b)^5 := by unfold f4c1r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c1r3 (b : ℝ) : ℝ :=
  (((((-8)*b + (-162))*b + (40))*b + (162))*b + (8))*b^2
private theorem f4c1r3_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c1r3 b := by
  have id : f4c1r3 b = 40*b^7 + 476*b^6*(1-b)^1 + 1010*b^5*(1-b)^2 + 768*b^4*(1-b)^3 + 202*b^3*(1-b)^4 + 8*b^2*(1-b)^5 := by unfold f4c1r3; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c1r4 (b : ℝ) : ℝ :=
  (((((-6)*b + (-126))*b + (2))*b + (126))*b + (12))*b^2
private theorem f4c1r4_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c1r4 b := by
  have id : f4c1r4 b = 8*b^7 + 312*b^6*(1-b)^1 + 756*b^5*(1-b)^2 + 626*b^4*(1-b)^3 + 186*b^3*(1-b)^4 + 12*b^2*(1-b)^5 := by unfold f4c1r4; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c1r5 (b : ℝ) : ℝ :=
  (((((4)*b + (-36))*b + (-12))*b + (36))*b + (8))*b^2
private theorem f4c1r5_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c1r5 b := by
  have id : f4c1r5 b = 80*b^6*(1-b)^1 + 224*b^5*(1-b)^2 + 212*b^4*(1-b)^3 + 76*b^3*(1-b)^4 + 8*b^2*(1-b)^5 := by unfold f4c1r5; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c1r6 (b : ℝ) : ℝ :=
  (((2)*b^2 + (-4))*b^2 + (2))*b^2
private theorem f4c1r6_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c1r6 b := by
  have id : f4c1r6 b = 8*b^5*(1-b)^2 + 16*b^4*(1-b)^3 + 10*b^3*(1-b)^4 + 2*b^2*(1-b)^5 := by unfold f4c1r6; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f4c1_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f4c1 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^6*(-1*f4c1 a b)=(a^0*(b-a)^6)*(f4c1r0 b) + (a^1*(b-a)^5)*(f4c1r1 b) + (a^2*(b-a)^4)*(f4c1r2 b) + (a^3*(b-a)^3)*(f4c1r3 b) + (a^4*(b-a)^2)*(f4c1r4 b) + (a^5*(b-a)^1)*(f4c1r5 b) + (a^6*(b-a)^0)*(f4c1r6 b) := by
    unfold f4c1 f4c1r0 f4c1r1 f4c1r2 f4c1r3 f4c1r4 f4c1r5 f4c1r6
    ring
  apply pos_of_mul_pos_right (a := b^6) _ (by positivity)
  rw [h]
  have s0 := f4c1r0_pos b bp hb
  have s1 := f4c1r1_pos b bp hb
  have s2 := f4c1r2_pos b bp hb
  have s3 := f4c1r3_pos b bp hb
  have s4 := f4c1r4_pos b bp hb
  have s5 := f4c1r5_pos b bp hb
  have s6 := f4c1r6_pos b bp hb
  positivity

private def f4c2r0 (b : ℝ) : ℝ :=
  (1)*b^4
private theorem f4c2r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c2r0 b := by
  have id : f4c2r0 b = 1*b^7 + 3*b^6*(1-b)^1 + 3*b^5*(1-b)^2 + 1*b^4*(1-b)^3 := by unfold f4c2r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c2r1 (b : ℝ) : ℝ :=
  (((-11)*b + (6))*b + (11))*b^3
private theorem f4c2r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c2r1 b := by
  have id : f4c2r1 b = 6*b^7 + 40*b^6*(1-b)^1 + 73*b^5*(1-b)^2 + 50*b^4*(1-b)^3 + 11*b^3*(1-b)^4 := by unfold f4c2r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c2r2 (b : ℝ) : ℝ :=
  ((((-3)*b + (-55))*b + (15))*b + (55))*b^3
private theorem f4c2r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c2r2 b := by
  have id : f4c2r2 b = 12*b^7 + 152*b^6*(1-b)^1 + 320*b^5*(1-b)^2 + 235*b^4*(1-b)^3 + 55*b^3*(1-b)^4 := by unfold f4c2r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c2r3 (b : ℝ) : ℝ :=
  ((((-12)*b + (-99))*b + (20))*b + (99))*b^3
private theorem f4c2r3_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c2r3 b := by
  have id : f4c2r3 b = 8*b^7 + 246*b^6*(1-b)^1 + 555*b^5*(1-b)^2 + 416*b^4*(1-b)^3 + 99*b^3*(1-b)^4 := by unfold f4c2r3; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c2r4 (b : ℝ) : ℝ :=
  ((((-14)*b + (-77))*b + (14))*b + (77))*b^3
private theorem f4c2r4_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c2r4 b := by
  have id : f4c2r4 b = 182*b^6*(1-b)^1 + 427*b^5*(1-b)^2 + 322*b^4*(1-b)^3 + 77*b^3*(1-b)^4 := by unfold f4c2r4; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c2r5 (b : ℝ) : ℝ :=
  ((((-4)*b + (-22))*b + (4))*b + (22))*b^3
private theorem f4c2r5_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c2r5 b := by
  have id : f4c2r5 b = 52*b^6*(1-b)^1 + 122*b^5*(1-b)^2 + 92*b^4*(1-b)^3 + 22*b^3*(1-b)^4 := by unfold f4c2r5; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f4c2_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f4c2 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^6*(-1*f4c2 a b)=(a^0*(b-a)^6)*(f4c2r0 b) + (a^1*(b-a)^5)*(f4c2r1 b) + (a^2*(b-a)^4)*(f4c2r2 b) + (a^3*(b-a)^3)*(f4c2r3 b) + (a^4*(b-a)^2)*(f4c2r4 b) + (a^5*(b-a)^1)*(f4c2r5 b) := by
    unfold f4c2 f4c2r0 f4c2r1 f4c2r2 f4c2r3 f4c2r4 f4c2r5
    ring
  apply pos_of_mul_pos_right (a := b^6) _ (by positivity)
  rw [h]
  have s0 := f4c2r0_pos b bp hb
  have s1 := f4c2r1_pos b bp hb
  have s2 := f4c2r2_pos b bp hb
  have s3 := f4c2r3_pos b bp hb
  have s4 := f4c2r4_pos b bp hb
  have s5 := f4c2r5_pos b bp hb
  positivity

private def f4c3r1 (b : ℝ) : ℝ :=
  ((-2)*b^2 + (2))*b^3
private theorem f4c3r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c3r1 b := by
  have id : f4c3r1 b = 4*b^6*(1-b)^1 + 10*b^5*(1-b)^2 + 8*b^4*(1-b)^3 + 2*b^3*(1-b)^4 := by unfold f4c3r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c3r2 (b : ℝ) : ℝ :=
  ((-10)*b^2 + (10))*b^3
private theorem f4c3r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c3r2 b := by
  have id : f4c3r2 b = 20*b^6*(1-b)^1 + 50*b^5*(1-b)^2 + 40*b^4*(1-b)^3 + 10*b^3*(1-b)^4 := by unfold f4c3r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c3r3 (b : ℝ) : ℝ :=
  ((-18)*b^2 + (18))*b^3
private theorem f4c3r3_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c3r3 b := by
  have id : f4c3r3 b = 36*b^6*(1-b)^1 + 90*b^5*(1-b)^2 + 72*b^4*(1-b)^3 + 18*b^3*(1-b)^4 := by unfold f4c3r3; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c3r4 (b : ℝ) : ℝ :=
  ((-14)*b^2 + (14))*b^3
private theorem f4c3r4_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c3r4 b := by
  have id : f4c3r4 b = 28*b^6*(1-b)^1 + 70*b^5*(1-b)^2 + 56*b^4*(1-b)^3 + 14*b^3*(1-b)^4 := by unfold f4c3r4; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f4c3r5 (b : ℝ) : ℝ :=
  ((-4)*b^2 + (4))*b^3
private theorem f4c3r5_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f4c3r5 b := by
  have id : f4c3r5 b = 8*b^6*(1-b)^1 + 20*b^5*(1-b)^2 + 16*b^4*(1-b)^3 + 4*b^3*(1-b)^4 := by unfold f4c3r5; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f4c3_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f4c3 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^6*(-1*f4c3 a b)=(a^1*(b-a)^5)*(f4c3r1 b) + (a^2*(b-a)^4)*(f4c3r2 b) + (a^3*(b-a)^3)*(f4c3r3 b) + (a^4*(b-a)^2)*(f4c3r4 b) + (a^5*(b-a)^1)*(f4c3r5 b) := by
    unfold f4c3 f4c3r1 f4c3r2 f4c3r3 f4c3r4 f4c3r5
    ring
  apply pos_of_mul_pos_right (a := b^6) _ (by positivity)
  rw [h]
  have s1 := f4c3r1_pos b bp hb
  have s2 := f4c3r2_pos b bp hb
  have s3 := f4c3r3_pos b bp hb
  have s4 := f4c3r4_pos b bp hb
  have s5 := f4c3r5_pos b bp hb
  positivity

theorem factor4_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor4 a b m≠0 := by
  have t0 := f4c0_sign a b ha hab hb
  have t1 := f4c1_sign a b ha hab hb
  have t2 := f4c2_sign a b ha hab hb
  have t3 := f4c3_sign a b ha hab hb
  have eq : -1*factor4 a b m=(-1*f4c0 a b) + (-1*f4c1 a b)*m^1 + (-1*f4c2 a b)*m^2 + (-1*f4c3 a b)*m^3 := by unfold factor4; ring
  have pos : 0 < -1*factor4 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

private def f5c0r0 (b : ℝ) : ℝ :=
  ((((-12)*b + (-12))*b + (12))*b + (12))*b^5
private theorem f5c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c0r0 b := by
  have id : f5c0r0 b = 48*b^16*(1-b)^1 + 480*b^15*(1-b)^2 + 2172*b^14*(1-b)^3 + 5868*b^13*(1-b)^4 + 10512*b^12*(1-b)^5 + 13104*b^11*(1-b)^6 + 11592*b^10*(1-b)^7 + 7272*b^9*(1-b)^8 + 3168*b^8*(1-b)^9 + 912*b^7*(1-b)^10 + 156*b^6*(1-b)^11 + 12*b^5*(1-b)^12 := by unfold f5c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c0r1 (b : ℝ) : ℝ :=
  ((((((-24)*b + (12))*b + (-84))*b + (-144))*b + (132))*b + (156))*b^5
private theorem f5c0r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c0r1 b := by
  have id : f5c0r1 b = 48*b^17 + 1056*b^16*(1-b)^1 + 7884*b^15*(1-b)^2 + 31596*b^14*(1-b)^3 + 79956*b^13*(1-b)^4 + 137832*b^12*(1-b)^5 + 168000*b^11*(1-b)^6 + 146880*b^10*(1-b)^7 + 91776*b^9*(1-b)^8 + 40056*b^8*(1-b)^9 + 11604*b^7*(1-b)^10 + 2004*b^6*(1-b)^11 + 156*b^5*(1-b)^12 := by unfold f5c0r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c0r2 (b : ℝ) : ℝ :=
  ((((((((-3)*b + (87))*b + (-174))*b + (90))*b + (-147))*b + (-789))*b + (636))*b + (924))*b^5
private theorem f5c0r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c0r2 b := by
  have id : f5c0r2 b = 624*b^17 + 8880*b^16*(1-b)^1 + 55308*b^15*(1-b)^2 + 201852*b^14*(1-b)^3 + 484548*b^13*(1-b)^4 + 810195*b^12*(1-b)^5 + 970959*b^11*(1-b)^6 + 842262*b^10*(1-b)^7 + 525582*b^9*(1-b)^8 + 230223*b^8*(1-b)^9 + 67191*b^7*(1-b)^10 + 11724*b^6*(1-b)^11 + 924*b^5*(1-b)^12 := by unfold f5c0r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c0r3 (b : ℝ) : ℝ :=
  (((((((((9)*b + (-96))*b + (833))*b + (-288))*b + (227))*b + (324))*b + (-2677))*b + (1764))*b + (3312))*b^5
private theorem f5c0r3_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c0r3 b := by
  have id : f5c0r3 b = 3408*b^17 + 39648*b^16*(1-b)^1 + 218708*b^15*(1-b)^2 + 744044*b^14*(1-b)^3 + 1718048*b^13*(1-b)^4 + 2815858*b^12*(1-b)^5 + 3345475*b^11*(1-b)^6 + 2897176*b^10*(1-b)^7 + 1813178*b^9*(1-b)^8 + 799214*b^8*(1-b)^9 + 235319*b^7*(1-b)^10 + 41508*b^6*(1-b)^11 + 3312*b^5*(1-b)^12 := by unfold f5c0r3; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c0r4 (b : ℝ) : ℝ :=
  ((((((((((-3)*b + (86))*b + (-820))*b + (3275))*b + (1137))*b + (144))*b + (1642))*b + (-6481))*b + (3108))*b + (8040))*b^5
private theorem f5c0r4_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c0r4 b := by
  have id : f5c0r4 b = 10128*b^17 + 105632*b^16*(1-b)^1 + 538388*b^15*(1-b)^2 + 1747328*b^14*(1-b)^3 + 3946308*b^13*(1-b)^4 + 6428027*b^12*(1-b)^5 + 7657040*b^11*(1-b)^6 + 6677001*b^10*(1-b)^7 + 4215897*b^9*(1-b)^8 + 1876572*b^8*(1-b)^9 + 558347*b^7*(1-b)^10 + 99588*b^6*(1-b)^11 + 8040*b^5*(1-b)^12 := by unfold f5c0r4; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c0r5 (b : ℝ) : ℝ :=
  (((((((((404)*b + (-3380))*b + (6620))*b + (6404))*b + (-12))*b + (2196))*b + (-12172))*b + (3612))*b + (13992))*b^5
private theorem f5c0r5_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c0r5 b := by
  have id : f5c0r5 b = 17664*b^17 + 174848*b^16*(1-b)^1 + 855520*b^15*(1-b)^2 + 2721728*b^14*(1-b)^3 + 6144680*b^13*(1-b)^4 + 10129912*b^12*(1-b)^5 + 12276808*b^11*(1-b)^6 + 10898348*b^10*(1-b)^7 + 6994032*b^9*(1-b)^8 + 3157376*b^8*(1-b)^9 + 951032*b^7*(1-b)^10 + 171516*b^6*(1-b)^11 + 13992*b^5*(1-b)^12 := by unfold f5c0r5; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c0r6 (b : ℝ) : ℝ :=
  (((((((((((-9)*b + (93))*b + (1205))*b + (-7935))*b + (6651))*b + (14331))*b + (1575))*b + (-237))*b + (-18374))*b + (2772))*b + (17976))*b^5
private theorem f5c0r6_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c0r6 b := by
  have id : f5c0r6 b = 18048*b^17 + 178560*b^16*(1-b)^1 + 876480*b^15*(1-b)^2 + 2835680*b^14*(1-b)^3 + 6597608*b^13*(1-b)^4 + 11278668*b^12*(1-b)^5 + 14163108*b^11*(1-b)^6 + 12965271*b^10*(1-b)^7 + 8528112*b^9*(1-b)^8 + 3923203*b^8*(1-b)^9 + 1198534*b^7*(1-b)^10 + 218484*b^6*(1-b)^11 + 17976*b^5*(1-b)^12 := by unfold f5c0r6; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c0r7 (b : ℝ) : ℝ :=
  (((((((((((-60)*b + (378))*b + (2346))*b + (-11306))*b + (1290))*b + (18738))*b + (6254))*b + (-4174))*b + (-22070))*b + (1356))*b + (17232))*b^5
private theorem f5c0r7_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c0r7 b := by
  have id : f5c0r7 b = 9984*b^17 + 106240*b^16*(1-b)^1 + 558528*b^15*(1-b)^2 + 1944320*b^14*(1-b)^3 + 4875472*b^13*(1-b)^4 + 8926808*b^12*(1-b)^5 + 11871092*b^11*(1-b)^6 + 11365330*b^10*(1-b)^7 + 7729118*b^9*(1-b)^8 + 3640746*b^8*(1-b)^9 + 1130158*b^7*(1-b)^10 + 208140*b^6*(1-b)^11 + 17232*b^5*(1-b)^12 := by unfold f5c0r7; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c0r8 (b : ℝ) : ℝ :=
  (((((((((((((1)*b + (-2))*b + (-170))*b + (736))*b + (2918))*b + (-10092))*b + (-4436))*b + (15616))*b + (10869))*b + (-5490))*b + (-20282))*b + (384))*b + (12252))*b^5
private theorem f5c0r8_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c0r8 b := by
  have id : f5c0r8 b = 2304*b^17 + 31744*b^16*(1-b)^1 + 203776*b^15*(1-b)^2 + 841792*b^14*(1-b)^3 + 2433808*b^13*(1-b)^4 + 4978080*b^12*(1-b)^5 + 7187084*b^11*(1-b)^6 + 7301392*b^10*(1-b)^7 + 5176869*b^9*(1-b)^8 + 2508250*b^8*(1-b)^9 + 792574*b^7*(1-b)^10 + 147408*b^6*(1-b)^11 + 12252*b^5*(1-b)^12 := by unfold f5c0r8; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c0r9 (b : ℝ) : ℝ :=
  (((((((((((((4)*b + (-8))*b + (-260))*b + (856))*b + (2316))*b + (-5864))*b + (-5552))*b + (8472))*b + (10708))*b + (-3504))*b + (-13516))*b + (48))*b + (6300))*b^5
private theorem f5c0r9_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c0r9 b := by
  have id : f5c0r9 b = 3072*b^16*(1-b)^1 + 36096*b^15*(1-b)^2 + 214272*b^14*(1-b)^3 + 790272*b^13*(1-b)^4 + 1902624*b^12*(1-b)^5 + 3064256*b^11*(1-b)^6 + 3351512*b^10*(1-b)^7 + 2497372*b^9*(1-b)^8 + 1249976*b^8*(1-b)^9 + 402812*b^7*(1-b)^10 + 75648*b^6*(1-b)^11 + 6300*b^5*(1-b)^12 := by unfold f5c0r9; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c0r10 (b : ℝ) : ℝ :=
  ((((((((((((7)*b + (-14))*b + (-225))*b + (600))*b + (1242))*b + (-2324))*b + (-3482))*b + (2904))*b + (6323))*b + (-1166))*b + (-6085))*b^2 + (2220))*b^5
private theorem f5c0r10_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c0r10 b := by
  have id : f5c0r10 b = 2304*b^15*(1-b)^2 + 28672*b^14*(1-b)^3 + 155776*b^13*(1-b)^4 + 469760*b^12*(1-b)^5 + 869376*b^11*(1-b)^6 + 1039552*b^10*(1-b)^7 + 820904*b^9*(1-b)^8 + 426384*b^8*(1-b)^9 + 140435*b^7*(1-b)^10 + 26640*b^6*(1-b)^11 + 2220*b^5*(1-b)^12 := by unfold f5c0r10; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c0r11 (b : ℝ) : ℝ :=
  ((((((((((((7)*b + (-14))*b + (-105))*b + (216))*b + (478))*b + (-564))*b + (-1354))*b + (536))*b + (2139))*b + (-174))*b + (-1645))*b^2 + (480))*b^5
private theorem f5c0r11_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c0r11 b := by
  have id : f5c0r11 b = 1536*b^14*(1-b)^3 + 16064*b^13*(1-b)^4 + 66048*b^12*(1-b)^5 + 145744*b^11*(1-b)^6 + 194144*b^10*(1-b)^7 + 164148*b^9*(1-b)^8 + 88976*b^8*(1-b)^9 + 30035*b^7*(1-b)^10 + 5760*b^6*(1-b)^11 + 480*b^5*(1-b)^12 := by unfold f5c0r11; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c0r12 (b : ℝ) : ℝ :=
  ((((((((((((3)*b + (-6))*b + (-21))*b + (24))*b + (102))*b + (-36))*b + (-258))*b + (24))*b + (327))*b + (-6))*b + (-201))*b^2 + (48))*b^5
private theorem f5c0r12_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c0r12 b := by
  have id : f5c0r12 b = 576*b^13*(1-b)^4 + 3840*b^12*(1-b)^5 + 10704*b^11*(1-b)^6 + 16320*b^10*(1-b)^7 + 14988*b^9*(1-b)^8 + 8544*b^8*(1-b)^9 + 2967*b^7*(1-b)^10 + 576*b^6*(1-b)^11 + 48*b^5*(1-b)^12 := by unfold f5c0r12; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f5c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f5c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^12*(-1*f5c0 a b)=(a^0*(b-a)^12)*(f5c0r0 b) + (a^1*(b-a)^11)*(f5c0r1 b) + (a^2*(b-a)^10)*(f5c0r2 b) + (a^3*(b-a)^9)*(f5c0r3 b) + (a^4*(b-a)^8)*(f5c0r4 b) + (a^5*(b-a)^7)*(f5c0r5 b) + (a^6*(b-a)^6)*(f5c0r6 b) + (a^7*(b-a)^5)*(f5c0r7 b) + (a^8*(b-a)^4)*(f5c0r8 b) + (a^9*(b-a)^3)*(f5c0r9 b) + (a^10*(b-a)^2)*(f5c0r10 b) + (a^11*(b-a)^1)*(f5c0r11 b) + (a^12*(b-a)^0)*(f5c0r12 b) := by
    unfold f5c0 f5c0r0 f5c0r1 f5c0r2 f5c0r3 f5c0r4 f5c0r5 f5c0r6 f5c0r7 f5c0r8 f5c0r9 f5c0r10 f5c0r11 f5c0r12
    ring
  apply pos_of_mul_pos_right (a := b^12) _ (by positivity)
  rw [h]
  have s0 := f5c0r0_pos b bp hb
  have s1 := f5c0r1_pos b bp hb
  have s2 := f5c0r2_pos b bp hb
  have s3 := f5c0r3_pos b bp hb
  have s4 := f5c0r4_pos b bp hb
  have s5 := f5c0r5_pos b bp hb
  have s6 := f5c0r6_pos b bp hb
  have s7 := f5c0r7_pos b bp hb
  have s8 := f5c0r8_pos b bp hb
  have s9 := f5c0r9_pos b bp hb
  have s10 := f5c0r10_pos b bp hb
  have s11 := f5c0r11_pos b bp hb
  have s12 := f5c0r12_pos b bp hb
  positivity

private def f5c1r0 (b : ℝ) : ℝ :=
  ((((-28)*b + (-12))*b + (12))*b + (28))*b^5
private theorem f5c1r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c1r0 b := by
  have id : f5c1r0 b = 96*b^16*(1-b)^1 + 960*b^15*(1-b)^2 + 4348*b^14*(1-b)^3 + 11772*b^13*(1-b)^4 + 21168*b^12*(1-b)^5 + 26544*b^11*(1-b)^6 + 23688*b^10*(1-b)^7 + 15048*b^9*(1-b)^8 + 6672*b^8*(1-b)^9 + 1968*b^7*(1-b)^10 + 348*b^6*(1-b)^11 + 28*b^5*(1-b)^12 := by unfold f5c1r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c1r1 (b : ℝ) : ℝ :=
  ((((((-74)*b + (60))*b + (-240))*b + (-104))*b + (130))*b + (356))*b^5
private theorem f5c1r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c1r1 b := by
  have id : f5c1r1 b = 128*b^17 + 2464*b^16*(1-b)^1 + 17452*b^15*(1-b)^2 + 67900*b^14*(1-b)^3 + 168650*b^13*(1-b)^4 + 287370*b^12*(1-b)^5 + 348166*b^11*(1-b)^6 + 304138*b^10*(1-b)^7 + 190890*b^9*(1-b)^8 + 84190*b^8*(1-b)^9 + 24822*b^7*(1-b)^10 + 4402*b^6*(1-b)^11 + 356*b^5*(1-b)^12 := by unfold f5c1r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c1r2 (b : ℝ) : ℝ :=
  ((((((((-22)*b + (282))*b + (-596))*b + (638))*b + (-828))*b + (-420))*b + (638))*b + (2068))*b^5
private theorem f5c1r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c1r2 b := by
  have id : f5c1r2 b = 1760*b^17 + 22696*b^16*(1-b)^1 + 132228*b^15*(1-b)^2 + 460566*b^14*(1-b)^3 + 1069592*b^13*(1-b)^4 + 1747326*b^12*(1-b)^5 + 2061810*b^11*(1-b)^6 + 1772696*b^10*(1-b)^7 + 1103216*b^9*(1-b)^8 + 485022*b^8*(1-b)^9 + 143086*b^7*(1-b)^10 + 25454*b^6*(1-b)^11 + 2068*b^5*(1-b)^12 := by unfold f5c1r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c1r3 (b : ℝ) : ℝ :=
  (((((((((72)*b + (-338))*b + (2810))*b + (-1552))*b + (2794))*b + (-1532))*b + (-1300))*b + (1902))*b + (7288))*b^5
private theorem f5c1r3_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c1r3 b := by
  have id : f5c1r3 b = 10144*b^17 + 108536*b^16*(1-b)^1 + 556808*b^15*(1-b)^2 + 1787754*b^14*(1-b)^3 + 3950980*b^13*(1-b)^4 + 6270582*b^12*(1-b)^5 + 7281326*b^11*(1-b)^6 + 6209404*b^10*(1-b)^7 + 3851896*b^9*(1-b)^8 + 1693438*b^8*(1-b)^9 + 500630*b^7*(1-b)^10 + 89358*b^6*(1-b)^11 + 7288*b^5*(1-b)^12 := by unfold f5c1r3; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c1r4 (b : ℝ) : ℝ :=
  ((((((((((-22)*b + (638))*b + (-2230))*b + (11498))*b + (358))*b + (6562))*b + (-2274))*b + (-4066))*b + (3912))*b + (17432))*b^5
private theorem f5c1r4_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c1r4 b := by
  have id : f5c1r4 b = 31808*b^17 + 306416*b^16*(1-b)^1 + 1446024*b^15*(1-b)^2 + 4391776*b^14*(1-b)^3 + 9413244*b^13*(1-b)^4 + 14744080*b^12*(1-b)^5 + 17067376*b^11*(1-b)^6 + 14580174*b^10*(1-b)^7 + 9077446*b^9*(1-b)^8 + 4007266*b^8*(1-b)^9 + 1189478*b^7*(1-b)^10 + 213096*b^6*(1-b)^11 + 17432*b^5*(1-b)^12 := by unfold f5c1r4; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c1r5 (b : ℝ) : ℝ :=
  ((((((((((-152)*b + (2290))*b + (-8056))*b + (24558))*b + (11232))*b + (9366))*b + (-5160))*b + (-11374))*b + (5976))*b + (29944))*b^5
private theorem f5c1r5_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c1r5 b := by
  have id : f5c1r5 b = 58624*b^17 + 534208*b^16*(1-b)^1 + 2406608*b^15*(1-b)^2 + 7112624*b^14*(1-b)^3 + 15134780*b^13*(1-b)^4 + 23859812*b^12*(1-b)^5 + 27972618*b^11*(1-b)^6 + 24223248*b^10*(1-b)^7 + 15259416*b^9*(1-b)^8 + 6797460*b^8*(1-b)^9 + 2030666*b^7*(1-b)^10 + 365304*b^6*(1-b)^11 + 29944*b^5*(1-b)^12 := by unfold f5c1r5; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c1r6 (b : ℝ) : ℝ :=
  (((((((((((2)*b + (-316))*b + (4260))*b + (-17392))*b + (28256))*b + (29380))*b + (10228))*b + (-12200))*b + (-23810))*b + (7056))*b + (38024))*b^5
private theorem f5c1r6_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c1r6 b := by
  have id : f5c1r6 b = 63488*b^17 + 572160*b^16*(1-b)^1 + 2564912*b^15*(1-b)^2 + 7656512*b^14*(1-b)^3 + 16698460*b^13*(1-b)^4 + 27179452*b^12*(1-b)^5 + 32889448*b^11*(1-b)^6 + 29258292*b^10*(1-b)^7 + 18815098*b^9*(1-b)^8 + 8503060*b^8*(1-b)^9 + 2563390*b^7*(1-b)^10 + 463344*b^6*(1-b)^11 + 38024*b^5*(1-b)^12 := by unfold f5c1r6; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c1r7 (b : ℝ) : ℝ :=
  ((((((((((((2)*b + (10))*b + (42))*b + (4460))*b + (-23334))*b + (14764))*b + (40310))*b + (12924))*b + (-19148))*b + (-35198))*b + (6480))*b + (36064))*b^5
private theorem f5c1r7_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c1r7 b := by
  have id : f5c1r7 b = 37376*b^17 + 355200*b^16*(1-b)^1 + 1686784*b^15*(1-b)^2 + 5385504*b^14*(1-b)^3 + 12610632*b^13*(1-b)^4 + 21909408*b^12*(1-b)^5 + 27975690*b^11*(1-b)^6 + 25931702*b^10*(1-b)^7 + 17177562*b^9*(1-b)^8 + 7919352*b^8*(1-b)^9 + 2416306*b^7*(1-b)^10 + 439248*b^6*(1-b)^11 + 36064*b^5*(1-b)^12 := by unfold f5c1r7; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c1r8 (b : ℝ) : ℝ :=
  ((((((((((((-4)*b + (14))*b + (1046))*b + (2960))*b + (-19918))*b + (-1588))*b + (34058))*b + (17708))*b + (-18670))*b + (-36290))*b + (4512))*b + (25388))*b^5
private theorem f5c1r8_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c1r8 b := by
  have id : f5c1r8 b = 9216*b^17 + 109312*b^16*(1-b)^1 + 627552*b^15*(1-b)^2 + 2372384*b^14*(1-b)^3 + 6393840*b^13*(1-b)^4 + 12371760*b^12*(1-b)^5 + 17086518*b^11*(1-b)^6 + 16745058*b^10*(1-b)^7 + 11528168*b^9*(1-b)^8 + 5451950*b^8*(1-b)^9 + 1688950*b^7*(1-b)^10 + 309168*b^6*(1-b)^11 + 25388*b^5*(1-b)^12 := by unfold f5c1r8; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c1r9 (b : ℝ) : ℝ :=
  ((((((((((((-40)*b + (-10))*b + (1566))*b + (1780))*b + (-11200))*b + (-6916))*b + (18588))*b + (17880))*b + (-11176))*b + (-25666))*b + (2262))*b + (12932))*b^5
private theorem f5c1r9_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c1r9 b := by
  have id : f5c1r9 b = 10240*b^16*(1-b)^1 + 111232*b^15*(1-b)^2 + 609792*b^14*(1-b)^3 + 2093984*b^13*(1-b)^4 + 4750112*b^12*(1-b)^5 + 7289408*b^11*(1-b)^6 + 7667976*b^10*(1-b)^7 + 5536896*b^9*(1-b)^8 + 2701614*b^8*(1-b)^9 + 852728*b^7*(1-b)^10 + 157446*b^6*(1-b)^11 + 12932*b^5*(1-b)^12 := by unfold f5c1r9; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c1r10 (b : ℝ) : ℝ :=
  ((((((((((((-56)*b + (-58))*b + (1042))*b + (1156))*b + (-4328))*b + (-5028))*b + (6508))*b + (11336))*b + (-3920))*b + (-11922))*b + (754))*b + (4516))*b^5
private theorem f5c1r10_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c1r10 b := by
  have id : f5c1r10 b = 7296*b^15*(1-b)^2 + 82432*b^14*(1-b)^3 + 412096*b^13*(1-b)^4 + 1163744*b^12*(1-b)^5 + 2046168*b^11*(1-b)^6 + 2350928*b^10*(1-b)^7 + 1799396*b^9*(1-b)^8 + 911850*b^8*(1-b)^9 + 294428*b^7*(1-b)^10 + 54946*b^6*(1-b)^11 + 4516*b^5*(1-b)^12 := by unfold f5c1r10; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c1r11 (b : ℝ) : ℝ :=
  ((((((((((((-16)*b + (-70))*b + (322))*b + (592))*b + (-1016))*b + (-2324))*b + (1276))*b + (4120))*b + (-712))*b + (-3286))*b + (146))*b + (968))*b^5
private theorem f5c1r11_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c1r11 b := by
  have id : f5c1r11 b = 4352*b^14*(1-b)^3 + 41280*b^13*(1-b)^4 + 158880*b^12*(1-b)^5 + 333984*b^11*(1-b)^6 + 429120*b^10*(1-b)^7 + 353092*b^9*(1-b)^8 + 187418*b^8*(1-b)^9 + 62208*b^7*(1-b)^10 + 11762*b^6*(1-b)^11 + 968*b^5*(1-b)^12 := by unfold f5c1r11; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c1r12 (b : ℝ) : ℝ :=
  (((((((((((-24)*b + (12))*b + (192))*b + (-48))*b + (-528))*b + (72))*b + (672))*b + (-48))*b + (-408))*b + (12))*b + (96))*b^5
private theorem f5c1r12_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c1r12 b := by
  have id : f5c1r12 b = 1344*b^13*(1-b)^4 + 8640*b^12*(1-b)^5 + 23328*b^11*(1-b)^6 + 34752*b^10*(1-b)^7 + 31380*b^9*(1-b)^8 + 17652*b^8*(1-b)^9 + 6060*b^7*(1-b)^10 + 1164*b^6*(1-b)^11 + 96*b^5*(1-b)^12 := by unfold f5c1r12; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f5c1_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f5c1 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^12*(-1*f5c1 a b)=(a^0*(b-a)^12)*(f5c1r0 b) + (a^1*(b-a)^11)*(f5c1r1 b) + (a^2*(b-a)^10)*(f5c1r2 b) + (a^3*(b-a)^9)*(f5c1r3 b) + (a^4*(b-a)^8)*(f5c1r4 b) + (a^5*(b-a)^7)*(f5c1r5 b) + (a^6*(b-a)^6)*(f5c1r6 b) + (a^7*(b-a)^5)*(f5c1r7 b) + (a^8*(b-a)^4)*(f5c1r8 b) + (a^9*(b-a)^3)*(f5c1r9 b) + (a^10*(b-a)^2)*(f5c1r10 b) + (a^11*(b-a)^1)*(f5c1r11 b) + (a^12*(b-a)^0)*(f5c1r12 b) := by
    unfold f5c1 f5c1r0 f5c1r1 f5c1r2 f5c1r3 f5c1r4 f5c1r5 f5c1r6 f5c1r7 f5c1r8 f5c1r9 f5c1r10 f5c1r11 f5c1r12
    ring
  apply pos_of_mul_pos_right (a := b^12) _ (by positivity)
  rw [h]
  have s0 := f5c1r0_pos b bp hb
  have s1 := f5c1r1_pos b bp hb
  have s2 := f5c1r2_pos b bp hb
  have s3 := f5c1r3_pos b bp hb
  have s4 := f5c1r4_pos b bp hb
  have s5 := f5c1r5_pos b bp hb
  have s6 := f5c1r6_pos b bp hb
  have s7 := f5c1r7_pos b bp hb
  have s8 := f5c1r8_pos b bp hb
  have s9 := f5c1r9_pos b bp hb
  have s10 := f5c1r10_pos b bp hb
  have s11 := f5c1r11_pos b bp hb
  have s12 := f5c1r12_pos b bp hb
  positivity

private def f5c2r0 (b : ℝ) : ℝ :=
  ((((-23)*b + (-3))*b + (3))*b + (23))*b^5
private theorem f5c2r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c2r0 b := by
  have id : f5c2r0 b = 72*b^16*(1-b)^1 + 720*b^15*(1-b)^2 + 3263*b^14*(1-b)^3 + 8847*b^13*(1-b)^4 + 15948*b^12*(1-b)^5 + 20076*b^11*(1-b)^6 + 18018*b^10*(1-b)^7 + 11538*b^9*(1-b)^8 + 5172*b^8*(1-b)^9 + 1548*b^7*(1-b)^10 + 279*b^6*(1-b)^11 + 23*b^5*(1-b)^12 := by unfold f5c2r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c2r1 (b : ℝ) : ℝ :=
  ((((((-94)*b + (87))*b + (-213))*b + (36))*b + (33))*b + (287))*b^5
private theorem f5c2r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c2r1 b := by
  have id : f5c2r1 b = 136*b^17 + 2288*b^16*(1-b)^1 + 15171*b^15*(1-b)^2 + 56595*b^14*(1-b)^3 + 136477*b^13*(1-b)^4 + 227682*b^12*(1-b)^5 + 271880*b^11*(1-b)^6 + 235448*b^10*(1-b)^7 + 147300*b^9*(1-b)^8 + 65102*b^8*(1-b)^9 + 19341*b^7*(1-b)^10 + 3477*b^6*(1-b)^11 + 287*b^5*(1-b)^12 := by unfold f5c2r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c2r2 (b : ℝ) : ℝ :=
  ((((((((-58)*b + (405))*b + (-787))*b + (972))*b + (-842))*b + (510))*b + (181))*b + (1643))*b^5
private theorem f5c2r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c2r2 b := by
  have id : f5c2r2 b = 2024*b^17 + 23636*b^16*(1-b)^1 + 127215*b^15*(1-b)^2 + 416204*b^14*(1-b)^3 + 920303*b^13*(1-b)^4 + 1447583*b^12*(1-b)^5 + 1660238*b^11*(1-b)^6 + 1398863*b^10*(1-b)^7 + 859494*b^9*(1-b)^8 + 375673*b^8*(1-b)^9 + 110939*b^7*(1-b)^10 + 19897*b^6*(1-b)^11 + 1643*b^5*(1-b)^12 := by unfold f5c2r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c2r3 (b : ℝ) : ℝ :=
  (((((((((218)*b + (-577))*b + (4085))*b + (-2329))*b + (4373))*b + (-1955))*b + (2326))*b + (663))*b + (5728))*b^5
private theorem f5c2r3_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c2r3 b := by
  have id : f5c2r3 b = 12532*b^17 + 122872*b^16*(1-b)^1 + 579151*b^15*(1-b)^2 + 1724630*b^14*(1-b)^3 + 3579483*b^13*(1-b)^4 + 5402616*b^12*(1-b)^5 + 6033444*b^11*(1-b)^6 + 4996761*b^10*(1-b)^7 + 3036203*b^9*(1-b)^8 + 1317930*b^8*(1-b)^9 + 387667*b^7*(1-b)^10 + 69399*b^6*(1-b)^11 + 5728*b^5*(1-b)^12 := by unfold f5c2r3; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c2r4 (b : ℝ) : ℝ :=
  ((((((((((-58)*b + (1928))*b + (-2613))*b + (16873))*b + (-1477))*b + (10111))*b + (-3513))*b + (5420))*b + (1767))*b + (13598))*b^5
private theorem f5c2r4_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c2r4 b := by
  have id : f5c2r4 b = 42036*b^17 + 371456*b^16*(1-b)^1 + 1602535*b^15*(1-b)^2 + 4471928*b^14*(1-b)^3 + 8907715*b^13*(1-b)^4 + 13142996*b^12*(1-b)^5 + 14513656*b^11*(1-b)^6 + 11956069*b^10*(1-b)^7 + 7244959*b^9*(1-b)^8 + 3139432*b^8*(1-b)^9 + 922325*b^7*(1-b)^10 + 164943*b^6*(1-b)^11 + 13598*b^5*(1-b)^12 := by unfold f5c2r4; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c2r5 (b : ℝ) : ℝ :=
  ((((((((((-530)*b + (6690))*b + (-7057))*b + (36588))*b + (8055))*b + (12268))*b + (-6531))*b + (6492))*b + (3471))*b + (23242))*b^5
private theorem f5c2r5_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c2r5 b := by
  have id : f5c2r5 b = 82688*b^17 + 687168*b^16*(1-b)^1 + 2811360*b^15*(1-b)^2 + 7572744*b^14*(1-b)^3 + 14851544*b^13*(1-b)^4 + 21892978*b^12*(1-b)^5 + 24330403*b^11*(1-b)^6 + 20203217*b^10*(1-b)^7 + 12323134*b^9*(1-b)^8 + 5362534*b^8*(1-b)^9 + 1578645*b^7*(1-b)^10 + 282375*b^6*(1-b)^11 + 23242*b^5*(1-b)^12 := by unfold f5c2r5; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c2r6 (b : ℝ) : ℝ :=
  (((((((((((35)*b + (-1821))*b + (11275))*b + (-12444))*b + (44169))*b + (24328))*b + (6055))*b + (-11824))*b + (1292))*b + (4977))*b + (29414))*b^5
private theorem f5c2r6_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c2r6 b := by
  have id : f5c2r6 b = 95456*b^17 + 775456*b^16*(1-b)^1 + 3128280*b^15*(1-b)^2 + 8446888*b^14*(1-b)^3 + 16870756*b^13*(1-b)^4 + 25533560*b^12*(1-b)^5 + 29140019*b^11*(1-b)^6 + 24740442*b^10*(1-b)^7 + 15338914*b^9*(1-b)^8 + 6745911*b^8*(1-b)^9 + 1997363*b^7*(1-b)^10 + 357945*b^6*(1-b)^11 + 29414*b^5*(1-b)^12 := by unfold f5c2r6; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c2r7 (b : ℝ) : ℝ :=
  ((((((((((((1)*b + (222))*b + (-2887))*b + (8930))*b + (-14808))*b + (28810))*b + (33112))*b + (-1638))*b + (-16225))*b + (-8624))*b + (5127))*b + (27820))*b^5
private theorem f5c2r7_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c2r7 b := by
  have id : f5c2r7 b = 59840*b^17 + 502976*b^16*(1-b)^1 + 2124624*b^15*(1-b)^2 + 6096720*b^14*(1-b)^3 + 13018720*b^13*(1-b)^4 + 20946192*b^12*(1-b)^5 + 25115144*b^11*(1-b)^6 + 22126378*b^10*(1-b)^7 + 14081112*b^9*(1-b)^8 + 6299920*b^8*(1-b)^9 + 1883893*b^7*(1-b)^10 + 338967*b^6*(1-b)^11 + 27820*b^5*(1-b)^12 := by unfold f5c2r7; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c2r8 (b : ℝ) : ℝ :=
  ((((((((((((-2)*b + (499))*b + (-1912))*b + (2069))*b + (-12068))*b + (9096))*b + (26580))*b + (-1608))*b + (-14866))*b + (-15339))*b + (3708))*b + (19523))*b^5
private theorem f5c2r8_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c2r8 b := by
  have id : f5c2r8 b = 15680*b^17 + 158848*b^16*(1-b)^1 + 803120*b^15*(1-b)^2 + 2725312*b^14*(1-b)^3 + 6689128*b^13*(1-b)^4 + 11947408*b^12*(1-b)^5 + 15432546*b^11*(1-b)^6 + 14323716*b^10*(1-b)^7 + 9450048*b^9*(1-b)^8 + 4330744*b^8*(1-b)^9 + 1313967*b^7*(1-b)^10 + 237984*b^6*(1-b)^11 + 19523*b^5*(1-b)^12 := by unfold f5c2r8; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c2r9 (b : ℝ) : ℝ :=
  ((((((((((((-20)*b + (460))*b + (12))*b + (-833))*b + (-6896))*b + (1276))*b + (13664))*b + (2954))*b + (-8572))*b + (-13760))*b + (1812))*b + (9903))*b^5
private theorem f5c2r9_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c2r9 b := by
  have id : f5c2r9 b = 14080*b^16*(1-b)^1 + 140800*b^15*(1-b)^2 + 703296*b^14*(1-b)^3 + 2199120*b^13*(1-b)^4 + 4585856*b^12*(1-b)^5 + 6557504*b^11*(1-b)^6 + 6518640*b^10*(1-b)^7 + 4507571*b^9*(1-b)^8 + 2132148*b^8*(1-b)^9 + 659770*b^7*(1-b)^10 + 120648*b^6*(1-b)^11 + 9903*b^5*(1-b)^12 := by unfold f5c2r9; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c2r10 (b : ℝ) : ℝ :=
  ((((((((((((-28)*b + (146))*b + (574))*b + (-337))*b + (-2832))*b + (-216))*b + (4612))*b + (4298))*b + (-2884))*b + (-7330))*b + (558))*b + (3439))*b^5
private theorem f5c2r10_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c2r10 b := by
  have id : f5c2r10 b = 9472*b^15*(1-b)^2 + 95488*b^14*(1-b)^3 + 428304*b^13*(1-b)^4 + 1104352*b^12*(1-b)^5 + 1806288*b^11*(1-b)^6 + 1963400*b^10*(1-b)^7 + 1442867*b^9*(1-b)^8 + 711086*b^8*(1-b)^9 + 225782*b^7*(1-b)^10 + 41826*b^6*(1-b)^11 + 3439*b^5*(1-b)^12 := by unfold f5c2r10; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c2r11 (b : ℝ) : ℝ :=
  ((((((((((((-8)*b + (10))*b + (222))*b + (-12))*b + (-712))*b + (-756))*b + (884))*b + (2240))*b + (-480))*b + (-2214))*b + (94))*b + (732))*b^5
private theorem f5c2r11_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c2r11 b := by
  have id : f5c2r11 b = 4864*b^14*(1-b)^3 + 40768*b^13*(1-b)^4 + 143520*b^12*(1-b)^5 + 282688*b^11*(1-b)^6 + 346608*b^10*(1-b)^7 + 276140*b^9*(1-b)^8 + 143590*b^8*(1-b)^9 + 47132*b^7*(1-b)^10 + 8878*b^6*(1-b)^11 + 732*b^5*(1-b)^12 := by unfold f5c2r11; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c2r12 (b : ℝ) : ℝ :=
  (((((((((((-6)*b + (6))*b + (96))*b + (-24))*b + (-324))*b + (36))*b + (456))*b + (-24))*b + (-294))*b + (6))*b + (72))*b^5
private theorem f5c2r12_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c2r12 b := by
  have id : f5c2r12 b = 1152*b^13*(1-b)^4 + 7008*b^12*(1-b)^5 + 18240*b^11*(1-b)^6 + 26544*b^10*(1-b)^7 + 23640*b^9*(1-b)^8 + 13206*b^8*(1-b)^9 + 4524*b^7*(1-b)^10 + 870*b^6*(1-b)^11 + 72*b^5*(1-b)^12 := by unfold f5c2r12; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f5c2_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f5c2 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^12*(-1*f5c2 a b)=(a^0*(b-a)^12)*(f5c2r0 b) + (a^1*(b-a)^11)*(f5c2r1 b) + (a^2*(b-a)^10)*(f5c2r2 b) + (a^3*(b-a)^9)*(f5c2r3 b) + (a^4*(b-a)^8)*(f5c2r4 b) + (a^5*(b-a)^7)*(f5c2r5 b) + (a^6*(b-a)^6)*(f5c2r6 b) + (a^7*(b-a)^5)*(f5c2r7 b) + (a^8*(b-a)^4)*(f5c2r8 b) + (a^9*(b-a)^3)*(f5c2r9 b) + (a^10*(b-a)^2)*(f5c2r10 b) + (a^11*(b-a)^1)*(f5c2r11 b) + (a^12*(b-a)^0)*(f5c2r12 b) := by
    unfold f5c2 f5c2r0 f5c2r1 f5c2r2 f5c2r3 f5c2r4 f5c2r5 f5c2r6 f5c2r7 f5c2r8 f5c2r9 f5c2r10 f5c2r11 f5c2r12
    ring
  apply pos_of_mul_pos_right (a := b^12) _ (by positivity)
  rw [h]
  have s0 := f5c2r0_pos b bp hb
  have s1 := f5c2r1_pos b bp hb
  have s2 := f5c2r2_pos b bp hb
  have s3 := f5c2r3_pos b bp hb
  have s4 := f5c2r4_pos b bp hb
  have s5 := f5c2r5_pos b bp hb
  have s6 := f5c2r6_pos b bp hb
  have s7 := f5c2r7_pos b bp hb
  have s8 := f5c2r8_pos b bp hb
  have s9 := f5c2r9_pos b bp hb
  have s10 := f5c2r10_pos b bp hb
  have s11 := f5c2r11_pos b bp hb
  have s12 := f5c2r12_pos b bp hb
  positivity

private def f5c3r0 (b : ℝ) : ℝ :=
  ((-8)*b^3 + (8))*b^5
private theorem f5c3r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c3r0 b := by
  have id : f5c3r0 b = 24*b^16*(1-b)^1 + 240*b^15*(1-b)^2 + 1088*b^14*(1-b)^3 + 2952*b^13*(1-b)^4 + 5328*b^12*(1-b)^5 + 6720*b^11*(1-b)^6 + 6048*b^10*(1-b)^7 + 3888*b^9*(1-b)^8 + 1752*b^8*(1-b)^9 + 528*b^7*(1-b)^10 + 96*b^6*(1-b)^11 + 8*b^5*(1-b)^12 := by unfold f5c3r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c3r1 (b : ℝ) : ℝ :=
  (((((-60)*b + (62))*b + (-84))*b + (56))*b^2 + (98))*b^5
private theorem f5c3r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c3r1 b := by
  have id : f5c3r1 b = 72*b^17 + 1056*b^16*(1-b)^1 + 6440*b^15*(1-b)^2 + 22596*b^14*(1-b)^3 + 51926*b^13*(1-b)^4 + 83356*b^12*(1-b)^5 + 96572*b^11*(1-b)^6 + 81748*b^10*(1-b)^7 + 50336*b^9*(1-b)^8 + 22036*b^8*(1-b)^9 + 6524*b^7*(1-b)^10 + 1176*b^6*(1-b)^11 + 98*b^5*(1-b)^12 := by unfold f5c3r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c3r2 (b : ℝ) : ℝ :=
  ((((((((-68)*b + (344))*b + (-536))*b + (722))*b + (-398))*b + (586))*b + (4))*b + (554))*b^5
private theorem f5c3r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c3r2 b := by
  have id : f5c3r2 b = 1208*b^17 + 12718*b^16*(1-b)^1 + 62266*b^15*(1-b)^2 + 187300*b^14*(1-b)^3 + 385062*b^13*(1-b)^4 + 569312*b^12*(1-b)^5 + 620180*b^11*(1-b)^6 + 501320*b^10*(1-b)^7 + 298400*b^9*(1-b)^8 + 127562*b^8*(1-b)^9 + 37194*b^7*(1-b)^10 + 6652*b^6*(1-b)^11 + 554*b^5*(1-b)^12 := by unfold f5c3r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c3r3 (b : ℝ) : ℝ :=
  (((((((((320)*b + (-578))*b + (3458))*b + (-1856))*b + (3378))*b + (-1156))*b + (2728))*b + (40))*b + (1918))*b^5
private theorem f5c3r3_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c3r3 b := by
  have id : f5c3r3 b = 8252*b^17 + 73502*b^16*(1-b)^1 + 313550*b^15*(1-b)^2 + 847684*b^14*(1-b)^3 + 1610634*b^13*(1-b)^4 + 2249698*b^12*(1-b)^5 + 2351538*b^11*(1-b)^6 + 1843168*b^10*(1-b)^7 + 1071744*b^9*(1-b)^8 + 450284*b^8*(1-b)^9 + 129756*b^7*(1-b)^10 + 23056*b^6*(1-b)^11 + 1918*b^5*(1-b)^12 := by unfold f5c3r3; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c3r4 (b : ℝ) : ℝ :=
  ((((((((((-68)*b + (2858))*b + (-1986))*b + (14174))*b + (-2746))*b + (8154))*b + (-2408))*b + (7426))*b + (176))*b + (4544))*b^5
private theorem f5c3r4_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c3r4 b := by
  have id : f5c3r4 b = 30124*b^17 + 241404*b^16*(1-b)^1 + 937406*b^15*(1-b)^2 + 2353066*b^14*(1-b)^3 + 4243620*b^13*(1-b)^4 + 5730120*b^12*(1-b)^5 + 5860420*b^11*(1-b)^6 + 4523846*b^10*(1-b)^7 + 2598972*b^9*(1-b)^8 + 1081212*b^8*(1-b)^9 + 309266*b^7*(1-b)^10 + 54704*b^6*(1-b)^11 + 4544*b^5*(1-b)^12 := by unfold f5c3r4; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c3r5 (b : ℝ) : ℝ :=
  ((((((((((-652)*b + (10046))*b + (-3444))*b + (30328))*b + (4))*b + (10354))*b + (-3988))*b + (12996))*b + (448))*b + (7780))*b^5
private theorem f5c3r5_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c3r5 b := by
  have id : f5c3r5 b = 63872*b^17 + 478192*b^16*(1-b)^1 + 1748168*b^15*(1-b)^2 + 4201664*b^14*(1-b)^3 + 7398278*b^13*(1-b)^4 + 9899672*b^12*(1-b)^5 + 10110132*b^11*(1-b)^6 + 7808388*b^10*(1-b)^7 + 4484302*b^9*(1-b)^8 + 1862212*b^8*(1-b)^9 + 531404*b^7*(1-b)^10 + 93808*b^6*(1-b)^11 + 7780*b^5*(1-b)^12 := by unfold f5c3r5; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c3r6 (b : ℝ) : ℝ :=
  (((((((((((26)*b + (-2382))*b + (17282))*b + (-2978))*b + (35800))*b + (6102))*b + (4846))*b + (-5406))*b + (14978))*b + (728))*b + (9884))*b^5
private theorem f5c3r6_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c3r6 b := by
  have id : f5c3r6 b = 78880*b^17 + 571168*b^16*(1-b)^1 + 2039400*b^15*(1-b)^2 + 4875768*b^14*(1-b)^3 + 8689226*b^13*(1-b)^4 + 11869104*b^12*(1-b)^5 + 12374630*b^11*(1-b)^6 + 9715982*b^10*(1-b)^7 + 5642902*b^9*(1-b)^8 + 2358894*b^8*(1-b)^9 + 675330*b^7*(1-b)^10 + 119336*b^6*(1-b)^11 + 9884*b^5*(1-b)^12 := by unfold f5c3r6; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c3r7 (b : ℝ) : ℝ :=
  (((((((((((162)*b + (-4156))*b + (14342))*b + (-924))*b + (22502))*b + (9532))*b + (-4250))*b + (-5716))*b + (10880))*b + (784))*b + (9388))*b^5
private theorem f5c3r7_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c3r7 b := by
  have id : f5c3r7 b = 52544*b^17 + 386976*b^16*(1-b)^1 + 1429760*b^15*(1-b)^2 + 3609808*b^14*(1-b)^3 + 6853736*b^13*(1-b)^4 + 9915308*b^12*(1-b)^5 + 10811602*b^11*(1-b)^6 + 8769372*b^10*(1-b)^7 + 5210326*b^9*(1-b)^8 + 2211564*b^8*(1-b)^9 + 639112*b^7*(1-b)^10 + 113440*b^6*(1-b)^11 + 9388*b^5*(1-b)^12 := by unfold f5c3r7; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c3r8 (b : ℝ) : ℝ :=
  (((((((((((352)*b + (-3480))*b + (4246))*b + (116))*b + (7010))*b + (7280))*b + (-7734))*b + (-4348))*b + (3918))*b + (560))*b + (6608))*b^5
private theorem f5c3r8_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c3r8 b := by
  have id : f5c3r8 b = 14528*b^17 + 124480*b^16*(1-b)^1 + 544736*b^15*(1-b)^2 + 1627648*b^14*(1-b)^3 + 3554088*b^13*(1-b)^4 + 5693696*b^12*(1-b)^5 + 6663478*b^11*(1-b)^6 + 5677376*b^10*(1-b)^7 + 3492804*b^9*(1-b)^8 + 1519392*b^8*(1-b)^9 + 446206*b^7*(1-b)^10 + 79856*b^6*(1-b)^11 + 6608*b^5*(1-b)^12 := by unfold f5c3r8; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c3r9 (b : ℝ) : ℝ :=
  (((((((((((300)*b + (-1168))*b + (-478))*b + (-224))*b + (2024))*b + (3312))*b + (-4556))*b + (-2176))*b + (-644))*b + (256))*b + (3354))*b^5
private theorem f5c3r9_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c3r9 b := by
  have id : f5c3r9 b = 9984*b^16*(1-b)^1 + 92160*b^15*(1-b)^2 + 416000*b^14*(1-b)^3 + 1161056*b^13*(1-b)^4 + 2164512*b^12*(1-b)^5 + 2796984*b^11*(1-b)^6 + 2552096*b^10*(1-b)^7 + 1649350*b^9*(1-b)^8 + 743344*b^8*(1-b)^9 + 223536*b^7*(1-b)^10 + 40504*b^6*(1-b)^11 + 3354*b^5*(1-b)^12 := by unfold f5c3r9; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c3r10 (b : ℝ) : ℝ :=
  (((((((((((76)*b + (-36))*b + (-278))*b + (-424))*b + (1248))*b + (1024))*b + (-804))*b + (-632))*b + (-1404))*b + (68))*b + (1162))*b^5
private theorem f5c3r10_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c3r10 b := by
  have id : f5c3r10 b = 6272*b^15*(1-b)^2 + 55680*b^14*(1-b)^3 + 219040*b^13*(1-b)^4 + 501824*b^12*(1-b)^5 + 743080*b^11*(1-b)^6 + 746104*b^10*(1-b)^7 + 516738*b^9*(1-b)^8 + 244708*b^8*(1-b)^9 + 76036*b^7*(1-b)^10 + 14012*b^6*(1-b)^11 + 1162*b^5*(1-b)^12 := by unfold f5c3r10; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c3r11 (b : ℝ) : ℝ :=
  (((((((((((8)*b + (56))*b + (-154))*b + (-176))*b + (168))*b + (192))*b + (340))*b + (-80))*b + (-608))*b + (8))*b + (246))*b^5
private theorem f5c3r11_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c3r11 b := by
  have id : f5c3r11 b = 2560*b^14*(1-b)^3 + 18656*b^13*(1-b)^4 + 59136*b^12*(1-b)^5 + 107632*b^11*(1-b)^6 + 124544*b^10*(1-b)^7 + 95350*b^9*(1-b)^8 + 48400*b^8*(1-b)^9 + 15716*b^7*(1-b)^10 + 2960*b^6*(1-b)^11 + 246*b^5*(1-b)^12 := by unfold f5c3r11; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c3r12 (b : ℝ) : ℝ :=
  (((((24)*b^2 + (-96))*b^2 + (144))*b^2 + (-96))*b^2 + (24))*b^5
private theorem f5c3r12_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c3r12 b := by
  have id : f5c3r12 b = 384*b^13*(1-b)^4 + 2304*b^12*(1-b)^5 + 5952*b^11*(1-b)^6 + 8640*b^10*(1-b)^7 + 7704*b^9*(1-b)^8 + 4320*b^8*(1-b)^9 + 1488*b^7*(1-b)^10 + 288*b^6*(1-b)^11 + 24*b^5*(1-b)^12 := by unfold f5c3r12; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f5c3_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f5c3 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^12*(-1*f5c3 a b)=(a^0*(b-a)^12)*(f5c3r0 b) + (a^1*(b-a)^11)*(f5c3r1 b) + (a^2*(b-a)^10)*(f5c3r2 b) + (a^3*(b-a)^9)*(f5c3r3 b) + (a^4*(b-a)^8)*(f5c3r4 b) + (a^5*(b-a)^7)*(f5c3r5 b) + (a^6*(b-a)^6)*(f5c3r6 b) + (a^7*(b-a)^5)*(f5c3r7 b) + (a^8*(b-a)^4)*(f5c3r8 b) + (a^9*(b-a)^3)*(f5c3r9 b) + (a^10*(b-a)^2)*(f5c3r10 b) + (a^11*(b-a)^1)*(f5c3r11 b) + (a^12*(b-a)^0)*(f5c3r12 b) := by
    unfold f5c3 f5c3r0 f5c3r1 f5c3r2 f5c3r3 f5c3r4 f5c3r5 f5c3r6 f5c3r7 f5c3r8 f5c3r9 f5c3r10 f5c3r11 f5c3r12
    ring
  apply pos_of_mul_pos_right (a := b^12) _ (by positivity)
  rw [h]
  have s0 := f5c3r0_pos b bp hb
  have s1 := f5c3r1_pos b bp hb
  have s2 := f5c3r2_pos b bp hb
  have s3 := f5c3r3_pos b bp hb
  have s4 := f5c3r4_pos b bp hb
  have s5 := f5c3r5_pos b bp hb
  have s6 := f5c3r6_pos b bp hb
  have s7 := f5c3r7_pos b bp hb
  have s8 := f5c3r8_pos b bp hb
  have s9 := f5c3r9_pos b bp hb
  have s10 := f5c3r10_pos b bp hb
  have s11 := f5c3r11_pos b bp hb
  have s12 := f5c3r12_pos b bp hb
  positivity

private def f5c4r0 (b : ℝ) : ℝ :=
  ((-1)*b^3 + (1))*b^5
private theorem f5c4r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c4r0 b := by
  have id : f5c4r0 b = 3*b^16*(1-b)^1 + 30*b^15*(1-b)^2 + 136*b^14*(1-b)^3 + 369*b^13*(1-b)^4 + 666*b^12*(1-b)^5 + 840*b^11*(1-b)^6 + 756*b^10*(1-b)^7 + 486*b^9*(1-b)^8 + 219*b^8*(1-b)^9 + 66*b^7*(1-b)^10 + 12*b^6*(1-b)^11 + 1*b^5*(1-b)^12 := by unfold f5c4r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c4r1 (b : ℝ) : ℝ :=
  (((((-18)*b + (19))*b + (-12))*b + (18))*b^2 + (12))*b^5
private theorem f5c4r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c4r1 b := by
  have id : f5c4r1 b = 19*b^17 + 242*b^16*(1-b)^1 + 1324*b^15*(1-b)^2 + 4226*b^14*(1-b)^3 + 8908*b^13*(1-b)^4 + 13214*b^12*(1-b)^5 + 14266*b^11*(1-b)^6 + 11366*b^10*(1-b)^7 + 6661*b^9*(1-b)^8 + 2808*b^8*(1-b)^9 + 810*b^7*(1-b)^10 + 144*b^6*(1-b)^11 + 12*b^5*(1-b)^12 := by unfold f5c4r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c4r2 (b : ℝ) : ℝ :=
  (((((((-38)*b + (169))*b + (-178))*b + (243))*b + (-66))*b + (194))*b^2 + (67))*b^5
private theorem f5c4r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c4r2 b := by
  have id : f5c4r2 b = 391*b^17 + 3672*b^16*(1-b)^1 + 15997*b^15*(1-b)^2 + 42854*b^14*(1-b)^3 + 78714*b^13*(1-b)^4 + 104482*b^12*(1-b)^5 + 102831*b^11*(1-b)^6 + 75734*b^10*(1-b)^7 + 41544*b^9*(1-b)^8 + 16614*b^8*(1-b)^9 + 4616*b^7*(1-b)^10 + 804*b^6*(1-b)^11 + 67*b^5*(1-b)^12 := by unfold f5c4r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c4r3 (b : ℝ) : ℝ :=
  ((((((((250)*b + (-320))*b + (1690))*b + (-739))*b + (1247))*b + (-221))*b + (942))*b^2 + (231))*b^5
private theorem f5c4r3_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c4r3 b := by
  have id : f5c4r3 b = 3080*b^17 + 24546*b^16*(1-b)^1 + 92727*b^15*(1-b)^2 + 220863*b^14*(1-b)^3 + 369744*b^13*(1-b)^4 + 456623*b^12*(1-b)^5 + 424133*b^11*(1-b)^6 + 297273*b^10*(1-b)^7 + 155993*b^9*(1-b)^8 + 60019*b^8*(1-b)^9 + 16188*b^7*(1-b)^10 + 2772*b^6*(1-b)^11 + 231*b^5*(1-b)^12 := by unfold f5c4r3; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c4r4 (b : ℝ) : ℝ :=
  (((((((((-38)*b + (2246))*b + (-1036))*b + (6860))*b + (-1657))*b + (3395))*b + (-505))*b + (2718))*b^2 + (549))*b^5
private theorem f5c4r4_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c4r4 b := by
  have id : f5c4r4 b = 12532*b^17 + 89634*b^16*(1-b)^1 + 306529*b^15*(1-b)^2 + 672431*b^14*(1-b)^3 + 1058526*b^13*(1-b)^4 + 1251561*b^12*(1-b)^5 + 1125957*b^11*(1-b)^6 + 768291*b^10*(1-b)^7 + 392915*b^9*(1-b)^8 + 147455*b^8*(1-b)^9 + 38952*b^7*(1-b)^10 + 6588*b^6*(1-b)^11 + 549*b^5*(1-b)^12 := by unfold f5c4r4; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c4r5 (b : ℝ) : ℝ :=
  (((((((((-356)*b + (7968))*b + (-1466))*b + (14390))*b + (-2144))*b + (5312))*b + (-834))*b + (5158))*b^2 + (948))*b^5
private theorem f5c4r5_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c4r5 b := by
  have id : f5c4r5 b = 28976*b^17 + 192752*b^16*(1-b)^1 + 616296*b^15*(1-b)^2 + 1284552*b^14*(1-b)^3 + 1960644*b^13*(1-b)^4 + 2282870*b^12*(1-b)^5 + 2037194*b^11*(1-b)^6 + 1380104*b^10*(1-b)^7 + 699176*b^9*(1-b)^8 + 259306*b^8*(1-b)^9 + 67726*b^7*(1-b)^10 + 11376*b^6*(1-b)^11 + 948*b^5*(1-b)^12 := by unfold f5c4r5; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c4r6 (b : ℝ) : ℝ :=
  ((((((((((5)*b + (-1275))*b + (13932))*b + (-350))*b + (16203))*b + (-1579))*b + (4580))*b + (-1020))*b + (6702))*b^2 + (1218))*b^5
private theorem f5c4r6_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c4r6 b := by
  have id : f5c4r6 b = 38416*b^17 + 245424*b^16*(1-b)^1 + 759656*b^15*(1-b)^2 + 1562748*b^14*(1-b)^3 + 2402372*b^13*(1-b)^4 + 2845229*b^12*(1-b)^5 + 2580562*b^11*(1-b)^6 + 1767237*b^10*(1-b)^7 + 899900*b^9*(1-b)^8 + 333960*b^8*(1-b)^9 + 87090*b^7*(1-b)^10 + 14616*b^6*(1-b)^11 + 1218*b^5*(1-b)^12 := by unfold f5c4r6; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c4r7 (b : ℝ) : ℝ :=
  ((((((((((30)*b + (-2175))*b + (12014))*b + (1525))*b + (8780))*b + (-605))*b + (1336))*b + (-921))*b + (5982))*b^2 + (1170))*b^5
private theorem f5c4r7_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c4r7 b := by
  have id : f5c4r7 b = 27136*b^17 + 173920*b^16*(1-b)^1 + 550496*b^15*(1-b)^2 + 1188248*b^14*(1-b)^3 + 1943008*b^13*(1-b)^4 + 2434374*b^12*(1-b)^5 + 2301889*b^11*(1-b)^6 + 1621407*b^10*(1-b)^7 + 841387*b^9*(1-b)^8 + 316299*b^8*(1-b)^9 + 83202*b^7*(1-b)^10 + 14040*b^6*(1-b)^11 + 1170*b^5*(1-b)^12 := by unfold f5c4r7; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c4r8 (b : ℝ) : ℝ :=
  ((((((((((62)*b + (-1772))*b + (4207))*b + (1876))*b + (1148))*b + (-84))*b + (-1342))*b + (-596))*b + (3542))*b^2 + (831))*b^5
private theorem f5c4r8_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c4r8 b := by
  have id : f5c4r8 b = 7872*b^17 + 56608*b^16*(1-b)^1 + 209408*b^15*(1-b)^2 + 536480*b^14*(1-b)^3 + 1013996*b^13*(1-b)^4 + 1407488*b^12*(1-b)^5 + 1424584*b^11*(1-b)^6 + 1050916*b^10*(1-b)^7 + 564029*b^9*(1-b)^8 + 217644*b^8*(1-b)^9 + 58388*b^7*(1-b)^10 + 9972*b^6*(1-b)^11 + 831*b^5*(1-b)^12 := by unfold f5c4r8; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c4r9 (b : ℝ) : ℝ :=
  ((((((((((48)*b + (-604))*b + (248))*b + (820))*b + (-336))*b + (44))*b + (-1632))*b + (-260))*b + (1248))*b^2 + (424))*b^5
private theorem f5c4r9_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c4r9 b := by
  have id : f5c4r9 b = 3840*b^16*(1-b)^1 + 32896*b^15*(1-b)^2 + 133216*b^14*(1-b)^3 + 325808*b^13*(1-b)^4 + 525880*b^12*(1-b)^5 + 586292*b^11*(1-b)^6 + 463196*b^10*(1-b)^7 + 262068*b^9*(1-b)^8 + 105500*b^8*(1-b)^9 + 29232*b^7*(1-b)^10 + 5088*b^6*(1-b)^11 + 424*b^5*(1-b)^12 := by unfold f5c4r9; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c4r10 (b : ℝ) : ℝ :=
  ((((((((((8)*b + (-76))*b + (71))*b + (84))*b + (296))*b + (60))*b + (-690))*b + (-68))*b + (168))*b^2 + (147))*b^5
private theorem f5c4r10_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c4r10 b := by
  have id : f5c4r10 b = 2240*b^15*(1-b)^2 + 17216*b^14*(1-b)^3 + 58208*b^13*(1-b)^4 + 114672*b^12*(1-b)^5 + 146792*b^11*(1-b)^6 + 128676*b^10*(1-b)^7 + 79023*b^9*(1-b)^8 + 33952*b^8*(1-b)^9 + 9870*b^7*(1-b)^10 + 1764*b^6*(1-b)^11 + 147*b^5*(1-b)^12 := by unfold f5c4r10; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c4r11 (b : ℝ) : ℝ :=
  (((((((((8)*b + (-57))*b + (-24))*b + (140))*b + (24))*b + (-78))*b + (-8))*b + (-36))*b^2 + (31))*b^5
private theorem f5c4r11_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c4r11 b := by
  have id : f5c4r11 b = 640*b^14*(1-b)^3 + 4080*b^13*(1-b)^4 + 11424*b^12*(1-b)^5 + 18536*b^11*(1-b)^6 + 19344*b^10*(1-b)^7 + 13575*b^9*(1-b)^8 + 6452*b^8*(1-b)^9 + 2010*b^7*(1-b)^10 + 372*b^6*(1-b)^11 + 31*b^5*(1-b)^12 := by unfold f5c4r11; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c4r12 (b : ℝ) : ℝ :=
  (((((3)*b^2 + (-12))*b^2 + (18))*b^2 + (-12))*b^2 + (3))*b^5
private theorem f5c4r12_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c4r12 b := by
  have id : f5c4r12 b = 48*b^13*(1-b)^4 + 288*b^12*(1-b)^5 + 744*b^11*(1-b)^6 + 1080*b^10*(1-b)^7 + 963*b^9*(1-b)^8 + 540*b^8*(1-b)^9 + 186*b^7*(1-b)^10 + 36*b^6*(1-b)^11 + 3*b^5*(1-b)^12 := by unfold f5c4r12; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f5c4_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f5c4 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^12*(-1*f5c4 a b)=(a^0*(b-a)^12)*(f5c4r0 b) + (a^1*(b-a)^11)*(f5c4r1 b) + (a^2*(b-a)^10)*(f5c4r2 b) + (a^3*(b-a)^9)*(f5c4r3 b) + (a^4*(b-a)^8)*(f5c4r4 b) + (a^5*(b-a)^7)*(f5c4r5 b) + (a^6*(b-a)^6)*(f5c4r6 b) + (a^7*(b-a)^5)*(f5c4r7 b) + (a^8*(b-a)^4)*(f5c4r8 b) + (a^9*(b-a)^3)*(f5c4r9 b) + (a^10*(b-a)^2)*(f5c4r10 b) + (a^11*(b-a)^1)*(f5c4r11 b) + (a^12*(b-a)^0)*(f5c4r12 b) := by
    unfold f5c4 f5c4r0 f5c4r1 f5c4r2 f5c4r3 f5c4r4 f5c4r5 f5c4r6 f5c4r7 f5c4r8 f5c4r9 f5c4r10 f5c4r11 f5c4r12
    ring
  apply pos_of_mul_pos_right (a := b^12) _ (by positivity)
  rw [h]
  have s0 := f5c4r0_pos b bp hb
  have s1 := f5c4r1_pos b bp hb
  have s2 := f5c4r2_pos b bp hb
  have s3 := f5c4r3_pos b bp hb
  have s4 := f5c4r4_pos b bp hb
  have s5 := f5c4r5_pos b bp hb
  have s6 := f5c4r6_pos b bp hb
  have s7 := f5c4r7_pos b bp hb
  have s8 := f5c4r8_pos b bp hb
  have s9 := f5c4r9_pos b bp hb
  have s10 := f5c4r10_pos b bp hb
  have s11 := f5c4r11_pos b bp hb
  have s12 := f5c4r12_pos b bp hb
  positivity

private def f5c5r1 (b : ℝ) : ℝ :=
  (((-2)*b + (2))*b^2 + (2))*b^7
private theorem f5c5r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c5r1 b := by
  have id : f5c5r1 b = 2*b^17 + 22*b^16*(1-b)^1 + 104*b^15*(1-b)^2 + 282*b^14*(1-b)^3 + 490*b^13*(1-b)^4 + 574*b^12*(1-b)^5 + 462*b^11*(1-b)^6 + 254*b^10*(1-b)^7 + 92*b^9*(1-b)^8 + 20*b^8*(1-b)^9 + 2*b^7*(1-b)^10 := by unfold f5c5r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c5r2 (b : ℝ) : ℝ :=
  (((((-10)*b + (42))*b + (-22))*b + (32))*b^2 + (22))*b^7
private theorem f5c5r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c5r2 b := by
  have id : f5c5r2 b = 64*b^17 + 524*b^16*(1-b)^1 + 1954*b^15*(1-b)^2 + 4402*b^14*(1-b)^3 + 6670*b^13*(1-b)^4 + 7116*b^12*(1-b)^5 + 5404*b^11*(1-b)^6 + 2874*b^10*(1-b)^7 + 1022*b^9*(1-b)^8 + 220*b^8*(1-b)^9 + 22*b^7*(1-b)^10 := by unfold f5c5r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c5r3 (b : ℝ) : ℝ :=
  ((((((106)*b + (-90))*b + (420))*b + (-106))*b + (194))*b^2 + (110))*b^7
private theorem f5c5r3_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c5r3 b := by
  have id : f5c5r3 b = 634*b^17 + 4404*b^16*(1-b)^1 + 14192*b^15*(1-b)^2 + 28278*b^14*(1-b)^3 + 38926*b^13*(1-b)^4 + 38788*b^12*(1-b)^5 + 28210*b^11*(1-b)^6 + 14646*b^10*(1-b)^7 + 5144*b^9*(1-b)^8 + 1100*b^8*(1-b)^9 + 110*b^7*(1-b)^10 := by unfold f5c5r3; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c5r4 (b : ℝ) : ℝ :=
  (((((((-10)*b + (954))*b + (-320))*b + (1702))*b + (-294))*b + (626))*b^2 + (330))*b^7
private theorem f5c5r4_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c5r4 b := by
  have id : f5c5r4 b = 2988*b^17 + 18648*b^16*(1-b)^1 + 54228*b^15*(1-b)^2 + 99012*b^14*(1-b)^3 + 127714*b^13*(1-b)^4 + 121934*b^12*(1-b)^5 + 86472*b^11*(1-b)^6 + 44314*b^10*(1-b)^7 + 15476*b^9*(1-b)^8 + 3300*b^8*(1-b)^9 + 330*b^7*(1-b)^10 := by unfold f5c5r4; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c5r5 (b : ℝ) : ℝ :=
  (((((((-88)*b + (3392))*b + (-544))*b + (3546))*b + (-520))*b + (1220))*b^2 + (658))*b^7
private theorem f5c5r5_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c5r5 b := by
  have id : f5c5r5 b = 7664*b^17 + 44560*b^16*(1-b)^1 + 120688*b^15*(1-b)^2 + 208040*b^14*(1-b)^3 + 259242*b^13*(1-b)^4 + 243948*b^12*(1-b)^5 + 172246*b^11*(1-b)^6 + 88200*b^10*(1-b)^7 + 30830*b^9*(1-b)^8 + 6580*b^8*(1-b)^9 + 658*b^7*(1-b)^10 := by unfold f5c5r5; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c5r6 (b : ℝ) : ℝ :=
  (((((((-296)*b + (5946))*b + (-368))*b + (3898))*b + (-616))*b + (1502))*b^2 + (910))*b^7
private theorem f5c5r6_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c5r6 b := by
  have id : f5c5r6 b = 10976*b^17 + 61248*b^16*(1-b)^1 + 159648*b^15*(1-b)^2 + 269520*b^14*(1-b)^3 + 337256*b^13*(1-b)^4 + 323516*b^12*(1-b)^5 + 232742*b^11*(1-b)^6 + 120600*b^10*(1-b)^7 + 42452*b^9*(1-b)^8 + 9100*b^8*(1-b)^9 + 910*b^7*(1-b)^10 := by unfold f5c5r6; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c5r7 (b : ℝ) : ℝ :=
  (((((((-468)*b + (5144))*b + (136))*b + (1890))*b + (-500))*b + (1140))*b^2 + (882))*b^7
private theorem f5c5r7_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c5r7 b := by
  have id : f5c5r7 b = 8224*b^17 + 45632*b^16*(1-b)^1 + 120280*b^15*(1-b)^2 + 211448*b^14*(1-b)^3 + 281694*b^13*(1-b)^4 + 287080*b^12*(1-b)^5 + 215530*b^11*(1-b)^6 + 114460*b^10*(1-b)^7 + 40830*b^9*(1-b)^8 + 8820*b^8*(1-b)^9 + 882*b^7*(1-b)^10 := by unfold f5c5r7; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c5r8 (b : ℝ) : ℝ :=
  (((((((-340)*b + (1816))*b + (360))*b + (-98))*b + (-276))*b + (444))*b^2 + (590))*b^7
private theorem f5c5r8_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c5r8 b := by
  have id : f5c5r8 b = 2496*b^17 + 14976*b^16*(1-b)^1 + 45192*b^15*(1-b)^2 + 94568*b^14*(1-b)^3 + 147466*b^13*(1-b)^4 + 167520*b^12*(1-b)^5 + 134302*b^11*(1-b)^6 + 74076*b^10*(1-b)^7 + 26994*b^9*(1-b)^8 + 5900*b^8*(1-b)^9 + 590*b^7*(1-b)^10 := by unfold f5c5r8; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c5r9 (b : ℝ) : ℝ :=
  (((((((-96)*b + (124))*b + (192))*b + (-372))*b + (-96))*b + (-12))*b^2 + (260))*b^7
private theorem f5c5r9_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c5r9 b := by
  have id : f5c5r9 b = 768*b^16*(1-b)^1 + 6144*b^15*(1-b)^2 + 22048*b^14*(1-b)^3 + 45904*b^13*(1-b)^4 + 60792*b^12*(1-b)^5 + 53220*b^11*(1-b)^6 + 31008*b^10*(1-b)^7 + 11688*b^9*(1-b)^8 + 2600*b^8*(1-b)^9 + 260*b^7*(1-b)^10 := by unfold f5c5r9; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c5r10 (b : ℝ) : ℝ :=
  (((((((-16)*b + (52))*b + (32))*b + (-36))*b + (-16))*b + (-84))*b^2 + (68))*b^7
private theorem f5c5r10_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c5r10 b := by
  have id : f5c5r10 b = 416*b^15*(1-b)^2 + 2688*b^14*(1-b)^3 + 7512*b^13*(1-b)^4 + 11912*b^12*(1-b)^5 + 11780*b^11*(1-b)^6 + 7472*b^10*(1-b)^7 + 2976*b^9*(1-b)^8 + 680*b^8*(1-b)^9 + 68*b^7*(1-b)^10 := by unfold f5c5r10; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c5r11 (b : ℝ) : ℝ :=
  ((((-8)*b^2 + (24))*b^2 + (-24))*b^2 + (8))*b^7
private theorem f5c5r11_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c5r11 b := by
  have id : f5c5r11 b = 64*b^14*(1-b)^3 + 352*b^13*(1-b)^4 + 816*b^12*(1-b)^5 + 1032*b^11*(1-b)^6 + 768*b^10*(1-b)^7 + 336*b^9*(1-b)^8 + 80*b^8*(1-b)^9 + 8*b^7*(1-b)^10 := by unfold f5c5r11; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f5c5_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f5c5 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^12*(-1*f5c5 a b)=(a^1*(b-a)^11)*(f5c5r1 b) + (a^2*(b-a)^10)*(f5c5r2 b) + (a^3*(b-a)^9)*(f5c5r3 b) + (a^4*(b-a)^8)*(f5c5r4 b) + (a^5*(b-a)^7)*(f5c5r5 b) + (a^6*(b-a)^6)*(f5c5r6 b) + (a^7*(b-a)^5)*(f5c5r7 b) + (a^8*(b-a)^4)*(f5c5r8 b) + (a^9*(b-a)^3)*(f5c5r9 b) + (a^10*(b-a)^2)*(f5c5r10 b) + (a^11*(b-a)^1)*(f5c5r11 b) := by
    unfold f5c5 f5c5r1 f5c5r2 f5c5r3 f5c5r4 f5c5r5 f5c5r6 f5c5r7 f5c5r8 f5c5r9 f5c5r10 f5c5r11
    ring
  apply pos_of_mul_pos_right (a := b^12) _ (by positivity)
  rw [h]
  have s1 := f5c5r1_pos b bp hb
  have s2 := f5c5r2_pos b bp hb
  have s3 := f5c5r3_pos b bp hb
  have s4 := f5c5r4_pos b bp hb
  have s5 := f5c5r5_pos b bp hb
  have s6 := f5c5r6_pos b bp hb
  have s7 := f5c5r7_pos b bp hb
  have s8 := f5c5r8_pos b bp hb
  have s9 := f5c5r9_pos b bp hb
  have s10 := f5c5r10_pos b bp hb
  have s11 := f5c5r11_pos b bp hb
  positivity

private def f5c6r2 (b : ℝ) : ℝ :=
  (((-1)*b + (4))*b^2 + (1))*b^9
private theorem f5c6r2_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c6r2 b := by
  have id : f5c6r2 b = 4*b^17 + 27*b^16*(1-b)^1 + 78*b^15*(1-b)^2 + 126*b^14*(1-b)^3 + 125*b^13*(1-b)^4 + 79*b^12*(1-b)^5 + 32*b^11*(1-b)^6 + 8*b^10*(1-b)^7 + 1*b^9*(1-b)^8 := by unfold f5c6r2; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c6r3 (b : ℝ) : ℝ :=
  ((((23)*b + (-10))*b + (40))*b^2 + (10))*b^9
private theorem f5c6r3_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c6r3 b := by
  have id : f5c6r3 b = 63*b^17 + 362*b^16*(1-b)^1 + 918*b^15*(1-b)^2 + 1352*b^14*(1-b)^3 + 1273*b^13*(1-b)^4 + 790*b^12*(1-b)^5 + 320*b^11*(1-b)^6 + 80*b^10*(1-b)^7 + 10*b^9*(1-b)^8 := by unfold f5c6r3; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c6r4 (b : ℝ) : ℝ :=
  (((((-1)*b + (207))*b + (-41))*b + (162))*b^2 + (44))*b^9
private theorem f5c6r4_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c6r4 b := by
  have id : f5c6r4 b = 371*b^17 + 1944*b^16*(1-b)^1 + 4491*b^15*(1-b)^2 + 6121*b^14*(1-b)^3 + 5512*b^13*(1-b)^4 + 3395*b^12*(1-b)^5 + 1394*b^11*(1-b)^6 + 352*b^10*(1-b)^7 + 44*b^9*(1-b)^8 := by unfold f5c6r4; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c6r5 (b : ℝ) : ℝ :=
  (((((-8)*b + (736))*b + (-88))*b + (336))*b^2 + (112))*b^9
private theorem f5c6r5_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c6r5 b := by
  have id : f5c6r5 b = 1088*b^17 + 5392*b^16*(1-b)^1 + 11688*b^15*(1-b)^2 + 15048*b^14*(1-b)^3 + 13176*b^13*(1-b)^4 + 8200*b^12*(1-b)^5 + 3472*b^11*(1-b)^6 + 896*b^10*(1-b)^7 + 112*b^9*(1-b)^8 := by unfold f5c6r5; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c6r6 (b : ℝ) : ℝ :=
  (((((-24)*b + (1289))*b + (-104))*b + (362))*b^2 + (181))*b^9
private theorem f5c6r6_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c6r6 b := by
  have id : f5c6r6 b = 1704*b^17 + 8184*b^16*(1-b)^1 + 17120*b^15*(1-b)^2 + 21468*b^14*(1-b)^3 + 18869*b^13*(1-b)^4 + 12204*b^12*(1-b)^5 + 5430*b^11*(1-b)^6 + 1448*b^10*(1-b)^7 + 181*b^9*(1-b)^8 := by unfold f5c6r6; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c6r7 (b : ℝ) : ℝ :=
  (((((-32)*b + (1110))*b + (-64))*b + (156))*b^2 + (190))*b^9
private theorem f5c6r7_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c6r7 b := by
  have id : f5c6r7 b = 1360*b^17 + 6480*b^16*(1-b)^1 + 13584*b^15*(1-b)^2 + 17528*b^14*(1-b)^3 + 16430*b^13*(1-b)^4 + 11512*b^12*(1-b)^5 + 5476*b^11*(1-b)^6 + 1520*b^10*(1-b)^7 + 190*b^9*(1-b)^8 := by unfold f5c6r7; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c6r8 (b : ℝ) : ℝ :=
  (((((-16)*b + (382))*b + (-16))*b + (-44))*b^2 + (126))*b^9
private theorem f5c6r8_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c6r8 b := by
  have id : f5c6r8 b = 432*b^17 + 2144*b^16*(1-b)^1 + 4952*b^15*(1-b)^2 + 7528*b^14*(1-b)^3 + 8462*b^13*(1-b)^4 + 6776*b^12*(1-b)^5 + 3484*b^11*(1-b)^6 + 1008*b^10*(1-b)^7 + 126*b^9*(1-b)^8 := by unfold f5c6r8; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c6r9 (b : ℝ) : ℝ :=
  (((16)*b^2 + (-64))*b^2 + (48))*b^9
private theorem f5c6r9_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c6r9 b := by
  have id : f5c6r9 b = 64*b^16*(1-b)^1 + 480*b^15*(1-b)^2 + 1472*b^14*(1-b)^3 + 2416*b^13*(1-b)^4 + 2304*b^12*(1-b)^5 + 1280*b^11*(1-b)^6 + 384*b^10*(1-b)^7 + 48*b^9*(1-b)^8 := by unfold f5c6r9; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c6r10 (b : ℝ) : ℝ :=
  (((8)*b^2 + (-16))*b^2 + (8))*b^9
private theorem f5c6r10_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c6r10 b := by
  have id : f5c6r10 b = 32*b^15*(1-b)^2 + 160*b^14*(1-b)^3 + 328*b^13*(1-b)^4 + 352*b^12*(1-b)^5 + 208*b^11*(1-b)^6 + 64*b^10*(1-b)^7 + 8*b^9*(1-b)^8 := by unfold f5c6r10; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f5c6_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f5c6 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^12*(-1*f5c6 a b)=(a^2*(b-a)^10)*(f5c6r2 b) + (a^3*(b-a)^9)*(f5c6r3 b) + (a^4*(b-a)^8)*(f5c6r4 b) + (a^5*(b-a)^7)*(f5c6r5 b) + (a^6*(b-a)^6)*(f5c6r6 b) + (a^7*(b-a)^5)*(f5c6r7 b) + (a^8*(b-a)^4)*(f5c6r8 b) + (a^9*(b-a)^3)*(f5c6r9 b) + (a^10*(b-a)^2)*(f5c6r10 b) := by
    unfold f5c6 f5c6r2 f5c6r3 f5c6r4 f5c6r5 f5c6r6 f5c6r7 f5c6r8 f5c6r9 f5c6r10
    ring
  apply pos_of_mul_pos_right (a := b^12) _ (by positivity)
  rw [h]
  have s2 := f5c6r2_pos b bp hb
  have s3 := f5c6r3_pos b bp hb
  have s4 := f5c6r4_pos b bp hb
  have s5 := f5c6r5_pos b bp hb
  have s6 := f5c6r6_pos b bp hb
  have s7 := f5c6r7_pos b bp hb
  have s8 := f5c6r8_pos b bp hb
  have s9 := f5c6r9_pos b bp hb
  have s10 := f5c6r10_pos b bp hb
  positivity

private def f5c7r3 (b : ℝ) : ℝ :=
  (2)*b^13
private theorem f5c7r3_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c7r3 b := by
  have id : f5c7r3 b = 2*b^17 + 8*b^16*(1-b)^1 + 12*b^15*(1-b)^2 + 8*b^14*(1-b)^3 + 2*b^13*(1-b)^4 := by unfold f5c7r3; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c7r4 (b : ℝ) : ℝ :=
  (18)*b^13
private theorem f5c7r4_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c7r4 b := by
  have id : f5c7r4 b = 18*b^17 + 72*b^16*(1-b)^1 + 108*b^15*(1-b)^2 + 72*b^14*(1-b)^3 + 18*b^13*(1-b)^4 := by unfold f5c7r4; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c7r5 (b : ℝ) : ℝ :=
  (64)*b^13
private theorem f5c7r5_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c7r5 b := by
  have id : f5c7r5 b = 64*b^17 + 256*b^16*(1-b)^1 + 384*b^15*(1-b)^2 + 256*b^14*(1-b)^3 + 64*b^13*(1-b)^4 := by unfold f5c7r5; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c7r6 (b : ℝ) : ℝ :=
  (112)*b^13
private theorem f5c7r6_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c7r6 b := by
  have id : f5c7r6 b = 112*b^17 + 448*b^16*(1-b)^1 + 672*b^15*(1-b)^2 + 448*b^14*(1-b)^3 + 112*b^13*(1-b)^4 := by unfold f5c7r6; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c7r7 (b : ℝ) : ℝ :=
  (96)*b^13
private theorem f5c7r7_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c7r7 b := by
  have id : f5c7r7 b = 96*b^17 + 384*b^16*(1-b)^1 + 576*b^15*(1-b)^2 + 384*b^14*(1-b)^3 + 96*b^13*(1-b)^4 := by unfold f5c7r7; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f5c7r8 (b : ℝ) : ℝ :=
  (32)*b^13
private theorem f5c7r8_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f5c7r8 b := by
  have id : f5c7r8 b = 32*b^17 + 128*b^16*(1-b)^1 + 192*b^15*(1-b)^2 + 128*b^14*(1-b)^3 + 32*b^13*(1-b)^4 := by unfold f5c7r8; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f5c7_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f5c7 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^12*(-1*f5c7 a b)=(a^3*(b-a)^9)*(f5c7r3 b) + (a^4*(b-a)^8)*(f5c7r4 b) + (a^5*(b-a)^7)*(f5c7r5 b) + (a^6*(b-a)^6)*(f5c7r6 b) + (a^7*(b-a)^5)*(f5c7r7 b) + (a^8*(b-a)^4)*(f5c7r8 b) := by
    unfold f5c7 f5c7r3 f5c7r4 f5c7r5 f5c7r6 f5c7r7 f5c7r8
    ring
  apply pos_of_mul_pos_right (a := b^12) _ (by positivity)
  rw [h]
  have s3 := f5c7r3_pos b bp hb
  have s4 := f5c7r4_pos b bp hb
  have s5 := f5c7r5_pos b bp hb
  have s6 := f5c7r6_pos b bp hb
  have s7 := f5c7r7_pos b bp hb
  have s8 := f5c7r8_pos b bp hb
  positivity

theorem factor5_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor5 a b m≠0 := by
  have t0 := f5c0_sign a b ha hab hb
  have t1 := f5c1_sign a b ha hab hb
  have t2 := f5c2_sign a b ha hab hb
  have t3 := f5c3_sign a b ha hab hb
  have t4 := f5c4_sign a b ha hab hb
  have t5 := f5c5_sign a b ha hab hb
  have t6 := f5c6_sign a b ha hab hb
  have t7 := f5c7_sign a b ha hab hb
  have eq : -1*factor5 a b m=(-1*f5c0 a b) + (-1*f5c1 a b)*m^1 + (-1*f5c2 a b)*m^2 + (-1*f5c3 a b)*m^3 + (-1*f5c4 a b)*m^4 + (-1*f5c5 a b)*m^5 + (-1*f5c6 a b)*m^6 + (-1*f5c7 a b)*m^7 := by unfold factor5; ring
  have pos : 0 < -1*factor5 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

private def f6c0r0 (b : ℝ) : ℝ :=
  (1)*b + (1)
private theorem f6c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f6c0r0 b := by
  have id : f6c0r0 b = 2*b^1 + 1*(1-b)^1 := by unfold f6c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f6c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0<1*f6c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^0*(1*f6c0 a b)=(a^0*(b-a)^0)*(f6c0r0 b) := by
    unfold f6c0 f6c0r0
    ring
  apply pos_of_mul_pos_right (a := b^0) _ (by positivity)
  rw [h]
  have s0 := f6c0r0_pos b bp hb
  positivity

theorem factor6_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor6 a b m≠0 := by
  have t0 := f6c0_sign a b ha hab hb
  have eq : 1*factor6 a b m=(1*f6c0 a b) := by unfold factor6; ring
  have pos : 0<1*factor6 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

private def f7c0r1 (b : ℝ) : ℝ :=
  (1)*b
private theorem f7c0r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f7c0r1 b := by
  have id : f7c0r1 b = 1*b^1 := by unfold f7c0r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f7c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0<1*f7c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^1*(1*f7c0 a b)=(a^1*(b-a)^0)*(f7c0r1 b) := by
    unfold f7c0 f7c0r1
    ring
  apply pos_of_mul_pos_right (a := b^1) _ (by positivity)
  rw [h]
  have s1 := f7c0r1_pos b bp hb
  positivity

theorem factor7_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor7 a b m≠0 := by
  have t0 := f7c0_sign a b ha hab hb
  have eq : 1*factor7 a b m=(1*f7c0 a b) := by unfold factor7; ring
  have pos : 0<1*factor7 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

private def f8c0r0 (b : ℝ) : ℝ :=
  (1)*b
private theorem f8c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f8c0r0 b := by
  have id : f8c0r0 b = 1*b^1 := by unfold f8c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f8c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f8c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^1*(-1*f8c0 a b)=(a^0*(b-a)^1)*(f8c0r0 b) := by
    unfold f8c0 f8c0r0
    ring
  apply pos_of_mul_pos_right (a := b^1) _ (by positivity)
  rw [h]
  have s0 := f8c0r0_pos b bp hb
  positivity

theorem factor8_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor8 a b m≠0 := by
  have t0 := f8c0_sign a b ha hab hb
  have eq : -1*factor8 a b m=(-1*f8c0 a b) := by unfold factor8; ring
  have pos : 0 < -1*factor8 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

private def f9c0r0 (b : ℝ) : ℝ :=
  (1)*b
private theorem f9c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f9c0r0 b := by
  have id : f9c0r0 b = 1*b^1 := by unfold f9c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f9c0r1 (b : ℝ) : ℝ :=
  (2)*b
private theorem f9c0r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f9c0r1 b := by
  have id : f9c0r1 b = 2*b^1 := by unfold f9c0r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f9c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0<1*f9c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^1*(1*f9c0 a b)=(a^0*(b-a)^1)*(f9c0r0 b) + (a^1*(b-a)^0)*(f9c0r1 b) := by
    unfold f9c0 f9c0r0 f9c0r1
    ring
  apply pos_of_mul_pos_right (a := b^1) _ (by positivity)
  rw [h]
  have s0 := f9c0r0_pos b bp hb
  have s1 := f9c0r1_pos b bp hb
  positivity

theorem factor9_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor9 a b m≠0 := by
  have t0 := f9c0_sign a b ha hab hb
  have eq : 1*factor9 a b m=(1*f9c0 a b) := by unfold factor9; ring
  have pos : 0<1*factor9 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

private def f10c0r0 (b : ℝ) : ℝ :=
  (4)*b
private theorem f10c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f10c0r0 b := by
  have id : f10c0r0 b = 4*b^3 + 8*b^2*(1-b)^1 + 4*b^1*(1-b)^2 := by unfold f10c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f10c0r1 (b : ℝ) : ℝ :=
  ((1)*b^2 + (3))*b
private theorem f10c0r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f10c0r1 b := by
  have id : f10c0r1 b = 4*b^3 + 6*b^2*(1-b)^1 + 3*b^1*(1-b)^2 := by unfold f10c0r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f10c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0<1*f10c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^1*(1*f10c0 a b)=(a^0*(b-a)^1)*(f10c0r0 b) + (a^1*(b-a)^0)*(f10c0r1 b) := by
    unfold f10c0 f10c0r0 f10c0r1
    ring
  apply pos_of_mul_pos_right (a := b^1) _ (by positivity)
  rw [h]
  have s0 := f10c0r0_pos b bp hb
  have s1 := f10c0r1_pos b bp hb
  positivity

private def f10c1r0 (b : ℝ) : ℝ :=
  (4)*b
private theorem f10c1r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f10c1r0 b := by
  have id : f10c1r0 b = 4*b^3 + 8*b^2*(1-b)^1 + 4*b^1*(1-b)^2 := by unfold f10c1r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f10c1r1 (b : ℝ) : ℝ :=
  ((1)*b + (3))*b
private theorem f10c1r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f10c1r1 b := by
  have id : f10c1r1 b = 4*b^3 + 7*b^2*(1-b)^1 + 3*b^1*(1-b)^2 := by unfold f10c1r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f10c1_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0<1*f10c1 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^1*(1*f10c1 a b)=(a^0*(b-a)^1)*(f10c1r0 b) + (a^1*(b-a)^0)*(f10c1r1 b) := by
    unfold f10c1 f10c1r0 f10c1r1
    ring
  apply pos_of_mul_pos_right (a := b^1) _ (by positivity)
  rw [h]
  have s0 := f10c1r0_pos b bp hb
  have s1 := f10c1r1_pos b bp hb
  positivity

private def f10c2r0 (b : ℝ) : ℝ :=
  (1)*b
private theorem f10c2r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f10c2r0 b := by
  have id : f10c2r0 b = 1*b^3 + 2*b^2*(1-b)^1 + 1*b^1*(1-b)^2 := by unfold f10c2r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f10c2r1 (b : ℝ) : ℝ :=
  (1)*b
private theorem f10c2r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f10c2r1 b := by
  have id : f10c2r1 b = 1*b^3 + 2*b^2*(1-b)^1 + 1*b^1*(1-b)^2 := by unfold f10c2r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f10c2_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0<1*f10c2 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^1*(1*f10c2 a b)=(a^0*(b-a)^1)*(f10c2r0 b) + (a^1*(b-a)^0)*(f10c2r1 b) := by
    unfold f10c2 f10c2r0 f10c2r1
    ring
  apply pos_of_mul_pos_right (a := b^1) _ (by positivity)
  rw [h]
  have s0 := f10c2r0_pos b bp hb
  have s1 := f10c2r1_pos b bp hb
  positivity

theorem factor10_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor10 a b m≠0 := by
  have t0 := f10c0_sign a b ha hab hb
  have t1 := f10c1_sign a b ha hab hb
  have t2 := f10c2_sign a b ha hab hb
  have eq : 1*factor10 a b m=(1*f10c0 a b) + (1*f10c1 a b)*m^1 + (1*f10c2 a b)*m^2 := by unfold factor10; ring
  have pos : 0<1*factor10 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

private def f11c0r0 (b : ℝ) : ℝ :=
  (-1)*b + (1)
private theorem f11c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f11c0r0 b := by
  have id : f11c0r0 b = 1*(1-b)^1 := by unfold f11c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f11c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f11c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^0*(-1*f11c0 a b)=(a^0*(b-a)^0)*(f11c0r0 b) := by
    unfold f11c0 f11c0r0
    ring
  apply pos_of_mul_pos_right (a := b^0) _ (by positivity)
  rw [h]
  have s0 := f11c0r0_pos b bp hb
  positivity

theorem factor11_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor11 a b m≠0 := by
  have t0 := f11c0_sign a b ha hab hb
  have eq : -1*factor11 a b m=(-1*f11c0 a b) := by unfold factor11; ring
  have pos : 0 < -1*factor11 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

private def f12c0r0 (b : ℝ) : ℝ :=
  1
private theorem f12c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f12c0r0 b := by
  have id : f12c0r0 b = 1 := by unfold f12c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f12c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0<1*f12c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^0*(1*f12c0 a b)=(a^0*(b-a)^0)*(f12c0r0 b) := by
    unfold f12c0 f12c0r0
    ring
  apply pos_of_mul_pos_right (a := b^0) _ (by positivity)
  rw [h]
  have s0 := f12c0r0_pos b bp hb
  positivity

private def f12c1r0 (b : ℝ) : ℝ :=
  1
private theorem f12c1r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f12c1r0 b := by
  have id : f12c1r0 b = 1 := by unfold f12c1r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f12c1_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0<1*f12c1 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^0*(1*f12c1 a b)=(a^0*(b-a)^0)*(f12c1r0 b) := by
    unfold f12c1 f12c1r0
    ring
  apply pos_of_mul_pos_right (a := b^0) _ (by positivity)
  rw [h]
  have s0 := f12c1r0_pos b bp hb
  positivity

theorem factor12_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor12 a b m≠0 := by
  have t0 := f12c0_sign a b ha hab hb
  have t1 := f12c1_sign a b ha hab hb
  have eq : 1*factor12 a b m=(1*f12c0 a b) + (1*f12c1 a b)*m^1 := by unfold factor12; ring
  have pos : 0<1*factor12 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

private def f13c0r0 (b : ℝ) : ℝ :=
  (1)*b
private theorem f13c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f13c0r0 b := by
  have id : f13c0r0 b = 1*b^1 := by unfold f13c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f13c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0<1*f13c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^0*(1*f13c0 a b)=(a^0*(b-a)^0)*(f13c0r0 b) := by
    unfold f13c0 f13c0r0
    ring
  apply pos_of_mul_pos_right (a := b^0) _ (by positivity)
  rw [h]
  have s0 := f13c0r0_pos b bp hb
  positivity

theorem factor13_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor13 a b m≠0 := by
  have t0 := f13c0_sign a b ha hab hb
  have eq : 1*factor13 a b m=(1*f13c0 a b) := by unfold factor13; ring
  have pos : 0<1*factor13 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

private def f14c0r0 (b : ℝ) : ℝ :=
  1
private theorem f14c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f14c0r0 b := by
  have id : f14c0r0 b = 1*b^1 + 1*(1-b)^1 := by unfold f14c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f14c0r1 (b : ℝ) : ℝ :=
  (-1)*b + (1)
private theorem f14c0r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f14c0r1 b := by
  have id : f14c0r1 b = 1*(1-b)^1 := by unfold f14c0r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f14c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0 < -1*f14c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^1*(-1*f14c0 a b)=(a^0*(b-a)^1)*(f14c0r0 b) + (a^1*(b-a)^0)*(f14c0r1 b) := by
    unfold f14c0 f14c0r0 f14c0r1
    ring
  apply pos_of_mul_pos_right (a := b^1) _ (by positivity)
  rw [h]
  have s0 := f14c0r0_pos b bp hb
  have s1 := f14c0r1_pos b bp hb
  positivity

theorem factor14_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor14 a b m≠0 := by
  have t0 := f14c0_sign a b ha hab hb
  have eq : -1*factor14 a b m=(-1*f14c0 a b) := by unfold factor14; ring
  have pos : 0 < -1*factor14 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

private def f15c0r0 (b : ℝ) : ℝ :=
  1
private theorem f15c0r0_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f15c0r0 b := by
  have id : f15c0r0 b = 1*b^1 + 1*(1-b)^1 := by unfold f15c0r0; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private def f15c0r1 (b : ℝ) : ℝ :=
  (1)*b + (1)
private theorem f15c0r1_pos (b : ℝ) (bp : 0<b) (hb : b<1) : 0<f15c0r1 b := by
  have id : f15c0r1 b = 2*b^1 + 1*(1-b)^1 := by unfold f15c0r1; ring
  rw [id]
  have db := sub_pos.mpr hb
  positivity

private theorem f15c0_sign (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) :
    0<1*f15c0 a b := by
  have bp := ha.trans hab
  have da := sub_pos.mpr hab
  have h : b^1*(1*f15c0 a b)=(a^0*(b-a)^1)*(f15c0r0 b) + (a^1*(b-a)^0)*(f15c0r1 b) := by
    unfold f15c0 f15c0r0 f15c0r1
    ring
  apply pos_of_mul_pos_right (a := b^1) _ (by positivity)
  rw [h]
  have s0 := f15c0r0_pos b bp hb
  have s1 := f15c0r1_pos b bp hb
  positivity

theorem factor15_ne (a b m : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1) (hm : 0≤m) : factor15 a b m≠0 := by
  have t0 := f15c0_sign a b ha hab hb
  have eq : 1*factor15 a b m=(1*f15c0 a b) := by unfold factor15; ring
  have pos : 0<1*factor15 a b m := by rw [eq]; positivity
  intro h
  rw [h,mul_zero] at pos
  exact lt_irrefl _ pos

end BlackLens.FiveRod.Winding.Negative
