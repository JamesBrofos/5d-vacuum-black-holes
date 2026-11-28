import BlackLens.FiveRodExtremalCalculus
import BlackLens.FiveRodExtremalReadings

/-! Polynomials of the seven-equation extremal chart. Its scale parameter
s is the square root of the inner axis length; the horizon length is 3s². -/
namespace BlackLens.FiveRod.Extremal.Chart
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def physicalInput (a : Point ℝ) : Physical :=
  let s := a.1
  let v := a.2 0
  let c := a.2 1
  let U := a.2 2
  let V := a.2 3
  let F := a.2 4
  let G := a.2 5
  let b := a.2 6
  ⟨3*s^2,s^2,b*s^3,1-c*s^2,v*s^2,s^2-F*s^3+U*s^4,
    -s^2+F*s^3,-G*s^3+V*s^4,G*s^3⟩

private abbrev param : Expr := .s
private abbrev v : Expr := .x 0
private abbrev c : Expr := .x 1
private abbrev u : Expr := .x 2
private abbrev vE : Expr := .x 3
private abbrev f : Expr := .x 4
private abbrev g : Expr := .x 5
private abbrev b : Expr := .x 6

def numerator : Observable→Expr
  | .leftTime => (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.m g f) u) (.m (.m g f) vE)) param) (.a (.m (.m (.c (4)) f) u) (.a (.m (.m (.c (4)) f) vE) (.m (.a (.m (.m (.c (-1)) g) f) (.m (.c (-1)) (.p g 2))) f)))) param) (.a (.m (.m (.m (.c (-1)) g) f) v) (.a (.m (.c (-16)) u) (.a (.m (.c (-16)) vE) (.m (.a (.m (.c (-4)) f) (.m (.c (-3)) g)) f))))) param) (.a (.m (.m (.c (-4)) f) v) (.a (.m (.c (20)) f) (.m (.c (16)) g)))) param) (.a (.m (.c (16)) v) (.c (-16))))
  | .horizon01 => (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.m (.m (.m (.a (.m (.m (.c (-1)) g) f) (.m (.c (-1)) (.p b 2))) f) c) v) param) (.a (.m (.m (.m (.a (.m (.c (-1)) f) (.m (.c (-2)) b)) f) c) v) (.m (.m (.a (.m g f) (.p b 2)) u) c))) param) (.a (.m (.m (.a (.m g f) (.p b 2)) f) v) (.a (.m (.a (.m (.a f b) u) (.a (.m f vE) (.m (.a (.m (.m (.c (-1)) g) f) (.m (.c (-1)) (.p b 2))) f))) c) (.m (.a (.m (.m (.c (3)) g) f) (.m (.c (3)) (.p b 2))) f)))) param) (.a (.m (.m (.a f (.m (.c (2)) b)) f) v) (.a (.m (.a (.m (.a (.m (.c (-1)) f) (.m (.c (-1)) b)) f) (.p b 2)) c) (.a (.m (.a (.m (.m (.c (-1)) g) f) (.m (.c (-1)) (.p b 2))) u) (.m (.a (.m (.c (3)) f) (.m (.c (6)) b)) f))))) param) (.a (.m (.a (.m b c) (.a f b)) c) (.a (.m (.a (.m (.c (-1)) f) (.m (.c (-1)) b)) u) (.m (.m (.c (-1)) f) vE)))) param) (.a (.p c 2) (.a (.m (.m (.c (-1)) b) f) (.m (.c (-1)) (.p b 2))))) param) (.a (.m (.m (.c (-2)) b) c) (.a (.m (.c (-1)) f) (.m (.c (2)) b)))) param) (.a (.m (.c (-2)) c) (.c (3))))
  | .horizon02 => (.a (.m (.a (.m (.a (.m (.a (.m (.m (.m (.m (.m (.c (-1)) g) f) c) v) param) (.a (.m (.m (.m (.c (-1)) f) c) v) (.m (.m g u) c))) param) (.a (.m (.a c (.m g f)) v) (.a (.m (.a u (.a vE (.m (.m (.c (-1)) g) f))) c) (.m (.m (.c (3)) g) f)))) param) (.a (.m f v) (.a (.m (.m (.c (-1)) f) c) (.a (.m (.m (.c (-1)) g) u) (.m (.c (3)) f))))) param) (.a (.m (.c (-1)) v) (.a c (.a (.m (.c (-1)) u) (.a (.m (.c (-1)) vE) (.c (-3)))))))
  | .inner02 => (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.m (.a (.m (.m g f) u) (.m (.m g f) vE)) c) param) (.m (.a (.m (.m (.c (-4)) g) u) (.m (.a (.m (.m (.c (-1)) g) f) (.m (.c (-1)) (.p g 2))) f)) c)) param) (.a (.m (.m (.m (.m (.c (3)) g) f) c) v) (.a (.m (.m (.m (.c (5)) g) f) c) (.a (.m (.m (.m (.c (-1)) g) f) u) (.m (.m (.m (.c (-1)) g) f) vE))))) param) (.a (.m (.a (.m (.m (.c (-4)) g) u) (.m (.c (-4)) g)) c) (.a (.m (.m (.c (4)) g) u) (.m (.a (.m g f) (.p g 2)) f)))) param) (.a (.m (.m (.m (.c (-3)) g) f) v) (.a (.m (.m (.m (.c (4)) g) f) c) (.m (.m (.c (-17)) g) f)))) param) (.a (.m (.m (.c (-4)) g) c) (.a (.m (.m (.c (4)) g) u) (.m (.c (16)) g))))
  | .leftDifference => (.a (.m (.a (.m (.a (.m (.m (.m (.m (.c (-1)) g) f) c) v) (.a (.m (.m g f) u) (.m (.m g f) vE))) param) (.a (.m (.m (.m (.c (-4)) f) c) v) (.a (.m (.m (.c (4)) f) u) (.a (.m (.m (.c (4)) f) vE) (.m (.a (.m (.m (.c (-1)) g) f) (.m (.c (-1)) (.p b 2))) f))))) param) (.a (.m (.m (.c (16)) c) v) (.a (.m (.c (-16)) u) (.a (.m (.c (-16)) vE) (.m (.a (.m (.c (-4)) f) (.m (.c (-8)) b)) f)))))
  | .innerDifference => (.a (.m (.a (.m (.a (.m (.a (.m (.m (.m (.m (.c (3)) g) f) (.p c 2)) v) (.m (.a (.m (.m g f) u) (.m (.m g f) vE)) c)) param) (.m (.a (.m (.m (.m (.c (-4)) g) u) c) (.a (.m (.m (.c (-4)) g) u) (.m (.a (.m (.m (.c (-1)) g) f) (.m (.c (-1)) (.p b 2))) f))) c)) param) (.a (.m (.m (.m (.m (.c (-3)) g) f) c) v) (.a (.m (.a (.m (.m (.m (.c (4)) g) f) c) (.m (.m (.c (-12)) g) f)) c) (.a (.m (.m (.m (.c (-1)) g) f) u) (.m (.m (.m (.c (-1)) g) f) vE))))) param) (.a (.m (.a (.m (.m (.c (-4)) g) c) (.a (.m (.m (.c (4)) g) u) (.m (.c (12)) g))) c) (.a (.m (.m (.c (4)) g) u) (.m (.a (.m g f) (.p b 2)) f))))
  | .innerBalance => (.a (.m (.a (.m (.a (.m (.a (.m (.m (.a (.m (.c (-3)) f) (.m (.c (-3)) g)) c) v) (.m (.a (.m (.a f g) u) (.m (.a f g) vE)) c)) param) (.a (.m (.a (.m (.a (.m (.c (-1)) f) (.m (.c (-2)) g)) f) (.m (.c (-1)) (.p g 2))) c) (.a (.m (.m (.c (-1)) g) f) (.a (.m (.c (-1)) (.p g 2)) (.p b 2))))) param) (.a (.m (.a (.m (.c (3)) f) (.m (.c (3)) g)) v) (.a (.m (.a f g) c) (.a (.m (.a (.m (.c (-1)) f) (.m (.c (-1)) g)) u) (.a (.m (.a (.m (.c (-1)) f) (.m (.c (-1)) g)) vE) (.a (.m (.c (17)) f) (.m (.c (17)) g))))))) param) (.a (.m (.a f g) f) (.a (.p b 2) (.c (-16)))))
  | .outerBalance => (.a (.m (.a (.m (.a (.m (.a (.m (.m (.m (.c (3)) f) c) v) (.a (.m (.a (.m (.m (.c (-1)) f) u) (.m (.m (.c (-1)) f) vE)) c) (.m (.a (.m (.m (.c (2)) b) g) (.m (.c (-2)) (.p b 2))) f))) param) (.a (.m (.m (.a f g) f) c) (.a (.m (.a (.m (.c (2)) g) (.m (.c (-10)) b)) f) (.m (.c (8)) (.p b 2))))) param) (.a (.m (.m (.c (-3)) f) v) (.a (.m (.m (.c (-1)) f) c) (.a (.m f u) (.a (.m f vE) (.a (.m (.c (-17)) f) (.m (.c (24)) b))))))) param) (.a (.m (.a (.m (.c (-1)) f) (.a g (.m (.c (-1)) b))) f) (.a (.m (.c (-1)) (.p b 2)) (.c (16)))))
  | .leftPlus => (.a (.m (.a (.m (.m g f) param) (.m (.c (4)) f)) param) (.c (-16)))
  | .horizonMinus => (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.m (.a (.m (.m (.m (.m (.c (-3)) g) f) (.p c 2)) v) (.m (.a (.m (.m g f) u) (.m (.m g f) vE)) (.p c 2))) v) param) (.a (.m (.a (.m (.m (.m (.c (-12)) f) (.p c 2)) v) (.m (.a (.m (.a (.m (.a (.m (.c (4)) f) (.m (.c (3)) g)) u) (.a (.m (.m (.c (4)) f) vE) (.m (.a (.m (.m (.c (-1)) g) f) (.m (.c (-1)) (.p g 2))) f))) c) (.m (.a (.m (.c (3)) (.p g 2)) (.m (.c (-3)) (.p b 2))) f)) c)) v) (.m (.m (.a (.m (.m (.c (-1)) g) u) (.m (.m (.c (-1)) g) vE)) u) (.p c 2)))) param) (.a (.m (.a (.m (.m (.a (.m (.c (48)) c) (.m (.m (.c (6)) g) f)) c) v) (.m (.a (.m (.a (.m (.c (-4)) u) (.a (.m (.c (-4)) vE) (.m (.a (.m (.c (-4)) f) (.m (.c (-6)) g)) f))) c) (.a (.m (.m (.m (.c (-2)) g) f) u) (.a (.m (.m (.m (.c (-2)) g) f) vE) (.m (.a (.m (.c (18)) g) (.m (.c (-24)) b)) f)))) c)) v) (.m (.a (.m (.a (.m (.a (.m (.c (-4)) u) (.a (.m (.c (-8)) vE) (.a (.m (.m (.c (2)) g) f) (.p g 2)))) u) (.m (.a (.m (.c (-4)) vE) (.m g f)) vE)) c) (.a (.m (.a (.m (.m (.c (-3)) g) f) (.a (.m (.c (-3)) (.p g 2)) (.m (.c (3)) (.p b 2)))) u) (.m (.m (.m (.c (-3)) g) f) vE))) c))) param) (.a (.m (.a (.m (.m (.m (.c (24)) f) c) v) (.a (.m (.a (.m (.a (.m (.c (8)) f) (.m (.c (7)) g)) c) (.a (.m (.a (.m (.c (-8)) f) (.m (.c (-6)) g)) u) (.a (.m (.m (.c (-8)) f) vE) (.a (.m (.a (.m (.m (.c (2)) g) f) (.a (.p g 2) (.a (.p b 2) (.c (-24))))) f) (.m (.c (-21)) g))))) c) (.m (.a (.m (.c (-3)) (.p g 2)) (.m (.c (3)) (.p b 2))) f))) v) (.a (.m (.a (.m (.a (.m (.a (.m (.c (8)) f) (.m (.c (6)) g)) u) (.a (.m (.a (.m (.c (8)) f) (.m (.c (7)) g)) vE) (.m (.a (.m (.m (.c (-1)) g) f) (.m (.c (-1)) (.p g 2))) f))) c) (.a (.m (.a (.m (.m (.c (2)) g) u) (.a (.m (.m (.c (2)) g) vE) (.a (.m (.c (-12)) f) (.a (.m (.c (-18)) g) (.m (.c (12)) b))))) u) (.a (.m (.a (.m (.c (-12)) f) (.m (.c (-21)) g)) vE) (.m (.a (.m (.m (.c (3)) g) f) (.a (.m (.c (6)) (.p g 2)) (.m (.c (-3)) (.p b 2)))) f)))) c) (.m (.a (.m (.c (-9)) (.p g 2)) (.m (.c (9)) (.p b 2))) f)))) param) (.a (.m (.a (.m (.a (.m (.c (-96)) c) (.m (.m (.c (-3)) g) f)) v) (.a (.m (.a (.m (.c (-4)) c) (.a (.m (.c (8)) u) (.a (.m (.c (8)) vE) (.a (.m (.a (.m (.c (8)) f) (.a (.m (.c (6)) g) (.m (.c (8)) b))) f) (.c (12)))))) c) (.a (.m (.m g f) u) (.a (.m (.m g f) vE) (.m (.a (.m (.c (-18)) g) (.m (.c (24)) b)) f))))) v) (.a (.m (.a (.m (.a (.m (.c (-8)) u) (.a (.m (.c (-8)) vE) (.a (.m (.a (.m (.c (-4)) f) (.m (.c (-6)) g)) f) (.m (.c (-3)) (.p g 2))))) c) (.a (.m (.a (.m (.c (8)) u) (.a (.m (.c (16)) vE) (.a (.m (.m (.c (-3)) g) f) (.a (.m (.c (-1)) (.p g 2)) (.a (.m (.c (-1)) (.p b 2)) (.c (24))))))) u) (.a (.m (.a (.m (.c (8)) vE) (.a (.m (.m (.c (-1)) g) f) (.c (24)))) vE) (.a (.m (.a (.m (.c (12)) f) (.a (.m (.c (27)) g) (.m (.c (-12)) b))) f) (.a (.m (.c (18)) (.p g 2)) (.m (.c (3)) (.p b 2))))))) c) (.a (.m (.a (.m (.m (.c (3)) g) f) (.a (.m (.c (3)) (.p g 2)) (.m (.c (-3)) (.p b 2)))) u) (.a (.m (.m (.m (.c (3)) g) f) vE) (.a (.m (.a (.m (.c (-27)) g) (.m (.c (72)) b)) f) (.a (.m (.c (-27)) (.p g 2)) (.m (.c (27)) (.p b 2))))))))) param) (.a (.m (.a (.m (.m (.c (-12)) f) v) (.a (.m (.a (.m (.c (-8)) f) (.m (.c (-7)) g)) c) (.a (.m (.a (.m (.c (4)) f) (.m (.c (3)) g)) u) (.a (.m (.m (.c (4)) f) vE) (.a (.m (.a (.m (.m (.c (-1)) g) f) (.a (.m (.c (-1)) (.p b 2)) (.c (24)))) f) (.m (.c (21)) g)))))) v) (.a (.m (.a (.m (.a (.m (.c (8)) f) (.m (.c (7)) g)) c) (.a (.m (.a (.m (.c (-12)) f) (.a (.m (.c (-6)) g) (.m (.c (-4)) b))) u) (.a (.m (.a (.m (.c (-12)) f) (.m (.c (-7)) g)) vE) (.a (.m (.a (.m g f) (.a (.p b 2) (.c (-36)))) f) (.a (.m (.c (-42)) g) (.m (.c (12)) b)))))) c) (.a (.m (.a (.m (.m (.c (-1)) g) u) (.a (.m (.m (.c (-1)) g) vE) (.a (.m (.c (12)) f) (.a (.m (.c (18)) g) (.m (.c (-12)) b))))) u) (.a (.m (.a (.m (.c (12)) f) (.m (.c (21)) g)) vE) (.a (.m (.a (.m (.m (.c (-3)) g) f) (.a (.m (.c (-3)) (.p b 2)) (.c (180)))) f) (.a (.m (.c (63)) g) (.m (.c (216)) b)))))))) param) (.a (.m (.a (.m (.c (48)) v) (.a (.m (.c (4)) c) (.a (.m (.c (-4)) u) (.a (.m (.c (-4)) vE) (.a (.m (.a (.m (.c (-4)) f) (.m (.c (-8)) b)) f) (.c (-12))))))) v) (.a (.m (.a (.m (.c (-4)) c) (.a (.m (.c (8)) u) (.a (.m (.c (8)) vE) (.a (.m (.a (.m (.c (4)) f) (.a (.m (.c (3)) g) (.m (.c (4)) b))) f) (.a (.m (.c (-1)) (.p b 2)) (.c (24))))))) c) (.a (.m (.a (.m (.c (-4)) u) (.a (.m (.c (-8)) vE) (.a (.m g f) (.a (.p b 2) (.c (-24)))))) u) (.a (.m (.a (.m (.c (-4)) vE) (.c (-24))) vE) (.a (.m (.a (.m (.c (-12)) f) (.a (.m (.c (-9)) g) (.m (.c (-36)) b))) f) (.a (.m (.c (-21)) (.p b 2)) (.c (396))))))))) param) (.a (.m (.a (.m (.m (.c (-4)) b) c) (.a (.m (.c (-4)) f) (.m (.c (-4)) b))) c) (.a (.m (.a (.m (.c (4)) f) (.m (.c (4)) b)) u) (.a (.m (.m (.c (4)) f) vE) (.a (.m (.c (-84)) f) (.m (.c (-120)) b)))))) param) (.a (.m (.c (-16)) (.p c 2)) (.a (.m (.m (.c (4)) b) f) (.a (.m (.c (4)) (.p b 2)) (.c (-144)))))) param) (.a (.m (.m (.c (8)) b) c) (.a (.m (.c (16)) f) (.m (.c (4)) b)))) param) (.a (.m (.c (32)) c) (.c (-48))))
  | .horizonPlus => (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.m (.a (.m (.m (.m (.m (.c (6)) g) f) (.p c 2)) v) (.m (.a (.m (.m (.m (.c (-1)) g) f) u) (.m (.m (.m (.c (-1)) g) f) vE)) (.p c 2))) v) param) (.a (.m (.a (.m (.m (.m (.c (6)) f) (.p c 2)) v) (.m (.a (.m (.a (.m (.a (.m (.c (-1)) f) (.m (.c (-6)) g)) u) (.a (.m (.m (.c (-1)) f) vE) (.m (.a (.m g f) (.p g 2)) f))) c) (.m (.a (.m (.c (-3)) (.p g 2)) (.m (.c (3)) (.p b 2))) f)) c)) v) (.m (.m (.a (.m g u) (.m g vE)) u) (.p c 2)))) param) (.a (.m (.a (.m (.m (.a (.m (.c (-6)) c) (.m (.m (.c (-12)) g) f)) c) v) (.m (.a (.m (.a (.m (.c (-5)) u) (.a (.m (.c (-5)) vE) (.m (.a f (.m (.c (6)) g)) f))) c) (.a (.m (.m (.m (.c (2)) g) f) u) (.a (.m (.m (.m (.c (2)) g) f) vE) (.m (.a (.m (.c (-18)) g) (.m (.c (6)) b)) f)))) c)) v) (.m (.a (.m (.a (.m (.a u (.a (.m (.c (2)) vE) (.a (.m (.m (.c (-2)) g) f) (.m (.c (-1)) (.p g 2))))) u) (.m (.a vE (.m (.m (.c (-1)) g) f)) vE)) c) (.a (.m (.a (.m (.m (.c (3)) g) f) (.a (.m (.c (3)) (.p g 2)) (.m (.c (-3)) (.p b 2)))) u) (.m (.m (.m (.c (3)) g) f) vE))) c))) param) (.a (.m (.a (.m (.m (.m (.c (-12)) f) c) v) (.a (.m (.a (.m (.a (.m (.c (4)) f) (.m (.c (-1)) g)) c) (.a (.m (.a (.m (.c (2)) f) (.m (.c (12)) g)) u) (.a (.m (.m (.c (2)) f) vE) (.a (.m (.a (.m (.m (.c (-2)) g) f) (.a (.m (.c (-1)) (.p g 2)) (.a (.m (.c (-1)) (.p b 2)) (.c (-12))))) f) (.m (.c (3)) g))))) c) (.m (.a (.m (.c (3)) (.p g 2)) (.m (.c (-3)) (.p b 2))) f))) v) (.a (.m (.a (.m (.a (.m (.m (.c (-2)) f) u) (.a (.m (.a (.m (.c (-2)) f) (.m (.c (-1)) g)) vE) (.m (.a (.m g f) (.p g 2)) f))) c) (.a (.m (.a (.m (.m (.c (-2)) g) u) (.a (.m (.m (.c (-2)) g) vE) (.a (.m (.c (3)) f) (.m (.c (-3)) b)))) u) (.a (.m (.a (.m (.c (3)) f) (.m (.c (3)) g)) vE) (.m (.a (.m (.m (.c (-3)) g) f) (.a (.m (.c (-6)) (.p g 2)) (.m (.c (3)) (.p b 2)))) f)))) c) (.m (.a (.m (.c (9)) (.p g 2)) (.m (.c (-9)) (.p b 2))) f)))) param) (.a (.m (.a (.m (.a (.m (.c (12)) c) (.m (.m (.c (6)) g) f)) v) (.a (.m (.a (.m (.c (-5)) c) (.a (.m (.c (10)) u) (.a (.m (.c (10)) vE) (.a (.m (.a (.m (.c (-2)) f) (.a (.m (.c (-6)) g) (.m (.c (-2)) b))) f) (.c (15)))))) c) (.a (.m (.m (.m (.c (-1)) g) f) u) (.a (.m (.m (.m (.c (-1)) g) f) vE) (.m (.a (.m (.c (18)) g) (.m (.c (-6)) b)) f))))) v) (.a (.m (.a (.m (.a (.m (.c (2)) u) (.a (.m (.c (2)) vE) (.p f 2))) c) (.a (.m (.a (.m (.c (-2)) u) (.a (.m (.c (-4)) vE) (.a (.m (.m (.c (3)) g) f) (.a (.p g 2) (.a (.p b 2) (.c (-6))))))) u) (.a (.m (.a (.m (.c (-2)) vE) (.a (.m g f) (.c (-6)))) vE) (.a (.m (.a (.m (.c (-3)) f) (.m (.c (3)) b)) f) (.m (.c (-3)) (.p b 2)))))) c) (.a (.m (.a (.m (.m (.c (-3)) g) f) (.a (.m (.c (-3)) (.p g 2)) (.m (.c (3)) (.p b 2)))) u) (.a (.m (.m (.m (.c (-3)) g) f) vE) (.m (.m (.c (-18)) b) f)))))) param) (.a (.m (.a (.m (.m (.c (6)) f) v) (.a (.m (.a (.m (.c (-4)) f) g) c) (.a (.m (.a (.m (.c (-1)) f) (.m (.c (-6)) g)) u) (.a (.m (.m (.c (-1)) f) vE) (.a (.m (.a (.m g f) (.a (.p b 2) (.c (12)))) f) (.m (.c (-3)) g)))))) v) (.a (.m (.a (.m (.a (.m (.c (-2)) f) (.m (.c (-1)) g)) c) (.a (.m (.a (.m (.c (3)) f) b) u) (.a (.m (.a (.m (.c (3)) f) g) vE) (.a (.m (.a (.m (.m (.c (-1)) g) f) (.a (.m (.c (-1)) (.p b 2)) (.c (9)))) f) (.a (.m (.c (6)) g) (.m (.c (-3)) b)))))) c) (.a (.m (.a (.m g u) (.a (.m g vE) (.a (.m (.c (-3)) f) (.m (.c (3)) b)))) u) (.a (.m (.a (.m (.c (-3)) f) (.m (.c (-3)) g)) vE) (.a (.m (.a (.m (.m (.c (3)) g) f) (.a (.m (.c (3)) (.p b 2)) (.c (-18)))) f) (.m (.c (-9)) g))))))) param) (.a (.m (.a (.m (.c (-6)) v) (.a (.m (.c (5)) c) (.a (.m (.c (-5)) u) (.a (.m (.c (-5)) vE) (.a (.m (.a f (.m (.c (2)) b)) f) (.c (-15))))))) v) (.a (.m (.a c (.a (.m (.c (-2)) u) (.a (.m (.c (-2)) vE) (.a (.m (.a (.m (.c (-1)) f) (.m (.c (-1)) b)) f) (.a (.p b 2) (.c (-6))))))) c) (.a (.m (.a u (.a (.m (.c (2)) vE) (.a (.m (.m (.c (-1)) g) f) (.a (.m (.c (-1)) (.p b 2)) (.c (6)))))) u) (.a (.m (.a vE (.c (6))) vE) (.a (.m (.a (.m (.c (3)) f) (.m (.c (9)) b)) f) (.a (.m (.c (3)) (.p b 2)) (.c (9))))))))) param) (.a (.m (.a (.m b c) (.a f b)) c) (.a (.m (.a (.m (.c (-1)) f) (.m (.c (-1)) b)) u) (.a (.m (.m (.c (-1)) f) vE) (.a (.m (.c (3)) f) (.m (.c (-6)) b)))))) param) (.a (.p c 2) (.a (.m (.m (.c (-1)) b) f) (.a (.m (.c (-1)) (.p b 2)) (.c (-9)))))) param) (.a (.m (.m (.c (-2)) b) c) (.a (.m (.c (-1)) f) (.m (.c (5)) b)))) param) (.a (.m (.c (-2)) c) (.c (6))))
  | .innerMinus => (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.m (.m (.c (-3)) g) c) v) (.m (.a (.m g u) (.m g vE)) c)) param) (.a (.m (.m (.c (-3)) c) v) (.m (.a u (.a vE (.a (.m (.m (.c (-1)) g) f) (.m (.c (-1)) (.p g 2))))) c))) param) (.a (.m (.m (.c (3)) g) v) (.a (.m (.m (.c (-1)) f) c) (.a (.m (.m (.c (-1)) g) u) (.a (.m (.m (.c (-1)) g) vE) (.m (.c (9)) g)))))) param) (.a (.m (.c (3)) v) (.a c (.a (.m (.c (-1)) u) (.a (.m (.c (-1)) vE) (.a (.m g f) (.a (.p b 2) (.c (9))))))))) param) (.a f (.m (.c (2)) b))) param) (.c (1)))
  | .innerPlus => (.a (.m (.a (.m (.a (.m (.a (.m (.m (.m (.c (3)) g) c) v) (.m (.a (.m (.m (.c (-1)) g) u) (.m (.m (.c (-1)) g) vE)) c)) param) (.a (.m (.a (.m g f) (.p g 2)) c) (.a (.p g 2) (.m (.c (-1)) (.p b 2))))) param) (.a (.m (.m (.c (-3)) g) v) (.a (.m (.m (.c (-1)) g) c) (.a (.m g u) (.a (.m g vE) (.m (.c (-17)) g)))))) param) (.a (.m (.m (.c (-1)) g) f) (.m (.c (-1)) (.p b 2))))
  | .outerMinus => (.a (.m (.a (.m (.a (.m (.a (.m (.m (.m (.c (3)) f) c) v) (.m (.a (.m (.m (.c (-1)) f) u) (.m (.m (.c (-1)) f) vE)) c)) param) (.a (.m (.m (.a f g) f) c) (.m g f))) param) (.a (.m (.m (.c (-3)) f) v) (.a (.m (.m (.c (-1)) f) c) (.a (.m f u) (.a (.m f vE) (.m (.c (-17)) f)))))) param) (.a (.m (.c (-1)) (.p f 2)) (.c (16))))
  | .outerPlus => (.a (.m (.a (.m (.a (.m (.a (.m (.m (.m (.c (-3)) f) c) v) (.a (.m (.a (.m f u) (.m f vE)) c) (.a (.m (.a (.m (.m (.c (-1)) b) g) (.p b 2)) f) (.m (.c (-1)) (.p b 3))))) param) (.a (.m (.m (.a (.m (.c (-1)) f) (.m (.c (-1)) g)) f) c) (.a (.m (.a (.m (.c (-1)) g) (.m (.c (9)) b)) f) (.m (.c (-9)) (.p b 2))))) param) (.a (.m (.m (.c (3)) f) v) (.a (.m f c) (.a (.m (.m (.c (-1)) f) u) (.a (.m (.m (.c (-1)) f) vE) (.a (.m (.c (17)) f) (.m (.c (-24)) b))))))) param) (.a (.p f 2) (.c (-16))))
  | .rightMinus => (.a (.m (.a (.m (.a (.m (.a (.m (.m (.c (-1)) b) g) (.p b 2)) f) (.p b 3)) param) (.a (.m (.a (.m (.c (-1)) g) b) f) (.p b 2))) (.p param 2)) (.a (.m (.a (.m (.c (-1)) g) b) f) (.p b 2)))
  | .leftPivot => (.a (.m (.a (.m (.m (.m (.c (-1)) g) f) param) (.m (.c (-4)) f)) param) (.c (16)))
  | .horizonPivot => (.c (-1))
  | .innerPivot => (.m g f)
  | .outerPivot => (.a (.m (.a (.m (.c (-1)) g) b) f) (.p b 2))

def numeratorOrder : Observable→ℕ
  | .leftTime => 6
  | .horizon01 => 6
  | .horizon02 => 6
  | .inner02 => 9
  | .leftDifference => 8
  | .innerDifference => 11
  | .innerBalance => 6
  | .outerBalance => 6
  | .leftPlus => 4
  | .horizonMinus => 6
  | .horizonPlus => 6
  | .innerMinus => 4
  | .innerPlus => 6
  | .outerMinus => 6
  | .outerPlus => 6
  | .rightMinus => 6
  | .leftPivot => 4
  | .horizonPivot => 0
  | .innerPivot => 6
  | .outerPivot => 6

def denominator : Observable→Expr
  | .leftTime => (.a (.m (.m (.c (4)) b) param) (.c (16)))
  | .horizon01 => (.a (.m (.a (.m (.a (.m (.m (.m (.c (-1)) b) c) param) (.m (.c (-1)) c)) param) b) param) (.c (1)))
  | .horizon02 => (.a (.m (.a (.m (.a (.m (.m (.m (.c (-1)) b) c) param) (.m (.c (-1)) c)) param) b) param) (.c (1)))
  | .inner02 => (.a (.m (.m (.m (.c (-4)) b) c) (.p param 2)) (.m (.c (4)) b))
  | .leftDifference => (.a (.m (.m (.c (4)) b) param) (.c (16)))
  | .innerDifference => (.a (.m (.m (.m (.c (-4)) b) c) (.p param 2)) (.m (.c (4)) b))
  | .innerBalance => (.m (.c (8)) b)
  | .outerBalance => (.a (.m (.a (.m (.m (.c (2)) (.p b 3)) param) (.m (.c (10)) (.p b 2))) param) (.m (.c (8)) b))
  | .leftPlus => (.a (.m (.m (.c (8)) b) param) (.c (32)))
  | .horizonMinus => (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.m (.m (.c (24)) b) (.p c 2)) param) (.m (.c (96)) (.p c 2))) param) (.m (.m (.c (-48)) b) c)) param) (.m (.c (-192)) c)) param) (.m (.c (24)) b)) param) (.c (96)))
  | .horizonPlus => (.a (.m (.a (.m (.a (.m (.a (.m (.a (.m (.m (.m (.c (6)) b) (.p c 2)) param) (.m (.c (6)) (.p c 2))) param) (.m (.m (.c (-12)) b) c)) param) (.m (.c (-12)) c)) param) (.m (.c (6)) b)) param) (.c (6)))
  | .innerMinus => (.a (.m (.m (.c (6)) b) param) (.c (6)))
  | .innerPlus => (.m (.c (8)) b)
  | .outerMinus => (.m (.c (8)) b)
  | .outerPlus => (.a (.m (.a (.m (.m (.c (2)) (.p b 3)) param) (.m (.c (10)) (.p b 2))) param) (.m (.c (8)) b))
  | .rightMinus => (.a (.m (.a (.m (.m (.c (2)) (.p b 3)) param) (.m (.c (10)) (.p b 2))) param) (.m (.c (8)) b))
  | .leftPivot => (.a (.m (.m (.c (4)) b) param) (.c (16)))
  | .horizonPivot => (.c (1))
  | .innerPivot => (.m (.c (4)) b)
  | .outerPivot => (.a (.m (.p b 2) param) (.m (.c (4)) b))

def denominatorOrder : Observable→ℕ
  | .leftTime => 4
  | .horizon01 => 4
  | .horizon02 => 4
  | .inner02 => 7
  | .leftDifference => 4
  | .innerDifference => 7
  | .innerBalance => 7
  | .outerBalance => 7
  | .leftPlus => 4
  | .horizonMinus => 6
  | .horizonPlus => 6
  | .innerMinus => 6
  | .innerPlus => 7
  | .outerMinus => 7
  | .outerPlus => 7
  | .rightMinus => 7
  | .leftPivot => 4
  | .horizonPivot => 0
  | .innerPivot => 5
  | .outerPivot => 5

end
end BlackLens.FiveRod.Extremal.Chart
