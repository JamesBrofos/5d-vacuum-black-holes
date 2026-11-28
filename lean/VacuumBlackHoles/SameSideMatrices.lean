import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Common-endpoint products (106), (119) for a horizon followed by a list of
finite axis rods. All coordinates use the doubled spectral parameter. -/
namespace VacuumBlackHoles.SameSide
open Matrix
open scoped Matrix

abbrev Mat (R : Type*) := Matrix (Fin 3) (Fin 3) R

structure Frame (R : Type*) where
  basis : Mat R
  inv : Mat R

structure Rod (R : Type*) extends Frame R where
  length : R
  lower : R × R
  upper : R × R

structure Corner (R : Type*) where
  atY : R
  left : Rod R
  right : Rod R

structure Axis (R : Type*) where
  slope : R
  length : R
  f0 : R
  f1 : R

structure Data (R : Type*) where
  j1 : R
  j2 : R
  w1 : R
  w2 : R
  axes : List (Axis R)

section Ring
variable {R : Type*} [CommRing R]

def infinityForm : Mat R := !![-1,0,0; 0,1,0; 0,0,-1]
def core (b : R × R) (x : R) : Mat R := !![-1,0,b.1; 0,-1,b.2; 0,0,x]
def adjCore (b : R × R) (x : R) : Mat R := !![-x,0,b.1; 0,-x,b.2; 0,0,1]
def Frame.block (a : Frame R) (b : R × R) (x : R) : Mat R := a.basis * core b x * a.inv
def Frame.adj (a : Frame R) (b : R × R) (x : R) : Mat R := a.basis * adjCore b x * a.inv

def Data.h (p : Data R) := 1-p.w1*p.j1-p.w2*p.j2
def finiteRod (a : Axis R) : Rod R :=
  ⟨⟨!![1,0,0;0,1,0;0,-a.slope,1],!![1,0,0;0,1,0;0,a.slope,1]⟩,
    a.length,(0,0),(a.f0,a.f1)⟩
def Data.left (p : Data R) : Rod R :=
  ⟨⟨1,1⟩,0,(0,0),(p.w2-(p.axes.map Axis.f0).sum,-p.w2*p.j1-(p.axes.map Axis.f1).sum)⟩
def Data.horizon (p : Data R) : Rod R :=
  ⟨⟨!![-p.w1,-p.w2,1;1,0,0;0,1,0],!![0,1,0;0,0,1;1,p.w1,p.w2]⟩,
    p.h,(0,0),(p.j1,p.j2)⟩
def Data.right (p : Data R) : Rod R :=
  let swap : Mat R := !![1,0,0;0,0,1;0,1,0]
  ⟨⟨swap,swap⟩,0,(-p.w1+(p.axes.map (fun a => a.slope*a.f0)).sum,
    p.w1*p.j2-(p.axes.map (fun a => a.slope*(a.length+a.slope*a.f1))).sum),(0,0)⟩

def junctions (y : R) (a : Rod R) : List (Rod R) → List (Corner R)
  | [] => []
  | b :: rest => ⟨y,a,b⟩ :: junctions (y+b.length) b rest

def Data.corners (p : Data R) : List (Corner R) :=
  junctions 0 p.left (p.horizon :: (p.axes.map finiteRod ++ [p.right]))

def Corner.forward (c : Corner R) (y : R) : Mat R :=
  c.left.adj c.left.upper (y-c.atY) * c.right.block c.right.lower (y-c.atY)
def Corner.backward (c : Corner R) (y : R) : Mat R :=
  c.right.adj c.right.lower (y-c.atY) * c.left.block c.left.upper (y-c.atY)

def forwardProduct (cs : List (Corner R)) (y : R) : Mat R :=
  (cs.map (fun c => c.forward y)).prod
def backwardProduct (cs : List (Corner R)) (y : R) : Mat R :=
  (cs.reverse.map (fun c => c.backward y)).prod

/-- The cleared spectral matrix and the cleared adapted matrix in (119). -/
def spectral (p : Data R) (y : R) : Mat R := infinityForm * forwardProduct p.corners y
def numerator (before after : List (Corner R)) (a : Rod R) (y : R) : Mat R :=
  -(a.inv * backwardProduct before y * infinityForm * (forwardProduct after y)ᵀ * a.invᵀ)

end Ring

section Field
variable {R : Type*} [Field R]

/-- Two physical entries of the incident matrices, divided by the other
pole factors. The additional two converts a y-residue to the k-residue. -/
def cornerEntries (p : Data R) (i j : Fin 3) : List (R × R) :=
  p.corners.mapIdx fun k c =>
    let before := p.corners.take k
    let after := p.corners.drop (k+1)
    let denominator := 2 * ((before ++ after).map (fun a => c.atY-a.atY)).prod
    ((numerator before (c::after) c.left c.atY) i j / denominator,
     (numerator (before ++ [c]) after c.right c.atY) i j / denominator)

end Field
end VacuumBlackHoles.SameSide
