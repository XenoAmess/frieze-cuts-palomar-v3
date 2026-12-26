module
public import Std
@[expose] public section
section
-- Cuts
open Lean.Grind
namespace Cuts
variable {R : Type} [CommRing R]
structure Mat (R : Type) where
  a : R
  b : R
  c : R
  d : R
def mul (P Q : Mat R) : Mat R :=
  ⟨P.a*Q.a+P.b*Q.c, P.a*Q.b+P.b*Q.d, P.c*Q.a+P.d*Q.c, P.c*Q.b+P.d*Q.d⟩
def step (x : R) : Mat R := ⟨x,-1,1,0⟩
def scalar (x : R) : Mat R := ⟨x,0,0,x⟩
def sign (x : R) := x = 1 ∨ x = -1
def M : List R → Mat R
  | [] => scalar 1
  | x::t => mul (M t) (step x)
def K (w : List R) := (M w).a
def solution (w : List R) := ∃ s, sign s ∧ M w = scalar s
def turn (w : List R) (rev : Bool) (k : Nat) :=
  let u := if rev then w.reverse else w
  u.drop k ++ u.take k
def reducible (w : List R) : Prop :=
  ∃ (rev : Bool) (k : Nat) (a b : List R) (u v x y : R), a ≠ [] ∧ b ≠ [] ∧
    turn w rev k = (u+y) :: (a ++ (v+x) :: b) ∧ solution (x :: (b ++ [y]))
def cut (w : List R) (rev : Bool) (k r : Nat) :=
  1 ≤ r ∧ r+3 ≤ w.length ∧ sign (K ((turn w rev k).drop (w.length-r)))
end Cuts
end
section
-- Projection
open Lean.Grind
namespace Cuts
open scoped Fin.IntCast
variable {p : Nat} [NeZero p]
def red (m : Nat) [NeZero m] (w : List Int) := w.map (fun x => (IntCast.intCast x : Fin m))
def liftMat (m : Nat) [NeZero m] (P : Mat Int) : Mat (Fin m) :=
  ⟨IntCast.intCast P.a, IntCast.intCast P.b, IntCast.intCast P.c, IntCast.intCast P.d⟩
end Cuts
end
section
-- Geometry
open Lean.Grind
namespace Cuts
variable {R : Type} [CommRing R]
def cross (x y : R × R) := x.1*y.2-x.2*y.1
def top (P : Mat R) := (P.a,P.b)
def bot (P : Mat R) := (P.c,P.d)
def oriented (P : Mat R) := cross (bot P) (top P) = 1
end Cuts
end
section
-- Walk
open Lean.Grind
namespace Cuts
variable {R : Type} [CommRing R]
def flip (z : R × R) := (-z.1,-z.2)
def same (v w : R × R) := v = w ∨ v = flip w
def agrees (P Q : Mat R) := same (top P) (top Q) ∧ same (bot P) (bot Q)
def appendV (P : Mat R) (z : R × R) : Mat R := ⟨z.1,z.2,P.a,P.b⟩
def nextFrame (P : Mat R) (x : R) := mul (step x) P
def walks (P : Mat R) : List (R × R) → Prop
  | [] => True
  | z :: zs => sign (cross (top P) z) ∧ walks (appendV P z) zs
def lastFrame (P : Mat R) : List (R × R) → Mat R
  | [] => P
  | z :: zs => lastFrame (appendV P z) zs
def closed (P : Mat R) (zs : List (R × R)) :=
  walks P zs ∧ agrees (lastFrame P zs) P
def follows (P : Mat R) : List R → List (R × R) → Prop
  | [], [] => True
  | x :: xs, z :: zs => same (top (nextFrame P x)) z ∧ follows (nextFrame P x) xs zs
  | _, _ => False
def equiv : List (R × R) → List (R × R) → Prop
  | [], [] => True
  | z :: zs, v :: vs => same z v ∧ equiv zs vs
  | _, _ => False
end Cuts
end
section
-- Sieve
namespace Sieve
variable {α β D : Type}
def total (l : List α) (f : α → Int) := (l.map f).sum
def hit (b : Bool) : Int := if b then 1 else 0
def subsets : List D → List (List D)
  | [] => [[]]
  | x :: t => subsets t ++ (subsets t).map (x :: ·)
def alt (s : List D) : Int := (-1 : Int)^s.length
def obstruct (d : List D) (a b : D → Bool) :=
  hit (d.any b && !(d.any fun x => a x && b x))
end Sieve
end
section
-- Mixing
open Sieve
namespace Mixing
variable {X : Type}
def walks (N : X → List X) (e : X → X → Bool) (y : X) : Nat → X → Int
  | 0 => fun x => hit (e x y)
  | k+1 => fun x => total (N x) (walks N e y k)
structure Laws [BEq X] (N : X → List X) (e d : X → X → Bool) (p : Int) : Prop where
  degree : ∀ x, ((N x).length : Int) = p
  common : ∀ x y, walks N e y 1 x =
    p * hit (x == y) + 2*(1-hit (d x y))
  lines : ∀ x y, total (N x) (fun z => hit (d z y)) = 1-hit (d x y)
  single : ∀ x y, total (N x) (fun z => hit (z == y)) = hit (e x y)
variable {N : X → List X} {e d : X → X → Bool} {p : Int}
variable [BEq X] (h : Laws N e d p)
end Mixing
end
section
-- Farey
open Lean.Grind Cuts Sieve
open scoped Classical
namespace Farey
variable {R : Type} [Field R]
structure Frame (R : Type) [Field R] where
  x : R × R
  u : R × R
  det : cross x u = 1
noncomputable instance : BEq (Frame R) := ⟨fun v w => decide (same v.x w.x)⟩
noncomputable def edge (v w : Frame R) := decide (sign (cross v.x w.x))
noncomputable def line (v w : Frame R) := decide (cross v.x w.x = 0)
theorem stepDet (v : Frame R) (t : R) : cross (v.u.1+t*v.x.1,v.u.2+t*v.x.2) (Cuts.flip v.x) = 1 := by sorry
def stepV (v : Frame R) (t : R) : Frame R :=
  ⟨(v.u.1+t*v.x.1,v.u.2+t*v.x.2), Cuts.flip v.x, stepDet v t⟩
def nb (l : List R) (v : Frame R) := l.map (stepV v)
theorem turn (v : Frame R) (t : R) :
    cross v.x (stepV v t).x = 1 := by sorry
theorem frame_exists (x : R × R) (h : x ≠ (0,0)) :
    ∃ v : Frame R, v.x = x := by sorry
end Farey
end
section
open Lean.Grind Cuts Sieve Farey
open scoped Classical
namespace Totals
variable {R : Type} [Field R]
def mat (v : Frame R) : Mat R := ⟨v.x.1,v.x.2,-v.u.1,-v.u.2⟩
def alphabet (l : List R) : Nat → List (List R)
  | 0 => [[]]
  | n+1 => l.flatMap (fun x => (alphabet l n).map (x :: ·))
noncomputable def paths (l : List R) (v : Frame R) (P : Mat R) (n : Nat) :=
  total (alphabet l n) (fun w => hit (decide (agrees (mul (M w) (mat v)) P)))
noncomputable def count (l : List R) (n : Nat) :=
  total (alphabet l n) (fun w => hit (decide (solution w)))
end Totals
end
section
-- Distance
open Lean.Grind Cuts Farey Sieve Mixing
open scoped Classical
namespace Distance
variable {X : Type}
variable [BEq X]
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R)≠0)
end Distance
end
section
-- Splice
open Lean.Grind Cuts Farey Sieve Totals Distance
open scoped Classical
namespace Splice
variable {R : Type} [Field R]
def run (x : Frame R) : List R → Frame R
  | [] => x
  | t::ts => run (stepV x t) ts
variable (l : List R)
noncomputable def weigh (n : Nat) (f : List R → Int) :=
  total (alphabet l n) (fun w => f w*hit (decide (solution w)))
variable (nd : l.Nodup) (full : ∀ t, t ∈ l)
variable (odd : (2:R)≠0)
end Splice
end
section
-- ArcCounts
open Lean.Grind Cuts Farey Sieve Totals Distance Splice
open scoped Classical
namespace ArcCounts
variable {R : Type} [Field R] (l : List R)
def shift (w : List R) (i : Nat) := w.drop i ++ w.take i
noncomputable def chord (x : Frame R) (i a : Nat) (w : List R) :=
  hit (edge x (run x ((shift w i).take a)))
noncomputable def back (x : Frame R) (i : Nat) (w : List R) :=
  hit (run x ((shift w i).take 2)==x)
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
end ArcCounts
end
section
-- Around
open Lean.Grind Cuts Farey Sieve Totals Distance Splice ArcCounts
open scoped Classical
namespace Around
variable {R : Type} [Field R]
def visit (x : Frame R) (w : List R) (i : Nat) := run x ((w++w).take i)
end Around
end
section
-- Sizes
open Lean.Grind Cuts Farey Sieve Totals Distance
namespace Sizes
def near (d e : Int) := -e ≤ d ∧ d ≤ e
def main (n : Nat) : Int := if n=4 then 3 else 2
def range (p X a T : Int) :=
  0<X ∧ 0<T ∧ X≤2*T ∧ T≤4*X ∧ near (p*(T-a*X)) (6*X)
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
end Sizes
end
section
-- Errors
open Lean.Grind Cuts Farey Totals Sizes
namespace Errors
def coeff (a b : Nat) : Int := if a=3 ∨ b=3 then 3 else 2
end Errors
end
section
-- Sample
open Lean.Grind Cuts Farey Sieve Totals Distance Splice ArcCounts Around
open scoped Classical
namespace Sample
variable {R : Type} [Field R] (l : List R)
noncomputable def population (n : Nat) := (alphabet l n).filter (fun w => decide (solution w))
noncomputable def number (n : Nat) (f : List R → Bool) : Int := ((population l n).filter f).length
noncomputable def E (x : Frame R) (i a : Nat) (w : List R) : Bool :=
  edge (visit x w i) (visit x w (i+a))
noncomputable def Y (x : Frame R) (i : Nat) (w : List R) : Bool :=
  visit x w (i+2)==visit x w i
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
end Sample
end
section
-- Single
open Lean.Grind Cuts Farey Sieve Totals Splice Around Sample Sizes Errors
namespace Single
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
end Single
end
section
-- WalkSample
open Lean.Grind Cuts Farey Sieve Totals Splice Around Sample Sizes Errors
namespace WalkSample
variable {R : Type} [Field R]
end WalkSample
end
section
-- Segment
open Lean.Grind Cuts Farey Sieve Totals Distance Splice Around
open scoped Classical
namespace Segment
variable {R : Type} [Field R] (l : List R)
def stepSum (x : Frame R) (i : Nat) (f : Frame R → Int) :=
  total (alphabet l i) (fun w => f (run x w))
noncomputable def gate (ret : Bool) (x z : Frame R) :=
  if ret then z==x else edge x z
def width (ret : Bool) : Nat := if ret then 0 else 1
noncomputable def factor (ret : Bool) (a : Nat) : Int :=
  if ret then l.length else count l (a+1)
noncomputable def restricted (x : Frame R) (a : Nat) (ret : Bool) (f : Frame R → Int) :=
  stepSum l x a (fun z => hit (gate ret x z)*f z)
def stable (f : Frame R → Int) := ∀ x y, same x.x y.x → f x=f y
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
end Segment
end
section
-- Gluing
open Lean.Grind Cuts Farey Sieve Totals Distance Splice Around Segment
open scoped Classical
namespace Gluing
variable {R : Type} [Field R] (l : List R)
noncomputable def check (x : Frame R) (r : Bool) (a i : Nat) (w : List R) :=
  gate r (visit x w i) (visit x w (i+a))
noncomputable def pair (x : Frame R) (r s : Bool) (a j b i : Nat) (w : List R) :=
  check x r a i w && check x s b (i+(a+j)) w
noncomputable def front (x : Frame R) (r s : Bool) (a j b : Nat) (w : List R) :=
  hit (gate r x (run x (w.take a))) *
    hit (gate s (run x (w.take (a+j))) (run x (w.take (a+j+b))))
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
end Gluing
end
section
-- PairCounts
open Lean.Grind Cuts Farey Sieve Totals Splice Around ArcCounts Sample Segment Gluing
namespace PairCounts
variable {R : Type} [Field R]
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
end PairCounts
end
section
-- Separated
open Lean.Grind Cuts Farey Sieve Totals Splice Around Sample Segment Gluing
namespace Separated
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
end Separated
end
section
-- Crossing
open Lean.Grind Cuts Farey Sieve Totals Splice Around ArcCounts Sample Segment
open scoped Classical
namespace Crossing
variable {R : Type} [Field R] (l : List R)
noncomputable def events (x : Frame R) (r s : Bool) (a j b i : Nat) (w : List R) :=
  Gluing.check x r (a+j) i w && Gluing.check x s (j+b) (i+a) w
noncomputable def front (x : Frame R) (r s : Bool) (a j b : Nat) (w : List R) :=
  hit (gate r x (run x (w.take (a+j)))) *
    hit (gate s (run x (w.take a)) (run x (w.take (a+j+b))))
end Crossing
end
section
-- Transport
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment
open scoped Classical
namespace Transport
variable {R : Type} [Field R]
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
end Transport
end
section
-- Insertion
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
open scoped Classical
namespace Insertion
variable {R : Type} [Field R] (l : List R)
noncomputable def choices (r : Bool) (x z : Frame R) :=
  total (nb l x) (fun y => hit (gate r y z))
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
end Insertion
end
section
-- Collision
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
open scoped Classical
namespace Collision
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
end Collision
end
section
-- Rare
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
namespace Rare
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
end Rare
end
section
-- Incident
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Insertion
namespace Incident
variable {R : Type} [Field R] (l : List R)
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
variable (hp : 3≤(l.length:Int))
end Incident
end
section
-- Orbit
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
namespace Orbit
variable {R : Type} [Field R]
def vertex (x : Frame R) (w : List R) (i : Nat) := visit x w (i%w.length)
noncomputable def link (x : Frame R) (r : Bool) (u v : Nat) (w : List R) :=
  gate r (vertex x w u) (vertex x w v)
noncomputable def ret (x : Frame R) (i : Nat) := link x true i (i+2)
noncomputable def event (x : Frame R) (s : Bool) (u v : Nat) (w : List R) :=
  if s then link x true u v w else
    link x false u v w &&
    !(decide (v=u+3) && (ret x u w || ret x (u+1) w)) &&
    !(decide (u+w.length=v+3) && (ret x v w || ret x (v+1) w))
end Orbit
end
section
-- Offsets
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit
open scoped Classical
namespace Offsets
variable {R : Type} [Field R]
def proper (s : Bool) (n u v : Nat) :=
  2≤v-u ∧ v+2≤u+n ∧ v<n ∧
  (s=true → (v=u+2 ∨ u+n=v+2) ∧ ¬(u=0 ∧ v=2))
noncomputable def both (x : Frame R) (i u v : Nat) (s : Bool) (w : List R) :=
  ret x i w && event x s (i+u) (i+v) w
end Offsets
end
section
-- ReturnPairs
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Offsets
namespace ReturnPairs
variable {R : Type} [Field R]
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
end ReturnPairs
end
section
-- Noncrossing
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Offsets
namespace Noncrossing
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
noncomputable def residuals (x : Frame R) (i a j b : Nat) (w : List R) :=
  event x false i (i+a) w && event x false (i+(a+j)) (i+(a+j)+b) w
end Noncrossing
end
section
-- Correction
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit
open scoped Classical
namespace Correction
variable {R : Type} [Field R]
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
end Correction
end
section
-- Vertices
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
open scoped Classical
namespace Vertices
variable {R : Type} [Field R]
noncomputable def reps (V : List (Frame R)) :=
  ∀ x, total V (fun z => hit (z==x))=1
noncomputable def reduce : List (Frame R) → List (Frame R)
  | [] => []
  | x::L => if L.any (fun z => z==x) then reduce L else x::reduce L
theorem eq_test (x y z : Frame R) (e : (x==y)=true) : (z==x)=(z==y) := by sorry
theorem mass (L : List (Frame R)) (y : Frame R) :
    total (reduce L) (fun z => hit (z==y))=hit (L.any (fun z => z==y)) := by sorry
noncomputable def lift (x : Frame R) (z : R × R) :=
  if h : z=(0,0) then x else Classical.choose (frame_exists z h)
theorem exists_reps (l : List R) (full : ∀ t, t ∈ l) (x : Frame R) :
    ∃ V : List (Frame R), reps V := by sorry
variable (V : List (Frame R)) (hV : reps V)
include hV
theorem point (x : Frame R) (f : Frame R → Int) (hf : stable f) :
    total V (fun z => hit (x==z)*f z)=f x := by sorry
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
include nd full
theorem expand (x : Frame R) (a : Nat) (f : Frame R → Int) (hf : stable f) :
    stepSum l x (a+1) f=total V (fun z => Mixing.walks (nb l) edge z a x*f z) := by sorry
theorem neighbours (x : Frame R) (f : Frame R → Int) (hf : stable f) :
    total V (fun z => hit (edge x z)*f z)=total (nb l x) f := by sorry
end Vertices
end
section
-- Regular
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices
open scoped Classical
namespace Regular
variable {R : Type} [Field R]
noncomputable def A (x y : Frame R) := hit (edge x y)
noncomputable def D (x y : Frame R) := hit (line x y)
theorem sym (x y : Frame R) : A x y=A y x := by sorry
theorem edge_ok (x : Frame R) : stable (A x) := by sorry
theorem line_ok (x : Frame R) : stable (fun y => D y x) := by sorry
variable (V : List (Frame R)) (hV : reps V) (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
include hV nd full
theorem degree (x : Frame R) : total V (A x)=l.length := by sorry
theorem reverse (x : Frame R) : total V (fun y => A y x)=l.length := by sorry
theorem average (f : Frame R → Int) (hf : stable f) :
    total V (fun x => total (nb l x) f)=(l.length:Int)*total V f := by sorry
theorem card (x : Frame R) (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) :
    2*(V.length:Int)=(l.length:Int)^2-1 := by sorry
end Regular
end
section
-- Common
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular
open scoped Classical
namespace Common
variable {R : Type} [Field R]
noncomputable def B (l : List R) (x y : Frame R) := Mixing.walks (nb l) edge y 1 x
noncomputable def leg (a : Bool) (x y : Frame R) : Int := if a then A x y else 1
variable (V : List (Frame R)) (hV : reps V) (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
include hV nd full
theorem two (x y : Frame R) :
    total V (fun z => A x z*A y z)=B l x y := by sorry
theorem all (z : Frame R) : total V (fun y => B l y z)=(l.length:Int)^2 := by sorry
omit hV nd full in
theorem fixed (x : Frame R) (f g : Frame R → Int) (L : List (Frame R))
    (h : ∀ z, edge x z=true → f z=g z) :
    total L (fun z => A x z*f z)=total L (fun z => A x z*g z) := by sorry
variable (odd : (2:R)≠0)
include odd
omit hV in
theorem on_edge (x y : Frame R) (e : edge x y=true) : B l x y=2 := by sorry
theorem three (x z : Frame R) (e : edge x z=true) :
    total V (fun y => A x y*B l y z)=3*(l.length:Int)-2 := by sorry
theorem row (a b c : Bool) (x z : Frame R) (e : edge x z=true) :
    let p : Int := l.length
    total V (fun y => leg a x y*(leg b y z*
      total V (fun w => A y w*leg c z w))) =
    if c then
      if b then (if a then 4 else 2*p) else (if a then 3*p-2 else p^2)
    else
      if b then (if a then 2*p else p^2) else (if a then p^2 else (V.length:Int)*p) := by sorry
end Common
end
section
-- Quadruples
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common
namespace Quadruples
variable {R : Type} [Field R]
abbrev Q (R : Type) [Field R] := Frame R → Frame R → Frame R → Frame R → Int
def sum (V : List (Frame R)) (f : Q R) :=
  total V (fun x => total V (fun y => total V (fun z => total V (f x y z))))
theorem roll (V : List (Frame R)) (f : Q R) :
    sum V f=sum V (fun y z w x => f x y z w) := by sorry
noncomputable def weight (a b c d : Bool) (x y z w : Frame R) :=
  A x z*(leg a x y*(leg b y z*(A y w*(leg c z w*leg d w x))))
noncomputable def maps (V : List (Frame R)) (a b c d : Bool) := sum V (weight a b c d)
theorem turn (V : List (Frame R)) (a b c d : Bool) :
    maps V a b c d=maps V b c d a := by sorry
def units (a b c d : Bool) := a.toNat+b.toNat+c.toNat+d.toNat
def value (p v : Int) (a b c d : Bool) :=
  match units a b c d with
  | 0 => (p*v)^2
  | 1 => v*p^3
  | 2 => if ((a && c) || (b && d)) then p*v*(3*p-2) else 2*p^2*v
  | _ => 4*p*v
theorem turn_value (p v : Int) (a b c d : Bool) :
    value p v a b c d=value p v b c d a := by sorry
variable (V : List (Frame R)) (hV : reps V) (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0)
include hV nd full odd
theorem normal (a b c : Bool) :
    maps V a b c false=value l.length V.length a b c false := by sorry
theorem original (a b c d : Bool) (ok : units a b c d≤3) :
    maps V a b c d=value l.length V.length a b c d := by sorry
end Quadruples
end
section
-- Kernel
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common
open scoped Classical
namespace Kernel
variable {R : Type} [Field R] (l : List R)
noncomputable def pathsOf (n : Nat) (x y : Frame R) := Mixing.walks (nb l) edge y (n-1) x
def base (x : Frame R) (t : R) : Frame R :=
  ⟨x.x,(stepV x t).x,Farey.turn _ _⟩
theorem sym_line (x y : Frame R) : line x y=line y x := by sorry
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem sym (n : Nat) (x y : Frame R) : pathsOf l n x y=pathsOf l n y x := by sorry
theorem stable (n : Nat) (x : Frame R) :
    Segment.stable (fun y => pathsOf l n x y) := by sorry
theorem close (x w : Frame R) (d : Nat) (hd : 1≤d) :
    total l (fun t => paths l w (mat (base x t)) d)=pathsOf l d w x := by sorry
omit odd in
theorem split (V : List (Frame R)) (hV : reps V) (x : Frame R) (n : Nat) (hn : 1≤n)
    (f : Frame R → Int) (hf : Segment.stable f) :
    stepSum l x n f=total V (fun z => pathsOf l n x z*f z) := by sorry
end Kernel
end
section
-- Cylinder
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace Cylinder
variable {R : Type} [Field R]
def invariant (f : Q R) :=
  ∀ x y z w x' y' z' w' : Frame R, same x.x x'.x → same y.x y'.x →
    same z.x z'.x → same w.x w'.x → f x y z w=f x' y' z' w'
def read (x : Frame R) (a b c : Nat) (f : Q R) (w : List R) :=
  f x (run x (w.take a)) (run x (w.take (a+b))) (run x (w.take (a+b+c)))
variable (l : List R)
theorem raw (x : Frame R) (a b c d : Nat) (f : Q R) :
    weigh l (a+b+c+d) (read x a b c f) =
      stepSum l x a (fun y => stepSum l y b (fun z =>
        stepSum l z c (fun w => f x y z w*paths l w (mat x) d))) := by sorry
def congruous (g : Frame R → Frame R → Int) :=
  ∀ y z y' z' : Frame R, same y.x y'.x → same z.x z'.x → g y z=g y' z'
variable (nd : l.Nodup) (full : ∀ t, t ∈ l)
include nd full
theorem stable_sum (a : Nat) (f : Frame R → Frame R → Int) (hf : congruous f) :
    stable (fun x => stepSum l x a (f x)) := by sorry
variable (odd : (2:R)≠0) (V : List (Frame R)) (hV : reps V)
include odd hV
theorem free (x : Frame R) (a b c d : Nat) (f : Q R) (hf : invariant f)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d) :
    weigh l (a+b+c+d) (read x a b c f) =
    total V (fun y => Kernel.pathsOf l a x y *
      total V (fun z => Kernel.pathsOf l b y z *
        total V (fun w => Kernel.pathsOf l c z w * (f x y z w * paths l w (mat x) d)))) := by sorry
end Cylinder
end
section
-- FourTrace
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace FourTrace
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (V : List (Frame R)) (hV : reps V)
noncomputable def product (a b c d : Nat) (f : Q R) (x y z w : Frame R) :=
  Kernel.pathsOf l a x y * (Kernel.pathsOf l b y z *
    (Kernel.pathsOf l c z w * (f x y z w * Kernel.pathsOf l d w x)))
include nd full odd hV
theorem original (a b c d : Nat) (f : Q R) (hf : Cylinder.invariant f)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d)
    (M : Int) (hm : ∀ x : Frame R, weigh l (a+b+c+d) (Cylinder.read x a b c f)=M) :
    (V.length:Int)*((l.length:Int)*M)=sum V (product l a b c d f) := by sorry
end FourTrace
end
section
-- Good
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace Good
variable {R : Type} [Field R]
noncomputable def skip (k : Nat) (x y : Frame R) := !(decide (k=2) && gate true x y)
noncomputable def test (a b c d : Nat) (x y z w : Frame R) :=
  gate false x z && gate false y w && skip a x y && skip b y z && skip c z w && skip d x w
noncomputable def f (a b c d : Nat) (x y z w : Frame R) := hit (test a b c d x y z w)
noncomputable def good (x : Frame R) (i a b c d : Nat) (u : List R) :=
  test a b c d (Orbit.vertex x u i) (Orbit.vertex x u (i+a))
    (Orbit.vertex x u (i+(a+b))) (Orbit.vertex x u (i+(a+b+c)))
theorem invariant (a b c d : Nat) : Cylinder.invariant (f (R:=R) a b c d) := by sorry
theorem independent (a b c d : Nat) (x y : Frame R) (u : List R) :
    Cylinder.read x a b c (f a b c d) u=Cylinder.read y a b c (f a b c d) u := by sorry
theorem raw (l : List R) (x : Frame R) (i a b c d : Nat) (hi : i<a+b+c+d) (y : Frame R) :
    weigh l (a+b+c+d) (Cylinder.read y a b c (f a b c d)) =
      number l (a+b+c+d) (good x i a b c d) := by sorry
end Good
end
section
-- GapFactors
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace GapFactors
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
def cost (p : Int) (a : Nat) := 3*p^(a-2)
noncomputable def kept (a : Nat) (x y : Frame R) := hit (Good.skip a x y)*Kernel.pathsOf l a x y
noncomputable def limit (a : Nat) (x y : Frame R) := cost l.length a*leg (decide (a=1)) x y
theorem hit_and (u v : Bool) : hit (u && v)=hit u*hit v := by sorry
theorem pos (x y : Frame R) : 0≤A x y := by sorry
def within (a b : Int) := 0≤a ∧ a≤b
theorem mult {a b c d : Int} (h : within a b) (t : within c d) : within (a*c) (b*d) := by sorry
include nd full odd
theorem two (x y : Frame R) : within (kept l 2 x y) 2 := by sorry
include hp
theorem bound (a : Nat) (ha : 1≤a) (x y : Frame R) : within (kept l a x y) (limit l a x y) := by sorry
theorem term (a b c d : Nat) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d)
    (x y z w : Frame R) :
    FourTrace.product l a b c d (Good.f a b c d) x y z w ≤
      (cost l.length a*cost l.length b*cost l.length c*cost l.length d)*
      weight (decide (a=1)) (decide (b=1)) (decide (c=1)) (decide (d=1)) x y z w := by sorry
end GapFactors
end
section
-- Exponents
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace Exponents
open GapFactors
theorem cases_bound (p v : Int) (hp : 3≤p) (hv : 0≤v) (h : v≤p^2)
    (a b c d : Bool) (hs : units a b c d≤3) :
    value p v a b c d ≤ 4*p^(6-units a b c d) := by sorry
def s (a b c d : Nat) := units (decide (a=1)) (decide (b=1)) (decide (c=1)) (decide (d=1))
theorem indices (a b c d : Nat) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d)
    (hn : 7≤a+b+c+d) :
    s a b c d≤3 ∧ (a-2)+(b-2)+(c-2)+(d-2)+(6-s a b c d)=a+b+c+d-2 := by sorry
theorem calc_bound (p v : Int) (hp : 3≤p) (hv : 0≤v) (h : v≤p^2)
    (a b c d : Nat) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d)
    (hn : 7≤a+b+c+d) :
    (cost p a*cost p b*cost p c*cost p d)*
      value p v (decide (a=1)) (decide (b=1)) (decide (c=1)) (decide (d=1)) ≤ 324*p^(a+b+c+d-2) := by sorry
theorem ratio (p v M T : Int) (hp : 3≤p) (hv : 2*v=p^2-1) (hm : 0≤M)
    (n : Nat) (hn : 7≤n) (r : p^(n-3)≤2*T) (t : v*(p*M)≤324*p^(n-2)) :
    p^2*M≤1944*T := by sorry
end Exponents
end
section
-- Interior
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace Interior
open Good GapFactors Exponents
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem original (x : Frame R) (i a b c d : Nat)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d) (hn : 7≤a+b+c+d) (hi : i<a+b+c+d) :
    (l.length:Int)^2*number l (a+b+c+d) (good x i a b c d) ≤ 1944*count l (a+b+c+d) := by sorry
end Interior
end
section
-- Pivot
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
open Orbit
namespace Pivot
variable {R : Type} [Field R]
theorem reduce_ret (x : Frame R) (w : List R) (i a : Nat) :
    ret x (i%w.length+a) w=ret x (i+a) w := by sorry
theorem reduce_event (x : Frame R) (w : List R) (i a : Nat) (s : Bool) :
    event x s (i%w.length) (i%w.length+a) w=event x s i (i+a) w := by sorry
theorem reverse_ret (x : Frame R) (w : List R) (i : Nat) :
    ret x (i+w.length) w=ret x i w := by sorry
theorem reverse_event (x : Frame R) (w : List R) (i j : Nat) (s : Bool) :
    event x s j (i+w.length) w=event x s i j w := by sorry
noncomputable def bad (x : Frame R) (i a : Nat) (w : List R) :=
  ret x i w && event x false i (i+a) w
theorem bound (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) (x : Frame R) (n i a : Nat)
    (hn : 7≤n) (ha : 2≤a) (hu : a+2≤n) :
    (l.length:Int)^2*number l n (bad x i a) ≤272*count l n := by sorry
end Pivot
end
section
-- Discard
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
open Orbit Pivot
namespace Discard
variable {R : Type} [Field R]
noncomputable def pair (x : Frame R) (i a b c : Nat) (w : List R) :=
  event x false i (i+(a+b)) w && event x false (i+a) (i+(a+b+c)) w
theorem local_skip (x : Frame R) (w : List R) (i k : Nat) (h : ret x i w≠true) :
    Good.skip k (vertex x w i) (vertex x w (i+k))=true := by sorry
theorem cover (x : Frame R) (w : List R) (i a b c d : Nat) (len : w.length=a+b+c+d)
    (t : pair x i a b c w=true) :
    Good.good x i a b c d w=true ∨ bad x i (a+b) w=true ∨ bad x (i+a) (b+c) w=true ∨
    bad x (i+(a+b)) (c+d) w=true ∨ bad x (i+(a+b+c)) (d+a) w=true := by sorry
theorem union5 (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (n : Nat)
    (f g a b c d : List R → Bool) (h : ∀ w, w.length=n → f w=true →
      g w=true ∨ a w=true ∨ b w=true ∨ c w=true ∨ d w=true) :
    number l n f≤number l n g+number l n a+number l n b+number l n c+number l n d := by sorry
end Discard
end
section
-- Alternating
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace Alternating
open Orbit Pivot
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem original (x : Frame R) (i a b c d : Nat)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d) (hn : 7≤a+b+c+d) (hi : i<a+b+c+d) :
    (l.length:Int)^2*number l (a+b+c+d) (Discard.pair x i a b c)≤3032*count l (a+b+c+d) := by sorry
end Alternating
end
section
-- Entries
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
open Orbit Pivot
namespace Entries
variable {R : Type} [Field R]
def valid (n : Nat) (r : Bool) (i a : Nat) :=
  i<n ∧ 2≤a ∧ a+2≤n ∧ (if r then a=2 else i+a<n)
noncomputable def joint (x : Frame R) (r s : Bool) (i a j b : Nat) (w : List R) :=
  event x r i (i+a) w && event x s j (j+b) w
theorem shift_event (x : Frame R) (w : List R) (r : Bool) (i j : Nat) :
    event x r (i+w.length) (j+w.length) w=event x r i j w := by sorry
theorem offset (n : Nat) (r s : Bool) (i a j b : Nat)
    (hn : 7≤n) (p : valid n r i a) (q : valid n s j b)
    (ne : ¬(r=s ∧ i=j ∧ a=b)) :
    ∃ u v, 2≤v-u ∧ v+2≤u+n ∧ v<n ∧ (s=true → v=u+2 ∨ u+n=v+2) ∧
      ¬(r=s ∧ u=0 ∧ v=a) ∧
      ∀ (x : Frame R) (w : List R), w.length=n → event x s (i+u) (i+v) w=event x s j (j+b) w := by sorry
end Entries
end
section
-- OrderedPairs
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
open Orbit Pivot
namespace OrderedPairs
variable {R : Type} [Field R]
theorem second (x : Frame R) (w : List R) (i a b : Nat) :
    event x false (i%w.length+a) (i%w.length+a+b) w=event x false (i+a) (i+a+b) w := by sorry
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem placed (x : Frame R) (n i a j b k : Nat) (len : a+j+b+k=n)
    (ha : 2≤a) (hb : 2≤b) (hk : 1≤k) :
    (l.length:Int)^2*number l n (Noncrossing.residuals x i a j b)≤3032*count l n := by sorry
noncomputable def inter (x : Frame R) (i a u v : Nat) (w : List R) :=
  event x false i (i+a) w && event x false (i+u) (i+v) w
theorem original (x : Frame R) (n i a u v : Nat) (hn : 7≤n) (hi : i<n)
    (ha : 2≤a) (ka : a+2≤n) (hu : 2≤v-u) (kv : v+2≤u+n) (hv : v<n) (ne : ¬(u=0 ∧ v=a)) :
    (l.length:Int)^2*number l n (inter x i a u v)≤3032*count l n := by sorry
end OrderedPairs
end
section
-- TwoEntries
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
open Orbit Entries
namespace TwoEntries
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem ordered (x : Frame R) (n : Nat) (hn : 7≤n) (r s : Bool) (i a j b : Nat)
    (p : valid n r i a) (q : valid n s j b) (ne : ¬(r=s ∧ i=j ∧ a=b)) (rs : s=true → r=true) :
    (l.length:Int)^2*number l n (joint x r s i a j b)≤3032*count l n := by sorry
theorem original (x : Frame R) (n : Nat) (hn : 7≤n) (r s : Bool) (i a j b : Nat)
    (p : valid n r i a) (q : valid n s j b) (ne : ¬(r=s ∧ i=j ∧ a=b)) :
    (l.length:Int)^2*number l n (joint x r s i a j b)≤3032*count l n := by sorry
end TwoEntries
end
