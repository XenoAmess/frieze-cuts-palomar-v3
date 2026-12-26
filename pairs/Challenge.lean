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
theorem combine (x : Frame R) (a b : Nat) (f : Frame R → Int) :
    stepSum l x (a+b) f=stepSum l x a (fun z => stepSum l z b f) := by sorry
theorem closing (x y : Frame R) (a b : Nat) :
    stepSum l x a (fun z => paths l z (mat y) b)=paths l x (mat y) (a+b) := by sorry
theorem extract (x : Frame R) (i : Nat) (c : Int) (f : Frame R → Int) :
    stepSum l x i (fun z => c*f z)=c*stepSum l x i f := by sorry
theorem zero (x : Frame R) (f : Frame R → Int) : stepSum l x 0 f=f x := by sorry
theorem one (x : Frame R) (f : Frame R → Int) : stepSum l x 1 f=total (nb l x) f := by sorry
noncomputable def gate (ret : Bool) (x z : Frame R) :=
  if ret then z==x else edge x z
def width (ret : Bool) : Nat := if ret then 0 else 1
noncomputable def factor (ret : Bool) (a : Nat) : Int :=
  if ret then l.length else count l (a+1)
noncomputable def restricted (x : Frame R) (a : Nat) (ret : Bool) (f : Frame R → Int) :=
  stepSum l x a (fun z => hit (gate ret x z)*f z)
def stable (f : Frame R → Int) := ∀ x y, same x.x y.x → f x=f y
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem stable_tail (y : Frame R) (k : Nat) (hk : 1≤k) :
    stable (fun z => paths l z (mat y) k) := by sorry
omit odd in
theorem through (x y : Frame R) (k : Nat) (f : Frame R → Int) (hf : stable f) :
    stepSum l x (k+1) (fun z => hit (z==y)*f z)=Mixing.walks (nb l) edge y k x*f y := by sorry
theorem remove_arc (x : Frame R) (k : Nat) (f : Frame R → Int) (hf : stable f) :
    restricted l x (k+1) false f=count l (k+2)*stepSum l x 1 f := by sorry
theorem collapse (x : Frame R) (a : Nat) (ret : Bool) (f : Frame R → Int) (hf : stable f)
    (ha : 2≤a) (hret : ret=true → a=2) :
    restricted l x a ret f=factor l ret a*stepSum l x (width ret) f := by sorry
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
theorem unfold_pair (x : Frame R) (r s : Bool) (a j b : Nat) (u v z w : List R)
    (hu : u.length=a) (hv : v.length=j) (hz : z.length=b) :
    front x r s a j b (u++(v++(z++w))) =
      hit (gate r x (run x u)) * hit (gate s (run (run x u) v) (run (run (run x u) v) z)) := by sorry
theorem raw (x : Frame R) (r s : Bool) (a j b k : Nat) :
    weigh l (a+j+b+k) (front x r s a j b) =
      restricted l x a r (fun y => stepSum l y j (fun z =>
        restricted l z b s (fun v => paths l v (mat x) k))) := by sorry
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem count_pair (x : Frame R) (r s : Bool) (a j b k : Nat)
    (ha : 2≤a) (hb : 2≤b) (hk : 1≤k) (ar : r=true → a=2) (bs : s=true → b=2) :
    weigh l (a+j+b+k) (front x r s a j b) =
      factor l r a*(factor l s b*count l (width r+(j+(width s+k)))) := by sorry
end Gluing
end
section
-- PairCounts
open Lean.Grind Cuts Farey Sieve Totals Splice Around ArcCounts Sample Segment Gluing
namespace PairCounts
variable {R : Type} [Field R]
theorem along (r : Bool) (x y : Frame R) (w : List R) :
    gate r x (run x w)=gate r y (run y w) := by sorry
theorem endpoints (r : Bool) (x y : Frame R) (w : List R) (a b : Nat) :
    gate r (run x (w.take a)) (run x (w.take (a+b))) =
      gate r (run y (w.take a)) (run y (w.take (a+b))) := by sorry
theorem rebase (x : Frame R) (r s : Bool) (a j b i : Nat) (w : List R)
    (hi : i<w.length) (h : a+j+b≤w.length) :
    hit (pair x r s a j b i w)=front x r s a j b (shift w i) := by sorry
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem exact_count (x : Frame R) (r s : Bool) (i a j b k : Nat)
    (hi : i<a+j+b+k) (ha : 2≤a) (hb : 2≤b) (hk : 1≤k)
    (ar : r=true → a=2) (bs : s=true → b=2) :
    number l (a+j+b+k) (pair x r s a j b i) =
      factor l r a*(factor l s b*count l (width r+(j+(width s+k)))) := by sorry
theorem three_faces (x : Frame R) (i a j b k : Nat)
    (hi : i<a+j+b+k) (ha : 2≤a) (hb : 2≤b) (hk : 1≤k) :
    number l (a+j+b+k) (fun w => E x i a w && E x (i+(a+j)) b w) =
      count l (a+1)*(count l (b+1)*count l (j+k+2)) := by sorry
theorem one_return (x : Frame R) (i j b k : Nat)
    (hi : i<2+j+b+k) (hb : 2≤b) (hk : 1≤k) :
    number l (2+j+b+k) (fun w => Y x i w && E x (i+(2+j)) b w) =
      (l.length:Int)*(count l (b+1)*count l (j+k+1)) := by sorry
theorem two_returns (x : Frame R) (i j k : Nat)
    (hi : i<2+j+2+k) (hk : 1≤k) :
    number l (2+j+2+k) (fun w => Y x i w && Y x (i+(2+j)) w) =
      (l.length:Int)*((l.length:Int)*count l (j+k)) := by sorry
end PairCounts
end
section
-- Separated
open Lean.Grind Cuts Farey Sieve Totals Splice Around Sample Segment Gluing
namespace Separated
theorem product {p A B C : Int} {a b c : Nat}
    (ea : 0<A ∧ A≤4*p^a) (eb : 0<B ∧ B≤4*p^b) (ec : 0<C ∧ C≤4*p^c) :
    A*(B*C)≤64*p^(a+(b+c)) := by sorry
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem factor_size (x : Frame R) (a : Nat) (r : Bool) (ha : 2≤a) (h : r=true → a=2) :
    0<factor l r a ∧ factor l r a≤4*(l.length:Int)^(a-width r-1) := by sorry
theorem bound (x : Frame R) (r s : Bool) (i a j b k : Nat)
    (hi : i<a+j+b+k) (ha : 2≤a) (hb : 2≤b) (hk : 1≤k)
    (ar : r=true → a=2) (bs : s=true → b=2)
    (gap : 3≤width r+(j+(width s+k))) :
    (l.length:Int)^2*number l (a+j+b+k) (pair x r s a j b i)≤128*count l (a+j+b+k) := by sorry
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
theorem unfold_pair (x : Frame R) (r s : Bool) (a j b : Nat) (u v z w : List R)
    (hu : u.length=a) (hv : v.length=j) (hz : z.length=b) :
    front x r s a j b (u++(v++(z++w))) =
      hit (gate r x (run (run x u) v)) * hit (gate s (run x u) (run (run (run x u) v) z)) := by sorry
theorem raw (x : Frame R) (r s : Bool) (a j b k : Nat) :
    weigh l (a+j+b+k) (front x r s a j b) =
      stepSum l x a (fun y => stepSum l y j (fun z =>
        hit (gate r x z) * stepSum l z b (fun v => hit (gate s y v)*paths l v (mat x) k))) := by sorry
theorem rebase (x : Frame R) (r s : Bool) (a j b i : Nat) (w : List R)
    (hi : i<w.length) (h : a+j+b≤w.length) :
    hit (events x r s a j b i w)=front x r s a j b (shift w i) := by sorry
theorem read (x : Frame R) (r s : Bool) (a j b k i : Nat) (hi : i<a+j+b+k) :
    number l (a+j+b+k) (events x r s a j b i) =
      stepSum l x a (fun y => stepSum l y j (fun z =>
        hit (gate r x z) * stepSum l z b (fun v => hit (gate s y v)*paths l v (mat x) k))) := by sorry
end Crossing
end
section
-- Transport
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment
open scoped Classical
namespace Transport
variable {R : Type} [Field R]
theorem symm (x y : Frame R) : (x==y)=(y==x) := by sorry
theorem swapped (x y : Frame R) : edge x y=edge y x := by sorry
theorem respect (r : Bool) (x y z : Frame R) (h : same y.x z.x) :
    gate r x y=gate r x z := by sorry
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
include nd full
theorem move (x y : Frame R) (h : same x.x y.x) (f : Frame R → Int) (hf : stable f) :
    total (nb l x) f = total (nb l y) (fun v =>
      total (nb l x) (fun u => hit (u==v)*f v)) := by sorry
theorem stable_one (f : Frame R → Int) (hf : stable f) :
    stable (fun x => total (nb l x) f) := by sorry
theorem stable_steps (a : Nat) (f : Frame R → Int) (hf : stable f) :
    stable (fun x => stepSum l x a f) := by sorry
end Transport
end
section
-- Insertion
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
open scoped Classical
namespace Insertion
variable {R : Type} [Field R] (l : List R)
theorem exchange (x : Frame R) (a : Nat) (L : List (Frame R)) (f : Frame R → Frame R → Int)
    (g : Frame R → Int) :
    total L (fun y => stepSum l x a (fun v => f y v * g v)) =
    stepSum l x a (fun v => total L (fun y => f y v)*g v) := by sorry
noncomputable def choices (r : Bool) (x z : Frame R) :=
  total (nb l x) (fun y => hit (gate r y z))
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem formula (s : Bool) (x : Frame R) (i a k : Nat) (hi : i<2+a+k) (hk : 1≤k) :
    number l (2+a+k) (Crossing.events x true s 1 1 a i) =
      stepSum l x a (fun v => choices l s x v*paths l v (mat x) k) := by sorry
theorem exact_choice (x z : Frame R) :
    choices l true x z=hit (edge x z) ∧
    choices l false x z=(l.length:Int)*hit (z==x)+2*(1-hit (line x z)) := by sorry
theorem overlap (x : Frame R) (i k : Nat) (hi : i<2+1+k) (hk : 1≤k) :
    number l (2+1+k) (fun w => Y x i w && Y x (i+1) w)=count l (1+k) := by sorry
end Insertion
end
section
-- Collision
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
open scoped Classical
namespace Collision
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
omit odd in
theorem first (x : Frame R) : count l 1=0 := by sorry
theorem second (x : Frame R) : count l 2=1 := by sorry
theorem loops (x : Frame R) (a : Nat) :
    Mixing.walks (nb l) edge x a x=(l.length:Int)*count l (a+1) := by sorry
theorem diagonal (x : Frame R) (a b : Nat) (ha : 1≤a) (hb : 1≤b) :
    stepSum l x a (fun z => hit (z==x)*paths l z (mat x) b)=
    (l.length:Int)*count l a*count l b := by sorry
theorem coincidence (x : Frame R) (i a b : Nat) (hi : i<a+b) (ha : 1≤a) (hb : 1≤b) :
    number l (a+b) (Gluing.check x true a i)=
    (l.length:Int)*count l a*count l b := by sorry
end Collision
end
section
-- Rare
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
namespace Rare
theorem powers {p : Int} (hp : 1≤p) {a b : Nat} (h : a≤b) : p^a≤p^b := by sorry
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem sizes (x : Frame R) (a : Nat) (ha : 2≤a) :
    0<count l a ∧ count l a≤4*(l.length:Int)^(a-3) := by sorry
theorem cost (x : Frame R) (a b : Nat) (ha : 1≤a) (hb : 1≤b) (h : 5≤a+b) :
    (l.length:Int)*((l.length:Int)*count l a*count l b) ≤ 32*count l (a+b) := by sorry
theorem agreement (x : Frame R) (i a b : Nat) (hi : i<a+b) (ha : 1≤a) (hb : 1≤b) (h : 5≤a+b) :
    (l.length:Int)*number l (a+b) (Gluing.check x true a i)≤32*count l (a+b) := by sorry
end Rare
end
section
-- Incident
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Insertion
namespace Incident
theorem compare {A : Type} (L : List A) (f g : A → Int) (h : ∀ x, f x≤g x) :
    total L f≤total L g := by sorry
variable {R : Type} [Field R] (l : List R)
theorem path_pos (x y : Frame R) (k : Nat) : 0≤paths l y (mat x) k := by sorry
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem choices_bound (s : Bool) (x v : Frame R) :
    choices l s x v≤(l.length:Int)*hit (v==x)+2 := by sorry
theorem unscaled (s : Bool) (x : Frame R) (i a k : Nat)
    (hi : i<2+a+k) (ha : 1≤a) (hk : 1≤k) :
    number l (2+a+k) (Crossing.events x true s 1 1 a i) ≤
    (l.length:Int)*((l.length:Int)*count l a*count l k)+2*count l (a+k) := by sorry
variable (hp : 3≤(l.length:Int))
include hp
theorem loss (x : Frame R) (m : Nat) (h : 5≤m) :
    (l.length:Int)^2*count l m≤8*count l (2+m) := by sorry
theorem conditional (s : Bool) (x : Frame R) (i a k : Nat)
    (hi : i<2+a+k) (ha : 1≤a) (hk : 1≤k) (h : 5≤a+k) :
    number l (2+a+k) (Crossing.events x true s 1 1 a i) ≤ 34*count l (a+k) := by sorry
theorem bound (s : Bool) (x : Frame R) (i a k : Nat)
    (hi : i<2+a+k) (ha : 1≤a) (hk : 1≤k) (h : 5≤a+k) :
    (l.length:Int)^2*number l (2+a+k) (Crossing.events x true s 1 1 a i) ≤
      272*count l (2+a+k) := by sorry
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
theorem forget (x : Frame R) (s : Bool) (u v : Nat) (w : List R)
    (h : event x s u v w=true) : link x s u v w=true := by sorry
theorem exchange (x : Frame R) (s : Bool) (u v : Nat) (w : List R) :
    link x s u v w=link x s v u w := by sorry
theorem turn_eq (x : Frame R) (w : List R) (i : Nat) :
    vertex x w (i+w.length)=vertex x w i := by sorry
theorem entire (x : Frame R) (w : List R) (sw : solution w) (i : Nat) (hi : i<2*w.length) :
    same (visit x w i).x (vertex x w i).x := by sorry
theorem gate_change (x y u v : Frame R) (r : Bool) (a : same x.x y.x) (b : same u.x v.x) :
    gate r x u=gate r y v := by sorry
theorem read (x : Frame R) (r : Bool) (u d : Nat) (w : List R) (sw : solution w)
    (h : u+d<2*w.length) :
    Gluing.check x r d u w=link x r u (u+d) w := by sorry
theorem read_pair (x : Frame R) (r s : Bool) (a j b i : Nat) (w : List R) (sw : solution w)
    (h : i+(a+j)+b<2*w.length) :
    Gluing.pair x r s a j b i w =
      (link x r i (i+a) w && link x s (i+(a+j)) (i+(a+j)+b) w) := by sorry
theorem read_cross (x : Frame R) (r s : Bool) (a j b i : Nat) (w : List R) (sw : solution w)
    (h : i+a+(j+b)<2*w.length) :
    Crossing.events x r s a j b i w =
      (link x r i (i+(a+j)) w && link x s (i+a) (i+a+(j+b)) w) := by sorry
theorem bound_by (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (n : Nat) (f g : List R → Bool)
    (h : ∀ w, w.length=n → solution w → f w=true → g w=true) :
    number l n f ≤ number l n g := by sorry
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
theorem exclusions (x : Frame R) (w : List R) (i u v : Nat)
    (h : both x i u v false w=true) :
    ¬(u=0 ∧ v=2) ∧ ¬(u=0 ∧ v=3) ∧ ¬(u=2 ∧ v+1=w.length) := by sorry
theorem options (x : Frame R) (w : List R) (s : Bool) (i u v n : Nat) (hn : 7≤n)
    (valid : proper s n u v) (len : w.length=n) (h : both x i u v s w=true) :
    (u=0 → 4≤v) ∧ (2≤u → 3≤width true+(u-2+(width s+(n-v)))) := by sorry
theorem period_link (x : Frame R) (s : Bool) (w : List R) (i a n : Nat) (len : w.length=n) :
    link x s (i%n) (i%n+a) w=link x s i (i+a) w := by sorry
theorem none (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (n : Nat) (f : List R → Bool) (h : ∀ w, w.length=n → f w=true → False) :
    number l n f=0 := by sorry
end Offsets
end
section
-- ReturnPairs
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Offsets
namespace ReturnPairs
variable {R : Type} [Field R]
theorem left (x : Frame R) (s : Bool) (w : List R) (i v n : Nat) (len : w.length=n)
    (sw : solution w) (hn : 7≤n) (hv : 4≤v) (lt : v<n)
    (h : both x i 0 v s w=true) :
    Gluing.pair x s true (n-v) 0 2 ((i+v)%n) w=true := by sorry
theorem middle (x : Frame R) (s : Bool) (w : List R) (i v n : Nat) (len : w.length=n)
    (sw : solution w) (hi : i<n) (hv : 3≤v) (lt : v<n)
    (h : both x i 1 v s w=true) :
    Crossing.events x true s 1 1 (v-2) i w=true := by sorry
theorem right (x : Frame R) (s : Bool) (w : List R) (i u v n : Nat) (len : w.length=n)
    (sw : solution w) (hi : i<n) (hu : 2≤u) (hv : u<v) (lt : v<n)
    (h : both x i u v s w=true) :
    Gluing.pair x true s 2 (u-2) (v-u) i w=true := by sorry
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem original (x : Frame R) (s : Bool) (i u v n : Nat)
    (hn : 7≤n) (hi : i<n) (valid : proper s n u v) :
    (l.length:Int)^2*number l n (both x i u v s)≤272*count l n := by sorry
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
include nd full odd hp
theorem original (x : Frame R) (i a j b k : Nat) (hi : i<a+j+b+k)
    (ha : 2≤a) (hb : 2≤b) (hk : 1≤k) :
    let n := a+j+b+k
    (a+1)+(b+1)+(j+k+2)=n+4 ∧
    number l n (fun w => E x i a w && E x (i+(a+j)) b w) =
      count l (a+1)*(count l (b+1)*count l (j+k+2)) ∧
    (l.length:Int)^2*number l n (residuals x i a j b)≤128*count l n := by sorry
theorem conditional (x : Frame R) (s : Bool) (i u v n : Nat)
    (hn : 7≤n) (hi : i<n) (valid : proper s n u v) :
    0<number l n (Y x i) ∧
    (l.length:Int)*number l n (both x i u v s) ≤ 2176*number l n (Y x i) := by sorry
end Noncrossing
end
section
-- Correction
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit
open scoped Classical
namespace Correction
variable {R : Type} [Field R]
theorem force (x : Frame R) (w : List R) (sw : solution w) (hn : 7≤w.length)
    (i : Nat) (hi : i<w.length) (h : ret x i w=true ∨ ret x (i+1) w=true) :
    E x i 3 w=true := by sorry
theorem difference (x : Frame R) (w : List R) (sw : solution w) (hn : 7≤w.length)
    (i : Nat) (hi : i<w.length) :
    hit (event x false i (i+3) w) =
      hit (E x i 3 w)-hit (Y x i w)-hit (Y x (i+1) w)+hit (Y x i w && Y x (i+1) w) := by sorry
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem exact (x : Frame R) (n i : Nat) (hn : 7≤n) (hi : i<n) :
    number l n (event x false i (i+3)) =
      number l n (E x i 3)-2*((l.length:Int)*count l (n-2))+count l (n-2) := by sorry
theorem original (hp : 3≤(l.length:Int)) (x : Frame R) (n i : Nat) (hn : 7≤n) (hi : i<n) :
    let p : Int := l.length
    let t := count l n
    let u := number l n (event x false i (i+3))
    Sizes.near (p*(p*u-t)) (176*t) := by sorry
end Correction
end
