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
open Lean.Grind Cuts
open scoped Classical
namespace Strata
variable {X Y : Type}
def cart (l : List X) (r : List Y) :=
  l.flatMap (fun a => r.map (fun b => (a,b)))
end Strata
end
section
open Lean.Grind Cuts
open scoped Classical
namespace Frieze
def diagonal (n i j : Nat) : Prop :=
  i + 1 < j ∧ j < n ∧ j + 1 < n + i
end Frieze
end
section
open Lean.Grind Cuts
open scoped Classical
namespace Diagonals
def gaps : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => gaps n ++ (List.range (n-1)).map (fun i => (i,n))
def testList (n : Nat) :=
  gaps (n-1) ++ (List.range (n-3)).map (fun i => (i+1,n-1))
end Diagonals
end
section
open Lean.Grind Cuts
open scoped Classical
namespace Arcs
variable {R : Type} [CommRing R]
def middle (w : List R) (d : Nat × Nat) := (w.drop (d.1+1)).take (d.2-d.1-1)
noncomputable def flag (w : List R) (d : Nat × Nat) := decide (sign (K (middle w d)))
end Arcs
end
section
open Lean.Grind Cuts
open scoped Classical
namespace Entries
def valid (n : Nat) (r : Bool) (i a : Nat) :=
  i<n ∧ 2≤a ∧ a+2≤n ∧ (if r then a=2 else i+a<n)
end Entries
end
section
-- Span
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
namespace Span
abbrev D := Nat × Nat
abbrev Slot := Bool × Nat × Nat
def proper (n : Nat) (e : D) := Frieze.diagonal n e.1 e.2
def family (n : Nat) (S : List D) := S.Nodup ∧ ∀ e ∈ S, proper n e
def d (n i : Nat) : D := if i+3<n then (i,i+3) else (i+3-n,i)
def three (n : Nat) (e : D) := decide (e.2=e.1+3 ∨ e.1+n=e.2+3)
def start (e : D) := if e.2=e.1+3 then e.1 else e.2
def prev (n i : Nat) := if i=0 then n-1 else i-1
def next (n i : Nat) := if i+1<n then i+1 else 0
def pick (n : Nat) (S : List D) (i : Nat) := S.contains (d n i)
def listed (n : Nat) (S : List D) (i : Nat) := pick n S i || pick n S (prev n i)
def entering (n : Nat) (S : List D) (i : Nat) := pick n S i && !pick n S (prev n i)
def r (n : Nat) (S : List D) := ((List.range n).filter (entering n S)).length
def L (n : Nat) (S : List D) := 2*S.length+r n S
def returns (n : Nat) (S : List D) := (List.range n).filter (listed n S)
def cut (e : D) : Slot := (false,e.1,e.2-e.1)
def back (i : Nat) : Slot := (true,i,2)
def bank (n : Nat) (S : List D) := S.map cut ++ (returns n S).map back
def allowed (n : Nat) (t : Slot) := valid n t.1 t.2.1 t.2.2
theorem cycle (n i : Nat) (hi : i<n) : next n i<n ∧ prev n i<n ∧
    next n (prev n i)=i ∧ prev n (next n i)=i := by sorry
theorem forward (n i : Nat) (hn : 7≤n) (hi : i<n) :
    start (d n i)=i ∧ proper n (d n i) ∧ three n (d n i)=true := by sorry
theorem backward (n : Nat) (e : D) (p : proper n e) (s : three n e=true) :
    start e<n ∧ d n (start e)=e := by sorry
theorem unique (n : Nat) (hn : 7≤n) :
    ((List.range n).map (d n)).Nodup := by sorry
theorem triples (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    (S.filter (three n)).Perm (((List.range n).filter (pick n S)).map (d n)) := by sorry
end Span
end
section
-- Bank
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span
namespace Bank
theorem perm (n : Nat) : ((List.range n).map (prev n)).Perm (List.range n) := by sorry
theorem size (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    (returns n S).length=(S.filter (three n)).length+r n S ∧
    r n S≤(S.filter (three n)).length ∧ (bank n S).length≤3*S.length := by sorry
theorem proper_cut (n : Nat) (e : D) (h : proper n e) : allowed n (Span.cut e) := by sorry
theorem original (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    (bank n S).Nodup ∧ ∀ t ∈ bank n S, allowed n t := by sorry
end Bank
end
section
-- Reading
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span
namespace Reading
variable {R : Type} [Field R]
noncomputable def sees (x : Frame R) (t : Slot) (w : List R) :=
  event x t.1 t.2.1 (t.2.1+t.2.2) w
noncomputable def ordinary (x : Frame R) (e : D) := link x false e.1 e.2
theorem direct (x : Frame R) (n : Nat) (e : D) (p : proper n e) :
    sees x (Span.cut e)=event x false e.1 e.2 := by sorry
theorem other (x : Frame R) (n : Nat) (e : D) (p : proper n e) (s : three n e=false)
    (w : List R) (len : w.length=n) :
    sees x (Span.cut e) w=ordinary x e w := by sorry
theorem oriented (x : Frame R) (n i : Nat) (hn : 7≤n) (hi : i<n)
    (w : List R) (len : w.length=n) :
    sees x (Span.cut (d n i)) w=event x false i (i+3) w ∧
    ordinary x (d n i) w=link x false i (i+3) w := by sorry
theorem following (x : Frame R) (n i : Nat) (hi : i<n) (w : List R) (len : w.length=n) :
    ret x (next n i) w=ret x (i+1) w := by sorry
theorem triple (x : Frame R) (n i : Nat) (hn : 7≤n) (hi : i<n)
    (w : List R) (len : w.length=n) (sw : solution w) :
    ordinary x (d n i) w=true ↔ sees x (Span.cut (d n i)) w=true ∨
      ret x i w=true ∨ ret x (next n i) w=true := by sorry
end Reading
end
section
-- Replace
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading
namespace Replace
variable {R : Type} [Field R]
theorem from_word (x : Frame R) (e : D) (w : List R) (p : proper w.length e) :
    ordinary x e w=Arcs.flag w e := by sorry
theorem residual (n : Nat) (S : List D) (e : D) (m : e ∈ S) :
    Span.cut e ∈ bank n S := by sorry
theorem put (n : Nat) (S : List D) (i : Nat) (hi : i<n) (h : listed n S i=true) :
    back i ∈ bank n S := by sorry
theorem original (x : Frame R) (n : Nat) (hn : 7≤n) (S : List D) (f : family n S)
    (w : List R) (len : w.length=n) (sw : solution w) :
    (bank n S).any (fun t => sees x t w)=S.any (Arcs.flag w) := by sorry
end Replace
end
section
-- SlotRate
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading
namespace SlotRate
def weight (n : Nat) (t : Slot) : Int :=
  if t.1=true ∨ t.2.2=3 ∨ t.2.2+3=n then 1 else 2
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
theorem congruent (n : Nat) (f g : List R → Bool)
    (e : ∀ w, w.length=n → solution w → f w=g w) :
    number l n f=number l n g := by sorry
include nd full odd hp
theorem short (x : Frame R) (n i j : Nat) (hn : 7≤n)
    (h : Frieze.diagonal n i j) (s : j=i+3 ∨ i+n=j+3) :
    Sizes.near ((l.length:Int)*((l.length:Int)*number l n (event x false i j)-count l n))
      (176*count l n) := by sorry
theorem original (x : Frame R) (n : Nat) (hn : 7≤n) (t : Slot) (p : allowed n t) :
    let T := count l n
    let q : Int := l.length
    let v := number l n (sees x t)
    q*v≤32*T ∧ Sizes.near (q*(q*v-weight n t*T)) (176*T) := by sorry
end SlotRate
end
section
-- Intensity
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading SlotRate
namespace Intensity
theorem cuts (n : Nat) (S : List D) (f : ∀ e ∈ S, proper n e) :
    total (S.map Span.cut) (weight n)=2*(S.length:Int)-((S.filter (three n)).length:Int) := by sorry
theorem backs (n : Nat) (J : List Nat) : total (J.map back) (weight n)=(J.length:Int) := by sorry
theorem total_weight (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    total (bank n S) (weight n)=L n S := by sorry
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem sum (x : Frame R) (n : Nat) (hn : 7≤n) (J : List Slot)
    (p : ∀ t ∈ J, allowed n t) :
    let T := count l n
    let q : Int := l.length
    Sizes.near (q*(q*total J (fun t => number l n (sees x t))-total J (weight n)*T))
      (176*(J.length:Int)*T) := by sorry
theorem original (x : Frame R) (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    let T := count l n
    let q : Int := l.length
    Sizes.near (q*(q*total (bank n S) (fun t => number l n (sees x t))-(L n S:Int)*T))
      (528*(S.length:Int)*T) := by sorry
end Intensity
end
section
-- Layout
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span
namespace Layout
theorem full (n : Nat) (hn : 7≤n) :
    family n (Diagonals.testList n) ∧ r n (Diagonals.testList n)=0 ∧
    L n (Diagonals.testList n)=n*(n-3) := by sorry
theorem two (n i j : Nat) (hn : 7≤n) (hi : i<n) (hj : j<n) (ne : i≠j) :
    family n [d n i,d n j] ∧
    L n [d n i,d n j]=(if prev n i=j ∨ prev n j=i then 5 else 6) := by sorry
end Layout
end
section
-- Windows
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span
namespace Windows
def points (n : Nat) (S : List D) :=
  (List.range n).filter (fun i => S.any (fun e => decide (i=e.1 ∨ i=e.2)))
def m (n : Nat) (S : List D) := (points n S).length
def long (n : Nat) (t : Slot) := decide (t.1=false ∧ 10≤t.2.2 ∧ t.2.2+10≤n)
def close (n i j : Nat) : Prop :=
  (i≤j+4 ∧ j≤i+4) ∨ i+n≤j+4 ∨ j+n≤i+4
noncomputable def near (n : Nat) (t u : Slot) := decide (
  close n t.2.1 u.2.1 ∨ close n t.2.1 (u.2.1+u.2.2) ∨
  close n (t.2.1+t.2.2) u.2.1 ∨ close n (t.2.1+t.2.2) (u.2.1+u.2.2))
theorem pair (n : Nat) (S : List D) (f : family n S) (e : D) (h : e ∈ S) :
    e.1 ∈ points n S ∧ e.2 ∈ points n S := by sorry
theorem nonempty (n : Nat) (S : List D) (f : family n S) (h : S≠[]) : 1≤m n S := by sorry
theorem cart {A B : Type} (X : List A) (Y : List B) :
    (Strata.cart X Y).length=X.length*Y.length := by sorry
def around (n i : Nat) := ((List.range 9).map (fun t => (i+(n-4)+t)%n))
def window (n : Nat) (t : Slot) := around n t.2.1 ++ around n (t.2.1+t.2.2)
theorem member (n i j : Nat) (hn : 7≤n) (hi : i<n) (hj : j<n) (h : close n i j) :
    j ∈ around n i := by sorry
theorem endpoints (n : Nat) (S : List D) (f : family n S) (t : Slot) (h : t ∈ bank n S)
    (g : long n t=true) :
    t.2.1 ∈ points n S ∧ t.2.1+t.2.2 ∈ points n S ∧ t.2.1+t.2.2<n := by sorry
end Windows
end
section
-- Omitted
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Windows
namespace Omitted
noncomputable def touching (n : Nat) (t : Slot) (S : List D) :=
  (bank n S).filter (fun u => long n u && Windows.near n t u)
theorem original (n : Nat) (hn : 7≤n) (S : List D) (f : family n S)
    (t : Slot) (ht : t ∈ bank n S) (lt : long n t=true) :
    (touching n t S).length ≤ 36*m n S := by sorry
def code (n : Nat) (z : Nat × Nat) : Slot :=
  if z.2<10 then (false,z.1,z.2) else if z.2<20 then (false,z.1,n-(z.2-10))
  else if z.2=20 then back z.1 else back (next n z.1)
theorem origin (n : Nat) (S : List D) (f : family n S) (i : Nat) (h : pick n S i=true) :
    i ∈ points n S := by sorry
theorem short (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    ((bank n S).filter (fun t => !long n t)).length ≤ 22*m n S := by sorry
end Omitted
end
section
-- Exclude
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
namespace Exclude
variable {R : Type} [Field R]
noncomputable def noneOf (x : Frame R) (J : List Slot) (w : List R) :=
  !(J.any (fun t => sees x t w))
noncomputable def avoid (S : List D) (w : List R) := !S.any (Arcs.flag w)
noncomputable def both (x : Frame R) (t : Slot) (J : List Slot) (w : List R) :=
  sees x t w && noneOf x J w
theorem permute (x : Frame R) (J K : List Slot) (p : J.Perm K) :
    noneOf x J=noneOf x K := by sorry
variable (l : List R) (n : Nat)
theorem step (x : Frame R) (t : Slot) (J : List Slot) :
    number l n (noneOf x (t::J))=number l n (noneOf x J)-number l n (both x t J) := by sorry
theorem sizes (nd : l.Nodup) (full : ∀ t, t ∈ l) (f : List R → Bool) :
    0≤number l n f ∧ number l n f≤count l n := by sorry
theorem empty (nd : l.Nodup) (full : ∀ t, t ∈ l) (x : Frame R) :
    number l n (noneOf x [])=count l n := by sorry
theorem word (x : Frame R) (hn : 7≤n) (S : List D) (f : family n S) (J : List Slot)
    (p : J.Perm (bank n S)) : number l n (noneOf x J)=number l n (avoid S) := by sorry
noncomputable def diff (x : Frame R) (t : Slot) (J : List Slot) :=
  (l.length:Int)^2*(count l n*number l n (both x t J)-number l n (sees x t)*number l n (noneOf x J))
theorem base (nd : l.Nodup) (full : ∀ t, t ∈ l) (x : Frame R) (t : Slot) :
    diff l n x t []=0 := by sorry
theorem narrow (e f E F : Int) (h : Sizes.near e E) (k : Sizes.near f F) :
    Sizes.near (e+f) (E+F) := by sorry
end Exclude
end
section
-- Change
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Exclude
namespace Change
variable {R : Type} [Field R] (l : List R) (n : Nat)
theorem algebra (p T a b c : Int) (ht : 0≤T) (hp : 0≤p) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (ea : p*a≤32*T) (eb : p*b≤32*T) (ec : p^2*c≤3032*T) :
    Sizes.near (p^2*(a*b-T*c)) (4056*T^2) := by sorry
theorem split (x : Frame R) (t u : Slot) (J : List Slot) :
    number l n (both x t (u::J))+number l n (fun w => sees x t w && both x u J w)=
      number l n (both x t J) := by sorry
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
    (hn : 7≤n)
include nd full odd hp hn
theorem one (x : Frame R) (t u : Slot) (J : List Slot) (at' : allowed n t)
    (au : allowed n u) (ne : t≠u) :
    Sizes.near (diff l n x t (u::J)-diff l n x t J) (4056*(count l n)^2) := by sorry
theorem many (x : Frame R) (t : Slot) (U K : List Slot) (a : allowed n t)
    (h : ∀ u ∈ U, allowed n u ∧ t≠u) :
    Sizes.near (diff l n x t (U++K)-diff l n x t K) (4056*(U.length:Int)*(count l n)^2) := by sorry
end Change
end
section
-- Expense
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Exclude
namespace Expense
def price (n : Nat) (S : List D) (C : Int) (t : Slot) :=
  if long n t then C+146016*(m n S:Int) else 12168*(S.length:Int)
def sorted (n : Nat) (J : List Slot) :=
  J.Pairwise (fun t u => long n t=true → long n u=true)
variable {R : Type} [Field R] (l : List R) (n : Nat) (x : Frame R)
def distant (C : Int) :=
  ∀ t J, allowed n t → long n t=true →
    (∀ u ∈ J, allowed n u ∧ long n u=true ∧ Windows.near n t u=false) →
    Sizes.near (diff l n x t J) (C*(count l n)^2)
theorem reindex (t : Slot) (K J : List Slot) (p : K.Perm J) :
    diff l n x t K=diff l n x t J := by sorry
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
    (hn : 7≤n) (S : List D) (f : family n S)
include nd full odd hp hn f
theorem short (t : Slot) (J : List Slot) (sub : t::J ⊆ bank n S) (ndj : (t::J).Nodup) :
    Sizes.near (diff l n x t J) (12168*(S.length:Int)*(count l n)^2) := by sorry
theorem estimate (t : Slot) (J : List Slot) (sub : t::J ⊆ bank n S) (ndj : (t::J).Nodup)
    (ord : long n t=true → ∀ u ∈ J, long n u=true)
    (C : Int) (far : distant l n x C) :
    Sizes.near (diff l n x t J) (price n S C t*(count l n)^2) := by sorry
end Expense
end
section
-- Charges
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Expense
namespace Charges
def schedule (n : Nat) (S : List D) :=
  (bank n S).filter (fun t => !long n t) ++ (bank n S).filter (long n)
theorem permutation (n : Nat) (S : List D) : (schedule n S).Perm (bank n S) := by sorry
theorem order (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    sorted n (schedule n S) := by sorry
theorem formula (n : Nat) (S : List D) (C : Int) (J : List Slot) :
    total J (price n S C)=(C+146016*(m n S:Int))*
      ((J.filter (long n)).length:Int)+12168*(S.length:Int)*((J.filter (fun t => !long n t)).length:Int) := by sorry
theorem cap (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) (C : Int) (hC : 0≤C) :
    total (schedule n S) (price n S C) ≤ (3*C+705744)*(m n S:Int)*(S.length:Int) := by sorry
end Charges
end
section
-- Telescope
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Expense Exclude Charges
namespace Telescope
theorem plus {a b e k q r : Int} (h : Sizes.near a e) (g : Sizes.near b k)
    (u : 0≤q) (v : 0≤r) :
    Sizes.near (q*a+r*b) (q*e+r*k) := by sorry
theorem loosen {a e k : Int} (h : Sizes.near a e) (g : e≤k) : Sizes.near a k := by sorry
variable {R : Type} [Field R] (l : List R) (n : Nat) (x : Frame R)
noncomputable def product (J : List Slot) :=
  (J.map (fun t => count l n-number l n (sees x t))).prod
noncomputable def error (J : List Slot) :=
  (l.length:Int)^2*(count l n*product l n x J-(count l n)^J.length*number l n (noneOf x J))
theorem identity (t : Slot) (J : List Slot) :
    error l n x (t::J)=(count l n-number l n (sees x t))*error l n x J+
      (count l n)^J.length*diff l n x t J := by sorry
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
    (hn : 7≤n) (S : List D) (f : family n S) (C : Int) (hC : 0≤C) (far : distant l n x C)
include nd full odd hp hn f far
theorem induction_bound (J : List Slot) (h : J ⊆ bank n S) (d : J.Nodup) (o : sorted n J) :
    Sizes.near (error l n x J) (total J (price n S C)*(count l n)^(J.length+1)) := by sorry
include hC
theorem of_distant :
    let J := schedule n S
    let T := count l n
    Sizes.near ((l.length:Int)^2*(T*product l n x J-T^J.length*number l n (avoid S)))
      ((3*C+705744)*(m n S:Int)*(S.length:Int)*T^(J.length+1)) := by sorry
end Telescope
end
