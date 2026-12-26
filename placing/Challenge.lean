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
include h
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
-- Profiles
open Sieve Cuts
namespace Profiles
abbrev D := Bool × Nat × Nat
def tests (n : Nat) : List D :=
  [false,true].flatMap fun b =>
    (List.range (n+1)).flatMap fun k => (List.range (n+1)).map fun r => (b,k,r)
def profile (m : Nat) [NeZero m] (w : List Int) (d : D) : Bool :=
  let v := red m w
  let x := K ((turn v d.1 d.2.1).drop (v.length-d.2.2))
  decide (1 ≤ d.2.2 ∧ d.2.2+3 ≤ v.length ∧ (x = 1 ∨ x = -1))
end Profiles
end
section
-- Frieze
open Lean.Grind
open scoped Classical
namespace Frieze
def diagonal (n i j : Nat) : Prop :=
  i + 1 < j ∧ j < n ∧ j + 1 < n + i
end Frieze
end
section
-- Strata
open Lean.Grind Cuts
open scoped Classical
namespace Strata
open scoped Fin.IntCast
variable {X Y : Type}
def cart (l : List X) (r : List Y) :=
  l.flatMap (fun a => r.map (fun b => (a,b)))
def words (m : Nat) : Nat → List (List (Fin m))
  | 0 => [[]]
  | n+1 => (cart (List.finRange m) (words m n)).map (fun a => a.1::a.2)
noncomputable def solutions (m n : Nat) [NeZero m] :=
  (words m n).filter (fun w => decide (solution w))
variable {p : Nat} [NeZero p]
def integral (w : List (Fin p)) : List Int := w.map (fun a => (a.val : Int))
def splitWord (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  (red 2 (integral w),red p (integral w))
noncomputable def rr (w : List (Fin p)) := decide (reducible w)
noncomputable def oc (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  rr (splitWord p w).1 && rr (splitWord p w).2 && !rr w
end Strata
end
section
-- Binary
open Lean.Grind Cuts Strata
open scoped Classical
namespace Binary
abbrev B := Mat (Fin 2)
def I : B := scalar 1
def J : B := step 0
def K : B := step 1
def L : B := mul J K
def Q : B := mul K J
def W : B := mul K K
noncomputable def paths (n : Nat) (P : B) : Int :=
  ((words 2 n).filter (fun w => decide (mul (M w) P = I))).length
end Binary
end
section
-- Diagonals
open Strata Frieze Sieve
namespace Diagonals
def gaps : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => gaps n ++ (List.range (n-1)).map (fun i => (i,n))
def testList (n : Nat) :=
  gaps (n-1) ++ (List.range (n-3)).map (fun i => (i+1,n-1))
def checks (n : Nat) := (subsets (testList n)).erase []
end Diagonals
end
section
-- Delete
open Lean.Grind Cuts Farey Sieve
open scoped Classical
namespace Delete
variable {R : Type} [Field R]
def transversal (X : List (Frame R)) :=
  ∀ v : Frame R, total X (fun w => hit (v == w)) = 1
def invariant (f : Frame R → Int) := ∀ v w : Frame R, same v.x w.x → f v = f w
variable {M : Type}
end Delete
end
section
-- Mobius
open Sieve
open scoped Classical
namespace Mobius
variable {V A : Type}
abbrev Part (V : Type) := List (List V)
def attach (x : V) : Part V → List (Part V)
  | [] => []
  | b::r => ((x::b)::r)::(attach x r).map (b::·)
def partitions : List V → List (Part V)
  | [] => [[]]
  | x::s => (partitions s).flatMap fun p => ([x]::p)::attach x p
def fact : Nat → Int
  | 0 => 1
  | n+1 => (n+1 : Nat)*fact n
def weight (n : Nat) : Int := (-1 : Int)^(n-1)*fact (n-1)
def mu : Part V → Int
  | [] => 1
  | b::q => weight b.length*mu q
def mono (f : V → A) (b : List V) := ∀ x ∈ b, ∀ y ∈ b, f x=f y
def respects (f : V → A) (p : Part V) := ∀ b ∈ p, mono f b
noncomputable def score (f : V → A) (p : Part V) :=
  if respects f p then mu p else 0
noncomputable def matchesAt (f : V → A) (x : V) (b : List V) :=
  total b fun y => hit (decide (f y=f x))
noncomputable def block (f : V → A) (b : List V) :=
  if mono f b then weight b.length else 0
noncomputable def remove (x : V) (p : Part V) :=
  p.flatMap fun b => if x ∈ b then (if b.tail=[] then [] else [b.tail]) else [b]
def relation (p : Part V) (x y : V) := ∃ b ∈ p, x ∈ b ∧ y ∈ b
open Lean.Grind Farey Cuts
variable {R : Type} [Field R]
end Mobius
end
section
-- Arcs
open Cuts Lean.Grind Frieze Diagonals Sieve
open scoped Classical
namespace Arcs
variable {R : Type} [CommRing R]
def reflect (P : Mat R) : Mat R := ⟨P.a,-P.c,-P.b,P.d⟩
def inner (w : List R) :=
  ∃ a u b : List R, w=a++u++b ∧ 1≤a.length ∧ 1≤b.length ∧
      3≤a.length+b.length ∧ 1≤u.length ∧ sign (K u)
def middle (w : List R) (d : Nat × Nat) := (w.drop (d.1+1)).take (d.2-d.1-1)
noncomputable def flag (w : List R) (d : Nat × Nat) := decide (sign (K (middle w d)))
open Strata
open scoped Fin.IntCast
variable {p : Nat} [NeZero p]
end Arcs
end
section
-- Labelled
open Cuts Sieve Arcs Diagonals Strata
open scoped Classical
namespace Labelled
variable {p : Nat} [NeZero p]
noncomputable def allow (p : Nat) [NeZero p] (n : Nat) (s : List (Nat × Nat)) :=
  total (solutions p n) (fun w => hit (s.all (flag w)))
end Labelled
end
section
-- Anchors
open Lean.Grind Cuts Arcs Labelled Strata Sieve Frieze
open scoped Classical
namespace Anchors
variable {R : Type} [CommRing R]
def shift (w : List R) := w.drop 1 ++ w.take 1
def unshift (w : List R) := w.drop (w.length-1) ++ w.take (w.length-1)
def path (P : Mat R) : List R → List (R × R)
  | [] => []
  | x::t => top (nextFrame P x)::path (nextFrame P x) t
def route (P : Mat R) (w : List R) := path P (shift w)
def edgeAt (P : Mat R) (z : List (R × R)) (d : Nat × Nat) :=
  sign (cross (bot (lastFrame P (z.take d.1))) (top (lastFrame P (z.take (d.2-1)))))
variable {p : Nat} [NeZero p]
abbrev D := Nat × Nat
def admissible (n : Nat) (s : List D) := ∀ d ∈ s, diagonal n d.1 d.2
noncomputable def fixed (n : Nat) (s : List D) (P : Mat (Fin p)) : Int :=
  (((solutions p n).map (route P)).filter (fun z => s.all (fun d => decide (edgeAt P z d)))).length
noncomputable def hom (E : List (Mat (Fin p))) (n : Nat) (s : List D) :=
  total E (fixed n s)
end Anchors
end
section
-- Directed
open Lean.Grind Cuts Strata Sieve Farey Delete
open scoped Classical
namespace Directed
variable {R : Type} [Field R]
def basis (v : Frame R) (t : R) : Mat R :=
  ⟨(stepV v t).x.1,(stepV v t).x.2,v.x.1,v.x.2⟩
def table (l : List R) (X : List (Frame R)) :=
  (cart X l).map fun z => basis z.1 z.2
noncomputable def weight (v w : Frame R) (P : Mat R) :=
  hit (decide (same v.x (bot P))) * hit (decide (same (top P) w.x))
end Directed
end
section
-- Residues
open Lean.Grind Strata Cuts Sieve
open scoped Classical
namespace Residues
variable {p : Nat} [NeZero p]
def prime (p : Nat) := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d=1 ∨ d=p
theorem inverse_exists (hp : prime p) (a : Fin p) (h : a≠0) : ∃ b : Fin p, a*b=1 := by sorry
noncomputable def inv (hp : prime p) (a : Fin p) : Fin p :=
  if h : a=0 then 0 else Classical.choose (inverse_exists hp a h)
noncomputable def power (hp : prime p) (a : Fin p) : Int → Fin p
  | .ofNat n => a ^ n
  | .negSucc n => inv hp (a ^ (n+1))
def ordered (E : List (Mat (Fin p))) :=
  (∀ Q ∈ E, oriented Q) ∧ (∀ v w : Fin p × Fin p, v ≠ (0,0) → w ≠ (0,0) →
    total E (fun Q =>
      hit (decide (same v (bot Q))) * hit (decide (same (top Q) w))) =
      hit (decide (sign (cross v w)))) ∧
    2*(E.length : Int) = p*((p : Int)^2-1)
open Anchors Labelled Diagonals
end Residues
end
section
-- Roots
open Lean.Grind
namespace Roots
variable {R : Type} [Field R] [DecidableEq R]
open scoped Classical
noncomputable def chi (d : R) : Int :=
  if d = 0 then 0 else if ∃ y : R, y*y = d then 1 else -1
end Roots
end
section
-- Rim
open Lean.Grind Cuts
namespace Rim
variable {R : Type} [Field R]
abbrev Point (R : Type) := R × R × R
abbrev Param (R : Type) := R × Point R
def fits (x y z : R) : Prop :=
  (x*y=0 ∨ x*y=2) ∧
  ((x-1)*(1+z)=0 ∨ (x-1)*(1+z)= -2) ∧
  (z*(1-y)=0 ∨ z*(1-y)= -2)
def clean (x y z : R) := x≠0 ∧ x≠1 ∧ y≠0 ∧ y≠1 ∧ z≠0 ∧ z≠ -1
def branch (x : R) : Point R := (x,2*x⁻¹,(1+x)*(1-x)⁻¹)
def collapsed (R : Type) [Field R] : List (Point R) :=
  [(0,1,-1),(0,-1,-1),(0,1,1),(0,3,1),
   (1,0,0),(1,0,-2),(1,2,0),(1,2,2),
   (-1,0,0),(3,0,-2),(2,1,-1),(-2,-1,-1),(-1,-2,0),(2,1,-3)]
end Rim
end
section
-- Placements
open Lean.Grind Strata Rim
open scoped Classical
namespace Placements
variable {R : Type} [Field R] [DecidableEq R]
def roots (l : List R) := (l.filter (fun x => decide (x*x-x+2=0))).map branch
def doubled (l : List (Point R)) : List (Param R) :=
  l.map (fun a => (1,a)) ++ l.map (fun a => (-1,a))
end Placements
end
section
-- Prism
open Lean.Grind Cuts Rim
namespace Prism
variable {R : Type} [Field R]
abbrev Vec (R : Type) := R × R
abbrev Quad (R : Type) := Vec R × Vec R × Vec R × Vec R
def base (R : Type) [Field R] : Mat R := ⟨0,1,1,0⟩
def links (P : Mat R) (q : Quad R) : Prop :=
  let (a,b,c,d) := q
  sign (cross (bot P) a) ∧ sign (cross (top P) a) ∧
  sign (cross (bot P) b) ∧ sign (cross (top P) c) ∧
  sign (cross a d) ∧ sign (cross b c) ∧ sign (cross b d) ∧ sign (cross c d)
def apart (P : Mat R) (q : Quad R) : Prop :=
  let (a,b,c,d) := q
  ¬same c (bot P) ∧ ¬same d (bot P) ∧ ¬same b (top P) ∧
  ¬same d (top P) ∧ ¬same a b ∧ ¬same a c
def rel (q r : Quad R) :=
  same q.1 r.1 ∧ same q.2.1 r.2.1 ∧ same q.2.2.1 r.2.2.1 ∧ same q.2.2.2 r.2.2.2
def draw (r : Param R) : Quad R :=
  let (t,x,y,z) := r
  ((1,t),(t*x,1),(1,t*y),(t*z,1+z))
end Prism
end
section
-- Bases
open Lean.Grind Cuts Rim Prism Placements
namespace Bases
variable {R : Type} [Field R]
def plane (P : Mat R) (v : Vec R) : Vec R :=
  (P.c*v.1+P.a*v.2,P.d*v.1+P.b*v.2)
def coords (P : Mat R) (v : Vec R) : Vec R := (cross v (top P),cross (bot P) v)
def liftQ (f : Vec R → Vec R) (q : Quad R) : Quad R :=
  (f q.1,f q.2.1,f q.2.2.1,f q.2.2.2)
def represents (P : Mat R) (r : Param R) : Quad R := liftQ (plane P) (draw r)
def counts (P : Mat R) (n : Int) :=
  ∃ l : List (Param R), l.Nodup ∧ (l.length:Int)=n ∧
    (∀ q, links P q ∧ apart P q ↔ ∃ r ∈ l, rel q (represents P r)) ∧
    ∀ a ∈ l, ∀ b ∈ l, rel (represents P a) (represents P b) → a=b
end Bases
end
section
-- Embeddings
open Lean.Grind Cuts Sieve Labelled
open scoped Classical
namespace Embeddings
abbrev Graph := List (Nat × Nat)
abbrev V (R : Type) := R × R
abbrev MapV (R : Type) := Nat → V R
variable {R : Type} [CommRing R]
def edge (u v : V R) := sign (cross u v)
def satisfies (g : Graph) (x : MapV R) := ∀ e ∈ g, edge (x e.1) (x e.2)
def alike (n : Nat) (x y : MapV R) := ∀ i<n, same (x i) (y i)
def cycle (n : Nat) : Graph :=
  (0,n-1)::(List.range (n-1)).map (fun i => (i,i+1))
def live (n : Nat) (x : MapV R) := ∀ i<n, x i≠(0,0)
def index (n : Nat) (g : Graph) (L : List (MapV R)) :=
  (∀ x ∈ L, live n x ∧ satisfies g x) ∧
  ∀ y, live n y ∧ satisfies g y → total L (fun x => hit (decide (alike n x y)))=1
def realizes (R : Type) [CommRing R] (n : Nat) (g : Graph) (m : Int) :=
  ∃ L : List (MapV R), index n g L ∧ (L.length:Int)=m
noncomputable def H (R : Type) [CommRing R] (n : Nat) (g : Graph) : Int :=
  if h : ∃ m, realizes R n g m then Classical.choose h else 0
end Embeddings
end
section
-- WalkIndex
open Lean.Grind Cuts Embeddings Anchors
namespace WalkIndex
variable {R : Type} [CommRing R]
def pos (P : Mat R) (z : List (V R)) (i : Nat) : V R :=
  ((bot P::top P::z)[i]?).getD (0,0)
end WalkIndex
end
section
-- WalkCover
open Lean.Grind Cuts Embeddings Anchors WalkIndex
namespace WalkCover
variable {R : Type} [CommRing R]
def start (P : Mat R) (x : MapV R) := same (x 0) (bot P) ∧ same (top P) (x 1)
def extend (n : Nat) (x : MapV R) (i : Nat) := if i<n then x i else x (i-n)
def tour (n : Nat) (x : MapV R) :=
  (List.range n).map fun j => extend n x (j+2)
end WalkCover
end
section
-- GraphMass
open Lean.Grind Cuts Strata Sieve Labelled Embeddings Anchors WalkIndex WalkCover
open scoped Classical
namespace GraphMass
variable {p : Nat} [NeZero p]
abbrev A (p : Nat) := MapV (Fin p)
def frames (E : List (Mat (Fin p))) :=
  (∀ P ∈ E, oriented P) ∧
  ∀ u v : V (Fin p), u≠(0,0) → v≠(0,0) → edge u v →
    total E (fun P => hit (decide (same u (bot P))) * hit (decide (same (top P) v)))=1
noncomputable def sectionAt (P : Mat (Fin p)) (n : Nat) (s : Graph) :=
  ((solutions p n).filter (fun w => s.all (Arcs.flag w))).map (fun w => pos P (route P w))
def binary : List (Mat (Fin 2)) :=
  [⟨0,1,1,0⟩,⟨1,0,0,1⟩,⟨1,1,1,0⟩,⟨1,0,1,1⟩,⟨1,1,0,1⟩,⟨0,1,1,1⟩]
end GraphMass
end
section
-- Relabel
open Lean.Grind Embeddings Cuts Sieve
open scoped Classical
namespace Relabel
variable {R : Type} [CommRing R]
def permutes (n : Nat) (f g : Nat → Nat) :=
  ∀ i<n, f i<n ∧ g i<n ∧ f (g i)=i ∧ g (f i)=i
def within (n : Nat) (s : Graph) := ∀ d ∈ s, d.1<n ∧ d.2<n
def mark (f : Nat → Nat) (d : Nat × Nat) :=
  (min (f d.1) (f d.2),max (f d.1) (f d.2))
def toIndex (l : List Nat) (i : Nat) := l[i]?.getD 0
def check (n : Nat) (s t : Graph) (l r : List Nat) :=
  (List.range n).all (fun i =>
    let f := toIndex l
    let g := toIndex r
    decide (f i<n ∧ g i<n ∧ f (g i)=i ∧ g (f i)=i)) &&
    decide (((cycle n++s).map (mark (toIndex l))).Perm t)
end Relabel
end
section
-- Wheel
open Lean.Grind Cuts Embeddings WalkCover
namespace Wheel
def spokes : Graph := [(0,2),(0,3),(0,4),(1,5)]
def wheel := cycle 6 ++ spokes
abbrev Four (R : Type) := R × R × R × R
variable {R : Type} [CommRing R]
def ray (P : Mat R) (x : R) : V R := (P.a+x*P.c,P.b+x*P.d)
def render (P : Mat R) (t : Four R) : MapV R
  | 0 => bot P
  | 1 => top P
  | 2 => ray P t.1
  | 3 => ray P t.2.1
  | 4 => ray P t.2.2.1
  | _ => ray P t.2.2.2
def accepts (t : Four R) :=
  let (a,b,c,d) := t
  sign a ∧ sign (b-a) ∧ sign (c-b) ∧ sign (d-c) ∧ sign d
def simple (t : Four R) := [(0:R),t.1,t.2.1,t.2.2.1,t.2.2.2].Nodup
def inject (x : MapV R) :=
  ((List.range 6).map x).Pairwise (fun a b => ¬same a b)
end Wheel
end
section
-- WheelSteps
open Lean.Grind Cuts Strata Wheel Residues
namespace WheelSteps
variable {p : Nat} [NeZero p]
def choices (p : Nat) [NeZero p] : List (Fin p) := [1,-1]
def steps (p : Nat) [NeZero p] :=
  let C := choices p
  cart C (cart C (cart C C))
def accumulate (t : Four (Fin p)) : Four (Fin p) :=
  let (a,b,c,d) := t
  (a,a+b,a+b+c,a+b+c+d)
def samples (p : Nat) [NeZero p] :=
  ((steps p).map accumulate).filter (fun t => decide (t.2.2.2=1 ∨ t.2.2.2= -1))
def strict (p : Nat) [NeZero p] :=
  (samples p).filter (fun t => decide ([0,t.1,t.2.1,t.2.2.1,t.2.2.2].Nodup))
def unrestricted (p : Nat) : Int := if p=3 then 10 else if p=5 then 2 else 0
def injectionCount (p : Nat) : Int := if p=5 then 2 else 0
end WheelSteps
end
section
-- WheelMass
open Lean.Grind Cuts Strata Sieve Labelled Embeddings WalkCover Wheel WheelSteps Residues GraphMass
open scoped Classical
namespace WheelMass
variable {p : Nat} [NeZero p]
noncomputable def score (x : A p) := hit (decide (inject x))
end WheelMass
end
section
-- Assignments
open Lean.Grind Cuts Farey Sieve Labelled Delete
open scoped Classical
namespace Assignments
abbrev Clause := Nat × Nat × Nat
abbrev Tests := List Clause
abbrev Config (R : Type) [Field R] := Nat → Frame R
variable {R : Type} [Field R]
theorem seedDet : cross ((1:R),0) (0,1) = 1 := by sorry
def seed : Frame R := ⟨(1,0),(0,1),seedDet⟩
def put (x : Config R) (i : Nat) (z : Frame R) : Config R :=
  fun j => if j=i then z else x j
def runs (X : List (Frame R)) : List Nat → List (Config R)
  | [] => [fun _ => seed]
  | i::l => (runs X l).flatMap (fun x => X.map (put x i))
def relation (t : Nat) (u v : Frame R) : Prop :=
  if t=1 then sign (cross u.x v.x) else if t=0 then cross u.x v.x=0 else same u.x v.x
def holds (x : Config R) (g : Tests) :=
  ∀ d ∈ g, relation d.1 (x d.2.1) (x d.2.2)
noncomputable def ind (b : Prop) : Int := if b then 1 else 0
noncomputable def card (X : List (Frame R)) (l : List Nat) (g : Tests) :=
  total (runs X l) (fun x => ind (holds x g))
def norm (d : Clause) : Clause := (d.1,min d.2.1 d.2.2,max d.2.1 d.2.2)
def similar (g h : Tests) :=
  let a := g.map norm
  let b := h.map norm
  a.all (fun d => decide (d ∈ b)) && b.all (fun d => decide (d ∈ a))
end Assignments
end
section
-- IndexSum
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Embeddings
open scoped Classical
namespace IndexSum
variable {R : Type} [Field R]
def graph (s : Graph) : Tests := s.map (fun d => (1,d))
def points (x : Config R) : MapV R := fun i => (x i).x
def matchesOn (y : MapV R) (l : List Nat) (x : Config R) :=
  ∀ i ∈ l, same (y i) (points x i)
end IndexSum
end
section
-- Fusion
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments
open scoped Classical
namespace Fusion
variable {R : Type} [Field R]
def replaceAt (i a : Nat) (g : Tests) : Tests :=
  g.map (fun d => (d.1,if d.2.1=i then a else d.2.1,if d.2.2=i then a else d.2.2))
def avoids (i : Nat) (g : Tests) :=
  g.all (fun d => decide (d.2.1≠i ∧ d.2.2≠i))
end Fusion
end
section
-- Integrate
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Fusion
open scoped Classical
namespace Integrate
variable {R : Type} [Field R]
def good (X : List (Frame R)) (p : Int) :=
  transversal X ∧ (2:R)≠0 ∧ (3:R)≠0 ∧
  ∃ l : List R, l.Nodup ∧ (∀ x, x ∈ l) ∧ (l.length:Int)=p
end Integrate
end
section
-- Collisions
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Fusion Integrate
open scoped Classical
namespace Collisions
variable {R : Type} [Field R]
end Collisions
end
section
-- Rules
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Fusion Integrate Collisions
open scoped Classical
namespace Rules
variable {R : Type} [Field R]
def contains (g f : Tests) := f.all (fun d => decide (norm d ∈ g))
end Rules
end
section
-- Computation
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Fusion Integrate Collisions Rules
namespace Computation
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
def decode (l : List Nat) : Tests := l.map fun k => (k/100,k/10%10,k%10)
end Computation
end
section
-- FullMaps
open Lean.Grind Farey Cuts Strata Sieve Labelled Embeddings IndexSum Assignments Delete
open scoped Classical
namespace FullMaps
variable {R : Type} [CommRing R]
def matchTests (g : Tests) (x : MapV R) :=
  ∀ d ∈ g, if d.1=1 then sign (cross (x d.2.1) (x d.2.2))
    else if d.1=0 then cross (x d.2.1) (x d.2.2)=0 else same (x d.2.1) (x d.2.2)
noncomputable def count (L : List (MapV R)) (g : Tests) :=
  total L fun x => ind (matchTests g x)
def bounded (n : Nat) (g : Tests) := g.all fun d => decide (d.2.1<n ∧ d.2.2<n)
noncomputable def mass (T : Type) [CommRing T] (n : Nat) (g : Tests) : Int :=
  if e : ∃ L : List (MapV T), Embeddings.index n [] L then count (Classical.choose e) g else 0
variable {K : Type} [Field K]
def maps (X : List (Frame K)) (n : Nat) : List (MapV K) :=
  (runs X (List.range n)).map points
end FullMaps
end
section
-- Separate
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Fusion Integrate Collisions Rules Computation
open scoped Classical
namespace Separate
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
def apart (x : Config R) (h : Tests) :=
  ∀ d ∈ h, ¬same (x d.2.1).x (x d.2.2).x
def plain (g : Tests) := g.filter fun d => d.1 == 1
def tidy (g : Tests) := g.filter fun d => !(d.1 == 0 && d.2.1 == d.2.2)
noncomputable def sift (X : List (Frame R)) (l : List Nat) (g h : Tests) :=
  total (runs X l) fun x => ind (holds x g ∧ apart x h)
noncomputable def inj (X : List (Frame R)) (l : List Nat) (g : Tests) :=
  total (runs X l) fun x => ind (holds x g ∧
    ∀ i ∈ l, ∀ j ∈ l, same (x i).x (x j).x → i=j)
def pairs (l : List Nat) : Tests :=
  l.flatMap fun i => (l.filter (fun j => decide (i<j))).map (fun j => (1,i,j))
end Separate
end
section
-- DistinctIndex
open Lean.Grind Farey Cuts Strata Sieve Labelled Embeddings IndexSum Assignments Delete FullMaps
open scoped Classical
namespace DistinctIndex
variable {R : Type} [CommRing R]
def uniqueImages (n : Nat) (x : MapV R) :=
  ∀ i<n, ∀ j<n, same (x i) (x j) → i=j
def valid (n : Nat) (g : Tests) (x : MapV R) := matchTests g x ∧ uniqueImages n x
noncomputable def number (n : Nat) (L : List (MapV R)) (g : Tests) :=
  total L fun x => ind (valid n g x)
noncomputable def value (T : Type) [CommRing T] (n : Nat) (g : Tests) : Int :=
  if e : ∃ L : List (MapV T), Embeddings.index n [] L then number n (Classical.choose e) g else 0
variable {K : Type} [Field K]
end DistinctIndex
end
section
-- Pin
open Lean.Grind Cuts Strata Sieve Labelled Farey Assignments Integrate Delete GraphMass
open Residues Embeddings Computation DistinctIndex FullMaps Bases
open scoped Classical
namespace Pin
variable {R : Type} [CommRing R]
def initial (R : Type) [CommRing R] : Mat R := ⟨0,1,1,0⟩
def starts (P : Mat R) (a b : Nat) (x : MapV R) :=
  same (x a) (bot P) ∧ same (top P) (x b)
def meets (n : Nat) (g : Tests) (a b : Nat) (P : Mat R) (x : MapV R) :=
  DistinctIndex.valid n g x ∧ starts P a b x
noncomputable def fibre (n : Nat) (g : Tests) (a b : Nat) (P : Mat R) (L : List (MapV R)) :=
  total L fun x => ind (meets n g a b P x)
noncomputable def fixed (T : Type) [CommRing T] (n : Nat) (g : Tests) (a b : Nat) : Int :=
  if e : ∃ L : List (MapV T), Embeddings.index n [] L then
    fibre n g a b (initial T) (Classical.choose e) else 0
def fits (n : Nat) (g : Tests) (a b : Nat) :=
  bounded n g=true ∧ a<n ∧ b<n ∧ (1,a,b) ∈ g
variable {K : Type} [Field K]
def catalogue (n : Nat) (g : Tests) (a b : Nat) (D : List (MapV R)) :=
  (∀ x ∈ D, live n x ∧ meets n g a b (initial R) x) ∧
  ∀ y, live n y → meets n g a b (initial R) y →
    total D (fun x => hit (decide (alike n x y)))=1
variable {p : Nat} [NeZero p]
end Pin
end
section
-- Neighbours
open Lean.Grind Cuts Embeddings Sieve Labelled Farey
open scoped Classical
namespace Neighbours
variable {R : Type} [CommRing R]
def free (a b : V R) (t : R) : V R := (b.1+t*a.1,b.2+t*a.2)
def meet (iv : R → R) (a b : V R) (t : R) : V R :=
  ((a.1+t*b.1)*iv (cross a b),(a.2+t*b.2)*iv (cross a b))
def test (k : Nat) (a b : V R) :=
  if k=0 then cross a b=0 else sign (cross a b)
noncomputable def choices (l : List R) (iv : R → R) (k : Nat) (a b : V R) : List (V R) :=
  if k=2 then l.map (free a b) else
  if cross a b=0 then [] else
  if k=0 then [meet iv a b 0] else [meet iv a b 1,meet iv a b (-1)]
theorem single (a b z : V R) (e : sign (cross a b)) (h : sign (cross a z)) : ∃ t, same (free a b t) z := by sorry
theorem unique (a b : V R) (e : sign (cross a b)) (s t : R) (h : same (free a b s) (free a b t)) : s=t := by sorry
theorem independent (a b z : V R) (live_a : a≠(0,0)) (neq : ¬same a b) (k : Nat) (h : test k a z) (e : sign (cross b z)) : cross a b≠0 := by sorry
theorem meet_exact (iv : R → R) (a b z : V R) (d : cross a b * iv (cross a b)=1) (hz : cross b z= -1) (t : R) : same (meet iv a b t) z ↔ t=cross a z := by sorry
theorem once_free (l : List R) (nd : l.Nodup) (full : ∀ t : R, t ∈ l) (a b z : V R) (e : sign (cross a b)) (h : sign (cross a z)) : total (l.map (free a b)) (fun x => hit (decide (same x z)))=1 := by sorry
theorem once_pair (two : (2:R)≠0) (l : List R) (iv : R → R) (inv : ∀ x, x≠0 → x*iv x=1) (a b z : V R) (live_a : a≠(0,0)) (neq : ¬same a b) (k : Nat) (mode : k≠2) (h : test k a z) (e : sign (cross b z)) : total (choices l iv k a b) (fun x => hit (decide (same x z)))=1 := by sorry
end Neighbours
end
section
-- Recipe
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex Neighbours
namespace Recipe
abbrev Rule := Nat × Nat × Nat
theorem natEq : LawfulBEq Nat := by sorry
theorem clauseEq : LawfulBEq (Nat × Nat × Nat) := by sorry
def link (g : Tests) (k a b : Nat) :=
  letI := clauseEq
  decide ((k,a,b) ∈ g ∨ (k,b,a) ∈ g)
def nextRule (g : Tests) (l : List Nat) (i : Nat) : Rule :=
  let parents := l.filter (fun u => link g 1 u i || link g 0 u i)
  match parents with
  | [a] => (2,a,((l.filter fun u => link g 1 a u).headD 0))
  | a::b::_ => (if link g 1 a i then 1 else 0,a,b)
  | [] => (2,0,0)
def admissible (g : Tests) (l : List Nat) (i : Nat) (r : Rule) :=
  letI := natEq
  decide (r.2.1 ∈ l ∧ r.2.2 ∈ l ∧ r.2.1 ≠ r.2.2) &&
  (if r.1=2 then link g 1 r.2.1 i && link g 1 r.2.1 r.2.2
   else decide (r.1≤1) && link g r.1 r.2.1 i && link g 1 r.2.2 i)
def checked (n : Nat) (g : Tests) (l : List Nat) : List Nat → Bool
  | [] => letI := natEq; (List.range n).all fun u => decide (u ∈ l)
  | i::tail => letI := natEq; decide (i<n ∧ i ∉ l) && admissible g l i (nextRule g l i) &&
      checked n g (l++[i]) tail
open scoped Classical
variable {R : Type} [CommRing R]
theorem transport (g : Tests) (k a b : Nat) (e : link g k a b) (t : k≤1) (x : MapV R) (u : matchTests g x) (y z : V R) (r : same y (x a)) (s : same z (x b)) : test k y z := by sorry
def near (l : List Nat) (x y : MapV R) := ∀ i ∈ l, same (x i) (y i)
noncomputable def candidates (pool : List R) (iv : R → R) (r : Rule) (x : MapV R) :=
  choices pool iv r.1 (x r.2.1) (x r.2.2)
def params (l : List R) (iv : R → R) :=
  (2:R)≠0 ∧ (∀ u, u≠0 → u*iv u=1) ∧ l.Nodup ∧ (∀ u, u ∈ l)
theorem one_step {pool : List R} {iv : R → R} (s : params pool iv) {n : Nat} {g : Tests} (y : MapV R) (u : live n y) (t : DistinctIndex.valid n g y) (l : List Nat) (i : Nat) (r : Rule) (ok : admissible g l i r) (within : ∀ j ∈ l, j<n) (x : MapV R) (h : near l x y) : total (candidates pool iv r x) (fun z => hit (decide (same z (y i))))=1 := by sorry
end Recipe
end
section
-- Arrange
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex Neighbours Recipe
open scoped Classical
namespace Arrange
variable {R : Type} [CommRing R]
def writeAt (x : MapV R) (i : Nat) (z : V R) : MapV R := fun j => if i=j then z else x j
def beginAt (R : Type) [CommRing R] (a : Nat) : MapV R :=
  fun i => if i=a then bot (Pin.initial R) else top (Pin.initial R)
noncomputable def play (pool : List R) (iv : R → R) (g : Tests) (l : List Nat) :
    List Nat → MapV R → List (MapV R)
  | [], x => [x]
  | i::tail, x =>
    (candidates pool iv (nextRule g l i) x).flatMap fun z =>
      play pool iv g (l++[i]) tail (writeAt x i z)
noncomputable def keep (pool : List R) (iv : R → R) (n : Nat) (g : Tests)
    (a b : Nat) (tail : List Nat) :=
  (play pool iv g [a,b] tail (beginAt R a)).filter fun x =>
    decide (live n x ∧ Pin.meets n g a b (Pin.initial R) x)
theorem update (l : List Nat) (i : Nat) (m : i ∉ l) (x y : MapV R) (z : V R) : near (l++[i]) (writeAt x i z) y ↔ near l x y ∧ same z (y i) := by sorry
theorem trace {pool : List R} {iv : R → R} (s : params pool iv) {n : Nat} {g : Tests} (y : MapV R) (u : live n y) (t : DistinctIndex.valid n g y) (l tail : List Nat) (ok : checked n g l tail) (within : ∀ j ∈ l, j<n) (x : MapV R) : total (play pool iv g l tail x) (fun w => hit (decide (alike n w y))) = hit (decide (near l x y)) := by sorry
theorem restrict (n : Nat) (g : Tests) (a b : Nat) (t : Pin.fits n g a b) (y : MapV R) (u : live n y) (r : Pin.meets n g a b (Pin.initial R) y) (L : List (MapV R)) : total (L.filter fun x => decide (live n x ∧ Pin.meets n g a b (Pin.initial R) x)) (fun x => hit (decide (alike n x y))) = total L (fun x => hit (decide (alike n x y))) := by sorry
theorem complete {pool : List R} {iv : R → R} (s : params pool iv) {n : Nat} {g : Tests} {a b : Nat} {tail : List Nat} (t : Pin.fits n g a b) (d : a≠b) (steps : checked n g [a,b] tail) : Pin.catalogue n g a b (keep pool iv n g a b tail) := by sorry
end Arrange
end
section
-- Strings
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex Neighbours Recipe Arrange
open scoped Classical
namespace Strings
abbrev Op := Nat × Rule
def plan (g : Tests) (l : List Nat) : List Nat → List Op
  | [] => []
  | i::t => (i,nextRule g l i)::plan g (l++[i]) t
def slots : List Op → Nat
  | [] => 0
  | (_,k,_,_)::t => (if k=2 then 1 else 0)+slots t
def codes : List Op → List (List Nat)
  | [] => [[]]
  | (_,k,_,_)::t =>
    let r := codes t
    if k=2 ∨ k=0 then r.map (0::·) else r.map (0::·) ++ r.map (1::·)
variable {R : Type} [CommRing R]
def inputs (pool : List R) (ops : List Op) := if slots ops=0 then [0] else pool
noncomputable def run (iv : R → R) (f : MapV R → Int) (z : R) :
    List Op → MapV R → List Nat → Int
  | [], x, [] => f x
  | (i,k,a,b)::q, x, h::t =>
    if k=2 then run iv f z q (writeAt x i (free (x a) (x b) z)) t else
    if cross (x a) (x b)=0 then 0 else
    let c := if k=0 then (0:R) else if h=0 then 1 else -1
    run iv f z q (writeAt x i (meet iv (x a) (x b) c)) t
  | _, _, _ => 0
noncomputable def layer (iv : R → R) (f : MapV R → Int) (q : List Op) (x : MapV R) (z : R) :=
  total (codes q) (run iv f z q x)
theorem branch (iv : R → R) (f : MapV R → Int) (i k a b : Nat) (q : List Op) (x : MapV R) (z : R) : layer iv f ((i,k,a,b)::q) x z = if k=2 then layer iv f q (writeAt x i (free (x a) (x b) z)) z else if cross (x a) (x b)=0 then 0 else if k=0 then layer iv f q (writeAt x i (meet iv (x a) (x b) 0)) z else layer iv f q (writeAt x i (meet iv (x a) (x b) 1)) z+ layer iv f q (writeAt x i (meet iv (x a) (x b) (-1))) z := by sorry
theorem unused (iv : R → R) (f : MapV R → Int) (q : List Op) (h : slots q=0) (x : MapV R) (z : R) : layer iv f q x z=layer iv f q x 0 := by sorry
theorem tally (pool : List R) (iv : R → R) (f : MapV R → Int) (g : Tests) (l tail : List Nat) (x : MapV R) (h : slots (plan g l tail)≤1) : total (inputs pool (plan g l tail)) (layer iv f (plan g l tail) x)= total (play pool iv g l tail x) f := by sorry
end Strings
end
section
-- Schedules
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Residues Computation
open scoped Classical
namespace Schedules
abbrev Spec := Nat × Tests × Nat × Nat × List Nat
def guide (d : Spec) := plan d.2.1 [d.2.2.1,d.2.2.2.1] d.2.2.2.2
def sheet : List Spec := [
  (4,(decode [101,102,103,112,113,123]),0,1,[2,3]),
  (6,(decode [1,102,103,114,115,123,124,135,145]),0,2,[3,4,5,1]),
  (6,(decode [1,102,104,113,115,124,125,134,135,145]),0,2,[4,5,3,1]),
  (6,(decode [101,102,103,112,114,125,134,135,145]),0,1,[2,3,4,5]),
  (6,(decode [101,102,105,113,115,124,125,134,135,145]),0,1,[5,2,3,4]),
  (7,(decode [101,102,103,112,114,126,135,136,145,146,156]),0,1,[2,3,6,4,5]),
  (7,(decode [101,102,103,112,116,126,134,135,145,146,156]),0,1,[2,6,3,4,5]),
  (7,(decode [101,102,103,114,115,124,126,135,136,145,146,156]),1,4,[5,6,2,0,3]),
  (7,(decode [101,102,103,114,115,124,126,135,136,146,156]),0,1,[2,4,6,3,5]),
  (7,(decode [101,102,104,112,115,126,134,135,136,145,146,156]),0,1,[2,4,5,6,3]),
  (7,(decode [101,102,104,113,115,124,126,135,136,145,146,156]),0,2,[4,6,5,1,3]),
  (7,(decode [101,102,106,113,116,124,126,135,136,145,146,156]),0,1,[6,2,3,4,5])]
def proper (d : Spec) :=
  letI := Recipe.clauseEq
  let (n,g,a,b,u) := d
  bounded n g && decide (a<n ∧ b<n ∧ (1,a,b) ∈ g ∧ a≠b) &&
    checked n g [a,b] u && decide (slots (guide d)≤1)
theorem verified : sheet.all proper = true := by sorry
theorem instructions : sheet.map guide = [ [(2,1,0,1),(3,1,0,1)], [(3,1,0,2),(4,2,2,0),(5,1,3,4),(1,0,0,4)], [(4,1,0,2),(5,1,2,4),(3,1,4,5),(1,0,0,5)], [(2,1,0,1),(3,2,0,1),(4,1,1,3),(5,1,2,3)], [(5,1,0,1),(2,1,0,5),(3,1,1,5),(4,1,5,2)], [(2,1,0,1),(3,2,0,1),(6,1,2,3),(4,1,1,6),(5,1,3,6)], [(2,1,0,1),(6,1,1,2),(3,2,0,1),(4,1,6,3),(5,1,6,3)], [(5,1,1,4),(6,1,4,5),(2,1,4,6),(0,1,1,2),(3,1,5,6)], [(2,2,0,1),(4,1,1,2),(6,1,2,4),(3,1,0,6),(5,1,1,6)], [(2,1,0,1),(4,2,0,1),(5,1,1,4),(6,1,2,4),(3,1,4,5)], [(4,1,0,2),(6,1,2,4),(5,1,4,6),(1,1,0,5),(3,1,6,5)], [(6,1,0,1),(2,1,0,6),(3,1,1,6),(4,1,6,2),(5,1,6,3)]] := by sorry
theorem counts : sheet.map (fun d => (codes (guide d)).length) = [4,4,8,8,16,16,16,32,16,16,32,32] ∧ (sheet.map (fun d => (codes (guide d)).length)).sum=200 ∧ sheet.all (fun d => decide (codes (guide d)).Nodup)=true := by sorry
variable {p : Nat} [NeZero p]
noncomputable def check (d : Spec) (x : MapV (Fin p)) :=
  hit (decide (live d.1 x ∧ Pin.meets d.1 d.2.1 d.2.2.1 d.2.2.2.1 (Pin.initial (Fin p)) x))
noncomputable def weight (hp : prime p) (d : Spec) (bits : List Nat) :=
  total (inputs (List.finRange p) (guide d)) fun z =>
    run (inv hp) (check d) z (guide d) (beginAt (Fin p) d.2.2.1) bits
theorem parameters (hp : prime p) (odd : p%2=1) : params (List.finRange p) (inv hp) := by sorry
theorem certify (hp : prime p) (odd : p%2=1) (d : Spec) (h : proper d) : Pin.fixed (Fin p) d.1 d.2.1 d.2.2.1 d.2.2.2.1 = total (codes (guide d)) (weight hp d) := by sorry
theorem paper (hp : prime p) (odd : p%2=1) : ∀ d ∈ sheet, Pin.fixed (Fin p) d.1 d.2.1 d.2.2.1 d.2.2.2.1 = total (codes (guide d)) (weight hp d) := by sorry
end Schedules
end
section
-- Signs
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Residues Computation
namespace Signs
def side (a j h : Nat) := if h=0 then (a,j) else (j,a)
def conflict (D : Graph) (a b h j : Nat) :=
  decide ((side a j h ∈ D ∧ (j,b) ∈ D) ∨ ((side a j h).swap ∈ D ∧ (b,j) ∈ D))
def clearStep (l : List Nat) (D : Graph) (k a b h : Nat) :=
  if k=2 ∨ k=0 then true else l.all (fun j => !conflict D a b h j)
def extend (D : Graph) (i k a b h : Nat) :=
  if k=2 then
    if (a,b) ∈ D then (a,i)::D else if (b,a) ∈ D then (i,a)::D else D
  else if k=0 then D else side a i h::(i,b)::D
def safe (l : List Nat) (D : Graph) : List Op → List Nat → Bool
  | [], [] => true
  | (i,k,a,b)::q,h::t =>
    clearStep l D k a b h && safe (l++[i]) (extend D i k a b h) q t
  | _,_ => false
variable {R : Type} [CommRing R]
def tracks (l : List Nat) (D : Graph) (x : MapV R) :=
  ∀ e ∈ D, e.1 ∈ l ∧ e.2 ∈ l ∧ cross (x e.1) (x e.2)=1
def separated (l : List Nat) (x : MapV R) :=
  ∀ i ∈ l, ∀ j ∈ l, same (x i) (x j) → i=j
def turn (R : Type) [CommRing R] (h : Nat) : R := if h=0 then 1 else -1
omit [CommRing R] in
theorem old (l : List Nat) (i : Nat) (m : i ∉ l) (x : MapV R) (z : V R) (j : Nat) (t : j ∈ l) : writeAt x i z j=x j := by sorry
theorem before (l : List Nat) (i : Nat) (m : i ∉ l) (x : MapV R) (z : V R) (u : separated (l++[i]) (writeAt x i z)) : separated l x := by sorry
theorem carry {l : List Nat} {D : Graph} {x : MapV R} (u : tracks l D x) {i : Nat} (m : i ∉ l) (z : V R) : tracks (l++[i]) D (writeAt x i z) := by sorry
theorem addFree {l : List Nat} {D : Graph} {x : MapV R} (u : tracks l D x) {i : Nat} (m : i ∉ l) (a b h : Nat) (z : R) : tracks (l++[i]) (extend D i 2 a b h) (writeAt x i (free (x a) (x b) z)) := by sorry
theorem addPair {l : List Nat} {D : Graph} {x : MapV R} (u : tracks l D x) {i : Nat} (m : i ∉ l) (k a b h : Nat) (e : k≠2) (ma : a ∈ l) (mb : b ∈ l) (iv : R → R) (d : cross (x a) (x b)*iv (cross (x a) (x b))=1) : tracks (l++[i]) (extend D i k a b h) (writeAt x i (meet iv (x a) (x b) (if k=0 then 0 else turn R h))) := by sorry
theorem unsafeRepeat {l : List Nat} {D : Graph} {x : MapV R} (u : tracks l D x) (a b h j : Nat) (iv : R → R) (d : cross (x a) (x b)*iv (cross (x a) (x b))=1) (v : conflict D a b h j) : same (meet iv (x a) (x b) (turn R h)) (x j) := by sorry
theorem pass {l : List Nat} {D : Graph} {x : MapV R} (u : tracks l D x) {i : Nat} (m : i ∉ l) (k a b h : Nat) (iv : R → R) (d : cross (x a) (x b)*iv (cross (x a) (x b))=1) (v : separated (l++[i]) (writeAt x i (meet iv (x a) (x b) (if k=0 then 0 else turn R h)))) : clearStep l D k a b h := by sorry
end Signs
end
section
-- Prune
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Residues Computation Signs Schedules
open scoped Classical
namespace Prune
variable {p : Nat} [NeZero p]
theorem survives (hp : prime p) (d : Spec) (l u : List Nat) (v : checked d.1 d.2.1 l u) (bounds : ∀ j ∈ l, j<d.1) (x : MapV (Fin p)) (D : Graph) (known : tracks l D x) (bits : List Nat) (z : Fin p) (r : Strings.run (inv hp) (Schedules.check d) z (plan d.2.1 l u) x bits≠0) : safe l D (plan d.2.1 l u) bits ∧ separated l x := by sorry
def kept (d : Spec) := (codes (guide d)).filter <|
  safe [d.2.2.1,d.2.2.2.1] [(d.2.2.1,d.2.2.2.1)] (guide d)
theorem excluded (hp : prime p) (d : Spec) (v : proper d) (bits : List Nat) (bad : ¬safe [d.2.2.1,d.2.2.2.1] [(d.2.2.1,d.2.2.2.1)] (guide d) bits) : weight hp d bits=0 := by sorry
theorem omit_zero {T : Type} (l : List T) (f : T → Int) (b : T → Bool) (z : ∀ t, ¬b t → f t=0) : total l f=total (l.filter b) f := by sorry
theorem count (hp : prime p) (odd : p%2=1) (d : Spec) (m : d ∈ sheet) : Pin.fixed (Fin p) d.1 d.2.1 d.2.2.1 d.2.2.2.1 = total (kept d) (weight hp d) := by sorry
end Prune
end
section
-- Thirty
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Residues Computation Signs Schedules Prune
namespace Thirty
def rows : List (List (List Nat)) := [
  [[0,1],[1,0]],
  [[0,0,0,0],[1,0,0,0]],
  [[0,0,1,0],[1,1,0,0]],
  [[0,0,0,0],[1,0,0,1]],
  [[0,0,0,0],[1,0,1,1]],
  [[0,0,0,0,0],[0,0,0,0,1],[1,0,1,1,0],[1,0,1,1,1]],
  [[0,0,0,0,1],[0,0,0,1,0],[1,1,0,0,1],[1,1,0,1,0]],
  [[0,0,1,0,1],[1,1,1,0,0]],
  [[0,0,0,1,0],[0,0,1,0,0]],
  [[0,0,0,0,0],[0,0,0,0,1],[1,0,0,1,0],[1,0,0,1,1]],
  [[0,0,1,0,0],[1,1,0,0,1]],
  [[0,0,0,0,1],[1,0,1,1,0]]]
theorem retained : sheet.map kept=rows := by sorry
theorem shape : rows.length=12 ∧ rows.flatten.length=30 ∧ rows.all (fun r => decide r.Nodup)=true := by sorry
theorem member {d : Spec} {r : List (List Nat)} (m : (d,r) ∈ sheet.zip rows) : d ∈ sheet ∧ r=kept d := by sorry
theorem paper_rows {p : Nat} [NeZero p] (hp : prime p) (odd : p%2=1) : sheet.length=12 ∧ rows.length=12 ∧ rows.flatten.length=30 ∧ (sheet.map (fun d => (codes (guide d)).length)).sum=200 ∧ ∀ d r, (d,r) ∈ sheet.zip rows → Pin.fixed (Fin p) d.1 d.2.1 d.2.2.1 d.2.2.2.1 = total r (weight hp d) := by sorry
end Thirty
end
