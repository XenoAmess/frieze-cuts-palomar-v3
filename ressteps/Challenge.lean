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
-- Transfer
open Lean.Grind Farey Sieve Labelled Assignments Fusion Integrate Rules Computation
namespace Transfer
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
def perm (u i : Nat) := if i<7 then (u / 8^i)%8 else i
def valid (u : Nat) :=
  (List.range 7).all fun i => decide (perm (u/8^7) (perm u i)=i)
theorem inject (u : Nat) (h : valid u) (a b : Nat) : perm u a=perm u b ↔ a=b := by sorry
theorem move (u : Nat) (h : valid u) (l : List Nat) (F : Config R → Int) : total (runs X (l.map (perm u))) (fun x => F (x ∘ perm u))=total (runs X l) F := by sorry
def mapTests (u : Nat) (g : Tests) :=
  g.map fun d => (d.1,perm u d.2.1,perm u d.2.2)
theorem redraw (l : List Nat) (g : Tests) (u : Nat) {m : List Nat} {h : Tests} {z : Int} (t : card X m h=z) (e : valid u=true ∧ l.Perm (m.map (perm u)) ∧ similar g (mapTests u h)=true) : card X l g=z := by sorry
theorem parallelFork (q : good X p) (l : List Nat) (i a b : Nat) (g : Tests) (c : a≠i ∧ b≠i ∧ avoids i g=true) {r z : Int} (v : card X l g=r) (u : card X l ((0,a,b)::g)=z) : card X (i::l) ((1,a,i)::(0,i,b)::g) = r-z := by sorry
end Transfer
end
section
-- Fibres
open Lean.Grind Farey Assignments Computation
namespace Fibres
variable {R : Type} [Field R]
noncomputable def massB (X : List (Frame R)) := card X [0,1,2,3,4,5] (decode [1,102,103,114,115,123,124,135,145])
noncomputable def massC (X : List (Frame R)) := card X [0,1,2,3,4,5] (decode [1,102,104,113,115,124,125,134,135,145])
noncomputable def massD (X : List (Frame R)) := card X [0,1,2,3,4,5] (decode [101,102,103,112,114,125,134,135,145])
noncomputable def massE (X : List (Frame R)) := card X [0,1,2,3,4,5] (decode [101,102,105,113,115,124,125,134,135,145])
noncomputable def massF (X : List (Frame R)) := card X [0,1,2,3,4,5,6] (decode [101,102,103,112,114,126,135,136,145,146,156])
noncomputable def massG (X : List (Frame R)) := card X [0,1,2,3,4,5,6] (decode [101,102,103,112,116,126,134,135,145,146,156])
noncomputable def massH (X : List (Frame R)) := card X [0,1,2,3,4,5,6] (decode [101,102,103,114,115,124,126,135,136,145,146,156])
noncomputable def massI (X : List (Frame R)) := card X [0,1,2,3,4,5,6] (decode [101,102,103,114,115,124,126,135,136,146,156])
noncomputable def massK (X : List (Frame R)) := card X [0,1,2,3,4,5,6] (decode [101,102,104,113,115,124,126,135,136,145,146,156])
noncomputable def massL (X : List (Frame R)) := card X [0,1,2,3,4,5,6] (decode [101,102,106,113,116,124,126,135,136,145,146,156])
end Fibres
end
section
-- Strip
open Lean.Grind Farey Assignments Fusion Integrate Rules Computation Transfer Fibres
namespace Strip
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
theorem step0 (X : List (Frame R)) : card X [0] (decode []) = (X.length:Int) := by sorry
theorem step1 (q : good X p) : card X [0,1] (decode [101]) = ((1)*p)*(X.length:Int) := by sorry
theorem step2 (q : good X p) : card X [0,1,2] (decode [101,102,112]) = ((2)*p)*(X.length:Int) := by sorry
theorem step3 (q : good X p) : card X [0,1,2,3] (decode [103,112,113,123]) = ((2)*p*p)*(X.length:Int) := by sorry
theorem step4 (q : good X p) : card X [0,1,2,3,4] (decode [101,104,114,123,124,134]) = ((4)*p*p)*(X.length:Int) := by sorry
theorem step5 (q : good X p) : card X [0,1,2,3] (decode [102,103,112,113,123]) = ((4)*p)*(X.length:Int) := by sorry
theorem step6 (q : good X p) : card X [0,1,2,3,4] (decode [101,102,104,113,114,123,124,134]) = ((6)*p)*(X.length:Int) := by sorry
theorem step7 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,104,105,114,115,123,124,125,134,135]) = ((4)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step8 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,103,104,112,113,114,125,126,135,136,145,146,156]) = ((12)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step9 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,103,105,114,115,123,124,125,134,135,145]) = 0 := by sorry
theorem step10 (q : good X p) : card X [0,1,2,3,4] (decode [102,103,104,112,113,114,123,124,134]) = 0 := by sorry
theorem step11 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,103,104,112,113,115,124,126,135,136,145,146,156]) = 0 := by sorry
theorem step12 (q : good X p) : card X [0,1,2,3,4,5] (decode [103,104,105,113,114,115,123,124,125,134,135,145]) = 0 := by sorry
theorem step13 (q : good X p) : card X [0,1,2,3,4] (decode [102,104,113,114,123,124,134]) = ((8)*p)*(X.length:Int) := by sorry
theorem step14 (q : good X p) : card X [0,1,2,3,4,5] (decode [102,103,104,112,113,115,124,125,134,135,145]) = ((10)*p)*(X.length:Int) := by sorry
theorem step15 (q : good X p) : card X [0,1,2,3] (decode [101,102,103,112,113,123]) = 0 := by sorry
theorem step16 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,103,105,114,115,116,124,125,126,134,135,136,146,156]) = ((14)*p)*(X.length:Int) := by sorry
theorem step17 (q : good X p) : card X [0,1,2,3,4] (decode [103,104,113,114,123,124,134]) = ((8)*p)*(X.length:Int) := by sorry
theorem step18 (q : good X p) : card X [0,1,2,3,4,5] (decode [103,104,105,113,114,115,123,124,125,135,145]) = ((10)*p)*(X.length:Int) := by sorry
theorem step19 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,103,106,114,115,116,124,125,126,134,135,136,146,156]) = ((14)*p)*(X.length:Int) := by sorry
theorem step20 (X : List (Frame R)) : card X [0,1,2,3,4,5,6] (decode [101,102,103,112,114,126,135,136,145,146,156]) = massF X := by sorry
theorem step21 (X : List (Frame R)) : card X [0,1,2,3,4,5,6] (decode [101,102,103,112,116,126,134,135,145,146,156]) = massG X := by sorry
theorem step22 (q : good X p) : card X [0,1,2,3,4,5] (decode [103,104,113,114,115,123,124,125,135,145]) = ((4)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step23 (q : good X p) : card X [0,1,2,3,4] (decode [104,113,114,123,124,134]) = ((4)*p*p)*(X.length:Int) := by sorry
theorem step24 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,103,114,115,116,124,125,126,134,135,136,146,156]) = ((12)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step25 (X : List (Frame R)) : card X [0,1,2,3,4,5] (decode [101,102,105,113,115,124,125,134,135,145]) = massE X := by sorry
theorem step26 (q : good X p) : card X [0,1,2,3,4] (decode [103,104,112,113,114,123,124,134]) = 0 := by sorry
theorem step27 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,103,114,115,123,124,126,135,136,145,146,156]) = ((2))*massE X := by sorry
theorem step28 (q : good X p) : card X [0,1,2,3,4] (decode [101,102,113,114,123,124,134]) = ((4)*p + (2)*p*p)*(X.length:Int) := by sorry
theorem step29 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,105,112,113,124,125,134,135,145]) = ((8)*p*p)*(X.length:Int) := by sorry
theorem step30 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,103,114,115,124,125,126,134,135,136,146,156]) = ((4)*p + (10)*p*p)*(X.length:Int) := by sorry
theorem step31 (X : List (Frame R)) : card X [0,1,2,3,4,5,6] (decode [101,102,103,114,115,124,126,135,136,145,146,156]) = massH X := by sorry
theorem step32 (X : List (Frame R)) : card X [0,1,2,3,4,5,6] (decode [101,102,103,114,115,124,126,135,136,146,156]) = massI X := by sorry
theorem step33 (q : good X p) : card X [0,1,2] (decode [102,112]) = ((1)*p*p)*(X.length:Int) := by sorry
theorem step34 (q : good X p) : card X [0,1,2,3] (decode [101,102,113,123]) = ((-2)*p + (3)*p*p)*(X.length:Int) := by sorry
theorem step35 (q : good X p) : card X [0,1,2,3,4] (decode [103,104,113,114,123,124]) = ((-4)*p + (4)*p*p + (1)*p*p*p)*(X.length:Int) := by sorry
theorem step36 (q : good X p) : card X [0,1,2,3,4,5] (decode [103,105,113,115,124,125,134,145]) = ((-8)*p + (8)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step37 (q : good X p) : card X [0,1,2,3,4] (decode [101,103,114,123,124,134]) = ((-4)*p + (6)*p*p)*(X.length:Int) := by sorry
theorem step38 (q : good X p) : card X [0,1,2,3,4,5] (decode [102,103,112,114,125,134,135,145]) = ((-16)*p + (16)*p*p)*(X.length:Int) := by sorry
theorem step39 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,103,114,116,124,126,135,136,145,156]) = ((-20)*p + (22)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step40 (q : good X p) : card X [0,1,2,3,4,5] (decode [103,105,114,115,124,125,134,135,145]) = ((16)*p)*(X.length:Int) := by sorry
theorem step41 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,103,114,115,123,124,125,134,135,145]) = 0 := by sorry
theorem step42 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,102,113,115,124,125,134,135,145]) = ((16)*p)*(X.length:Int) := by sorry
theorem step43 (q : good X p) : card X [0,1,2,3,4] (decode [104,112,113,114,123,124,134]) = 0 := by sorry
theorem step44 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,103,114,116,125,126,135,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step45 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,105,112,115,123,124,134,135,145]) = ((8)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step46 (q : good X p) : card X [0,1,2,3,4,5] (decode [104,105,112,113,115,124,125,134,135,145]) = ((12)*p)*(X.length:Int) := by sorry
theorem step47 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,104,113,114,125,126,135,136,145,146,156]) = ((20)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step48 (X : List (Frame R)) : card X [0,1,2,3,4,5,6] (decode [101,102,104,113,115,124,126,135,136,145,146,156]) = massK X := by sorry
theorem step49 (q : good X p) : card X [0,1,2,3,4,5] (decode [102,104,114,115,123,125,134,135,145]) = ((8)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step50 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,104,113,115,125,126,134,136,145,146,156]) = ((10)*p + (10)*p*p)*(X.length:Int) := by sorry
theorem step51 (q : good X p) : card X [0,1,2,3,4,5] (decode [102,105,113,115,124,125,134,135,145]) = ((16)*p)*(X.length:Int) := by sorry
theorem step52 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,102,104,113,115,124,125,134,135,145]) = ((12)*p)*(X.length:Int) := by sorry
theorem step53 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,104,114,115,125,126,134,135,136,146,156]) = ((22)*p)*(X.length:Int) + massE X := by sorry
theorem step54 (q : good X p) : card X [0,1,2,3,4,5] (decode [104,105,114,115,123,124,125,134,135]) = ((8)*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step55 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,104,115,116,125,126,134,135,136,145,146]) = ((4)*p + (10)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step56 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,102,105,113,114,115,123,124,125,134,135,145]) = 0 := by sorry
theorem step57 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,105,106,113,115,116,124,125,126,134,135,136,145,146]) = massE X := by sorry
theorem step58 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,105,113,116,124,126,135,136,145,146,156]) = ((22)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step59 (q : good X p) : card X [0,1,2,3,4,5] (decode [103,104,112,113,115,124,125,134,135,145]) = ((12)*p)*(X.length:Int) := by sorry
theorem step60 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,105,114,115,123,124,125,134,135,145]) = 0 := by sorry
theorem step61 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,105,113,116,125,126,134,136,145,146,156]) = ((22)*p)*(X.length:Int) := by sorry
theorem step62 (q : good X p) : card X [0,1,2,3,4,5] (decode [104,105,113,114,115,123,124,125,134,135,145]) = 0 := by sorry
theorem step63 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,106,113,114,115,123,124,126,135,136,145,146,156]) = ((16)*p)*(X.length:Int) := by sorry
theorem step64 (q : good X p) : card X [0,1,2,3,4,5] (decode [102,105,113,114,115,123,124,125,134,135,145]) = 0 := by sorry
theorem step65 (q : good X p) : card X [0,1,2,3,4,5] (decode [102,104,105,113,114,115,123,124,125,134,135,145]) = 0 := by sorry
theorem step66 (q : good X p) : card X [0,1,2,3,4] (decode [101,102,103,104,112,113,114,123,124,134]) = 0 := by sorry
theorem step67 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,106,113,114,116,123,125,126,134,135,145,146,156]) = massE X := by sorry
theorem step68 (X : List (Frame R)) : card X [0,1,2,3,4,5,6] (decode [101,102,106,113,116,124,126,135,136,145,146,156]) = massL X := by sorry
theorem step69 (q : good X p) : card X [0,1,2,3,4,5] (decode [104,105,114,115,123,124,125,134,135,145]) = 0 := by sorry
theorem step70 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,105,115,124,125,134,135,145]) = ((8)*p*p)*(X.length:Int) := by sorry
theorem step71 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,106,115,116,125,126,134,135,136,145,146]) = ((8)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step72 (q : good X p) : card X [0,1,2,3,4] (decode [102,113,114,123,124,134]) = ((4)*p*p)*(X.length:Int) := by sorry
theorem step73 (q : good X p) : card X [0,1,2,3,4] (decode [1,102,113,114,123,124,134]) = ((2)*p)*(X.length:Int) := by sorry
theorem step74 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,102,113,124,125,134,135,145]) = ((-4)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step75 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,112,113,124,135,136,145,146,156]) = ((-8)*p + (16)*p*p)*(X.length:Int) := by sorry
theorem step76 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,113,114,115,123,124,126,135,136,145,146,156]) = ((20)*p)*(X.length:Int) := by sorry
theorem step77 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,113,114,123,125,136,145,146,156]) = ((-40)*p + (32)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step78 (q : good X p) : card X [0,1,2,3,4,5] (decode [102,103,114,115,123,124,135,145]) = ((-8)*p + (12)*p*p)*(X.length:Int) := by sorry
theorem step79 (X : List (Frame R)) : card X [0,1,2,3,4,5] (decode [1,102,103,114,115,123,124,135,145]) = massB X := by sorry
theorem step80 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,113,114,125,126,134,135,146,156]) = ((-16)*p + (30)*p*p)*(X.length:Int) + ((-2))*massB X := by sorry
theorem step81 (q : good X p) : card X [0,1,2,3,4,5] (decode [102,103,114,115,124,125,134,135,145]) = ((8)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step82 (q : good X p) : card X [0,1,2,3,4,5] (decode [1,102,103,114,115,124,125,134,135,145]) = ((2)*p)*(X.length:Int) := by sorry
theorem step83 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,113,114,125,126,135,136,145,146,156]) = ((12)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step84 (q : good X p) : card X [0,1,2,3,4,5] (decode [102,103,114,115,124,125,134,135]) = ((-4)*p + (5)*p*p*p)*(X.length:Int) := by sorry
theorem step85 (q : good X p) : card X [0,1,2,3,4] (decode [3,104,113,114,123,124]) = ((-2)*p + (2)*p*p)*(X.length:Int) := by sorry
theorem step86 (q : good X p) : card X [0,1,2,3] (decode [1,102,113,123]) = ((-1)*p + (1)*p*p)*(X.length:Int) := by sorry
theorem step87 (q : good X p) : card X [0,1,2,3,4,5] (decode [1,102,103,114,115,124,125,134,135]) = ((-3)*p + (3)*p*p)*(X.length:Int) := by sorry
theorem step88 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,113,114,125,126,135,136,145,146]) = ((-2)*p + (10)*p*p*p)*(X.length:Int) := by sorry
theorem step89 (q : good X p) : card X [0,1,2,3,4,5] (decode [102,104,113,115,124,125,134,135,145]) = ((16)*p)*(X.length:Int) := by sorry
theorem step90 (X : List (Frame R)) : card X [0,1,2,3,4,5] (decode [1,102,104,113,115,124,125,134,135,145]) = massC X := by sorry
theorem step91 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,113,115,124,126,135,136,145,146,156]) = ((32)*p)*(X.length:Int) + ((-2))*massC X := by sorry
theorem step92 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,113,115,125,126,134,136,145,146,156]) = ((4)*p + (14)*p*p)*(X.length:Int) := by sorry
theorem step93 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,113,116,124,126,135,136,145,146,156]) = ((20)*p + (6)*p*p)*(X.length:Int) := by sorry
theorem step94 (q : good X p) : card X [0,1,2,3,4,5] (decode [102,113,115,124,125,134,135,145]) = ((8)*p*p)*(X.length:Int) := by sorry
theorem step95 (q : good X p) : card X [0,1,2,3,4,5] (decode [1,102,113,115,124,125,134,135,145]) = ((8)*p)*(X.length:Int) := by sorry
theorem step96 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,113,124,126,135,136,145,146,156]) = ((-16)*p + (22)*p*p)*(X.length:Int) := by sorry
theorem step97 (q : good X p) : card X [0,1,2,3,4,5] (decode [102,113,124,125,134,135,145]) = ((4)*p*p*p)*(X.length:Int) := by sorry
theorem step98 (q : good X p) : card X [0,1,2,3,4,5] (decode [1,102,113,124,125,134,135,145]) = ((-2)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step99 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,113,124,135,136,145,146,156]) = ((4)*p + (-4)*p*p + (10)*p*p*p)*(X.length:Int) := by sorry
theorem step100 (q : good X p) : card X [0,1,2,3] (decode [102,113,123]) = ((1)*p*p*p)*(X.length:Int) := by sorry
theorem step101 (q : good X p) : card X [0,1,2,3,4] (decode [102,113,124,134]) = ((1)*p*p*p*p)*(X.length:Int) := by sorry
theorem step102 (q : good X p) : card X [0,1,2,3,4] (decode [1,102,113,124,134]) = ((1)*p + (-1)*p*p + (1)*p*p*p)*(X.length:Int) := by sorry
theorem step103 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,102,113,124,135,145]) = ((-2)*p + (1)*p*p*p + (2)*p*p*p*p)*(X.length:Int) := by sorry
theorem step104 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,113,125,136,145,146,156]) = ((-4)*p + (2)*p*p*p + (4)*p*p*p*p)*(X.length:Int) := by sorry
theorem step105 (q : good X p) : card X [0,1,2,3,4] (decode [101,102,113,124,134]) = ((2)*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step106 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,102,114,125,134,135,145]) = ((4)*p + (4)*p*p*p)*(X.length:Int) := by sorry
theorem step107 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,114,126,135,136,145,146,156]) = ((8)*p + (8)*p*p*p)*(X.length:Int) := by sorry
theorem step108 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,115,116,125,126,134,135,136,145,146]) = ((8)*p + (6)*p*p*p)*(X.length:Int) := by sorry
theorem step109 (q : good X p) : card X [0,1,2,3,4,5] (decode [105,112,113,124,135,145]) = ((2)*p*p + (2)*p*p*p*p)*(X.length:Int) := by sorry
theorem step110 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,115,126,134,135,146,156]) = ((-4)*p + (6)*p*p + (-4)*p*p*p + (6)*p*p*p*p)*(X.length:Int) := by sorry
theorem step111 (q : good X p) : card X [0,1,2,3,4,5] (decode [105,112,113,124,125,134,135,145]) = ((4)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step112 (q : good X p) : card X [0,1,2,3,4,5] (decode [1,105,112,113,124,125,134,135,145]) = ((2)*p*p)*(X.length:Int) := by sorry
theorem step113 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,116,123,124,135,136,145,146,156]) = ((10)*p*p + (4)*p*p*p)*(X.length:Int) := by sorry
theorem step114 (q : good X p) : card X [0,1,2,3,4,5] (decode [105,112,115,123,124,134,135,145]) = ((4)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step115 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,102,116,123,126,134,135,145,146,156]) = ((-8)*p + (8)*p*p + (6)*p*p*p)*(X.length:Int) := by sorry
theorem step116 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,103,104,115,116,123,124,126,135,136,145,146,156]) = ((16)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step117 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,103,104,115,116,123,125,126,134,136,145,146,156]) = ((18)*p)*(X.length:Int) := by sorry
theorem step118 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,103,106,114,116,123,124,125,135,136,145,146,156]) = massE X := by sorry
theorem step119 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,103,106,114,116,123,125,126,134,135,145,146,156]) = ((20)*p)*(X.length:Int) := by sorry
theorem step120 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,103,114,115,123,124,126,135,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step121 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,103,114,115,124,125,126,134,135,136,146,156]) = ((-4)*p + (14)*p*p)*(X.length:Int) := by sorry
theorem step122 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,103,114,123,125,136,145,146,156]) = ((16)*p + (-16)*p*p + (14)*p*p*p)*(X.length:Int) := by sorry
theorem step123 (q : good X p) : card X [0,1,2,3,4] (decode [104,112,113,124,134]) = ((-2)*p*p + (3)*p*p*p)*(X.length:Int) := by sorry
theorem step124 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,104,115,123,124,135,145]) = ((4)*p + (-12)*p*p + (9)*p*p*p)*(X.length:Int) := by sorry
theorem step125 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,103,114,125,126,134,135,146,156]) = ((8)*p + (-24)*p*p + (18)*p*p*p)*(X.length:Int) := by sorry
theorem step126 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,103,114,125,126,135,136,145,146,156]) = ((-8)*p + (16)*p*p)*(X.length:Int) := by sorry
theorem step127 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,104,115,124,125,134,135]) = ((4)*p + (-4)*p*p + (6)*p*p*p)*(X.length:Int) := by sorry
theorem step128 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,103,114,125,126,135,136,145,146]) = ((4)*p + (-6)*p*p + (8)*p*p*p + (2)*p*p*p*p)*(X.length:Int) := by sorry
theorem step129 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,103,115,124,125,134,135,145]) = ((-8)*p + (12)*p*p)*(X.length:Int) := by sorry
theorem step130 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,103,115,124,126,135,136,145,146,156]) = ((-16)*p + (24)*p*p)*(X.length:Int) := by sorry
theorem step131 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,103,115,125,126,134,136,145,146,156]) = ((-8)*p + (16)*p*p)*(X.length:Int) := by sorry
theorem step132 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,103,116,124,126,135,136,145,146,156]) = ((-16)*p + (24)*p*p)*(X.length:Int) := by sorry
theorem step133 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,105,115,123,124,125,134,135,145]) = 0 := by sorry
theorem step134 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,105,114,115,123,124,126,135,136,146,156]) = ((2))*massE X := by sorry
theorem step135 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,105,114,116,123,124,125,135,136,146,156]) = ((22)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step136 (X : List (Frame R)) : card X [0,1,2,3,4,5] (decode [101,102,103,112,114,125,134,135,145]) = massD X := by sorry
theorem step137 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,105,114,116,124,125,126,134,135,136,156]) = ((16)*p)*(X.length:Int) + massD X := by sorry
theorem step138 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,105,115,116,123,124,126,135,136,145,146,156]) = ((18)*p)*(X.length:Int) := by sorry
theorem step139 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,105,115,116,124,125,126,134,135,136,146,156]) = ((20)*p)*(X.length:Int) := by sorry
theorem step140 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,106,115,116,123,124,126,135,136,145,146,156]) = ((18)*p)*(X.length:Int) := by sorry
theorem step141 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,106,115,116,124,125,126,134,135,136,146,156]) = massE X := by sorry
theorem step142 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,115,116,123,124,126,135,136,145,146,156]) = ((12)*p + (6)*p*p)*(X.length:Int) := by sorry
theorem step143 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,115,116,124,125,126,134,135,136,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step144 (q : good X p) : card X [0,1,2,3,4,5] (decode [104,112,113,115,124,125,134,135,145]) = ((6)*p*p)*(X.length:Int) := by sorry
theorem step145 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,115,123,124,126,135,136,145,146,156]) = ((-12)*p + (18)*p*p)*(X.length:Int) := by sorry
theorem step146 (q : good X p) : card X [0,1,2,3,4,5] (decode [3,104,113,114,115,123,124,125,135,145]) = ((2)*p)*(X.length:Int) := by sorry
theorem step147 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,115,124,125,126,134,135,136,146,156]) = ((-4)*p + (12)*p*p)*(X.length:Int) := by sorry
theorem step148 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,115,124,126,135,136,145,146,156]) = ((-16)*p + (24)*p*p)*(X.length:Int) := by sorry
theorem step149 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,115,124,126,135,136,146,156]) = ((8)*p + (8)*p*p*p)*(X.length:Int) := by sorry
theorem step150 (q : good X p) : card X [0,1,2,3,4,5] (decode [105,112,114,125,134,135,145]) = ((-4)*p*p + (6)*p*p*p)*(X.length:Int) := by sorry
theorem step151 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,116,123,125,136,145,146,156]) = ((8)*p + (-24)*p*p + (18)*p*p*p)*(X.length:Int) := by sorry
theorem step152 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,104,116,124,125,135,136,146,156]) = ((8)*p + (-24)*p*p + (18)*p*p*p)*(X.length:Int) := by sorry
theorem step153 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,105,106,115,116,124,125,126,134,135,136,145,146]) = ((4)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step154 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,105,112,113,124,126,135,136,145,146,156]) = ((32)*p)*(X.length:Int) := by sorry
theorem step155 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,105,112,115,123,126,134,136,145,146,156]) = ((32)*p)*(X.length:Int) := by sorry
theorem step156 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,105,112,116,123,124,135,136,145,146,156]) = ((-12)*p + (22)*p*p)*(X.length:Int) := by sorry
theorem step157 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,105,112,116,123,125,134,136,145,146,156]) = ((-8)*p + (16)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step158 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,105,112,116,123,126,134,135,145,146,156]) = ((4)*p + (14)*p*p)*(X.length:Int) := by sorry
theorem step159 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,105,112,116,125,126,134,135,136,145,146]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step160 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,105,115,116,123,124,125,134,136,146,156]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step161 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,105,115,116,123,124,126,135,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step162 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,105,115,116,123,124,126,135,136,145,146]) = ((16)*p*p)*(X.length:Int) := by sorry
theorem step163 (q : good X p) : card X [0,1,2,3,4,5] (decode [105,112,113,115,124,125,134,135,145]) = ((6)*p*p)*(X.length:Int) := by sorry
theorem step164 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,105,116,123,124,126,135,136,145,146,156]) = ((-12)*p + (18)*p*p)*(X.length:Int) := by sorry
theorem step165 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,105,116,123,124,135,136,145,146,156]) = ((-8)*p + (8)*p*p + (6)*p*p*p)*(X.length:Int) := by sorry
theorem step166 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,105,116,123,125,134,136,145,146,156]) = ((-8)*p + (8)*p*p + (6)*p*p*p)*(X.length:Int) := by sorry
theorem step167 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,106,112,113,124,126,135,136,145,146,156]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step168 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,106,112,116,123,124,135,136,145,146,156]) = ((16)*p*p)*(X.length:Int) := by sorry
theorem step169 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,106,112,116,123,126,134,135,145,146,156]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step170 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,106,114,115,123,124,126,135,136,145,146,156]) = ((12)*p + (6)*p*p)*(X.length:Int) := by sorry
theorem step171 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,106,114,115,124,125,126,134,135,136,146,156]) = ((-4)*p + (14)*p*p)*(X.length:Int) := by sorry
theorem step172 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,106,114,116,123,124,125,135,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step173 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,106,114,116,124,125,126,134,135,136,145,156]) = ((8)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step174 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [101,106,115,116,123,124,126,135,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step175 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,102,103,114,115,124,125,134,135,145]) = ((12)*p + (2)*p*p)*(X.length:Int) := by sorry
theorem step176 (q : good X p) : card X [0,1,2,3,4] (decode [104,114,123,124,134]) = ((2)*p*p*p)*(X.length:Int) := by sorry
theorem step177 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,104,112,113,114,125,126,135,136,145,146,156]) = ((24)*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step178 (q : good X p) : card X [0,1,2,3,4,5] (decode [103,105,114,115,123,124,125,134,135,145]) = 0 := by sorry
theorem step179 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,104,112,113,115,124,126,135,136,145,146,156]) = ((18)*p)*(X.length:Int) := by sorry
theorem step180 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,104,112,115,116,123,124,135,136,145,146,156]) = ((16)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step181 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,104,112,115,116,123,125,134,136,145,146,156]) = massE X := by sorry
theorem step182 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,105,114,115,116,124,125,126,134,135,136,146,156]) = ((16)*p)*(X.length:Int) := by sorry
theorem step183 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,106,114,115,116,124,125,126,134,135,136,146,156]) = ((16)*p)*(X.length:Int) := by sorry
theorem step184 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,112,114,126,135,136,145,146,156]) = ((-24)*p + (24)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step185 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,112,116,124,135,136,145,146,156]) = ((-24)*p + (24)*p*p)*(X.length:Int) := by sorry
theorem step186 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,112,116,126,134,135,145,146,156]) = ((-8)*p + (16)*p*p)*(X.length:Int) := by sorry
theorem step187 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,114,115,116,124,125,126,134,135,136,146,156]) = ((8)*p + (6)*p*p)*(X.length:Int) := by sorry
theorem step188 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,114,115,123,124,126,135,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step189 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,114,115,124,125,126,134,135,136,146,156]) = ((8)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step190 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,114,115,124,126,135,136,145,146,156]) = ((32)*p)*(X.length:Int) := by sorry
theorem step191 (q : good X p) : card X [0,1,2,3,4,5] (decode [103,104,113,115,124,125,135,145]) = ((-8)*p + (12)*p*p)*(X.length:Int) := by sorry
theorem step192 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,114,115,124,126,135,136,146,156]) = ((-24)*p + (24)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step193 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,114,116,123,125,136,145,146,156]) = ((-16)*p + (24)*p*p)*(X.length:Int) := by sorry
theorem step194 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,114,116,124,125,135,136,146,156]) = ((-32)*p + (32)*p*p)*(X.length:Int) := by sorry
theorem step195 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,114,116,124,126,135,136,145,156]) = ((-24)*p + (16)*p*p + (6)*p*p*p)*(X.length:Int) := by sorry
theorem step196 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,114,116,125,126,135,136,145,146,156]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step197 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,114,116,125,126,135,136,145,146]) = ((-8)*p + (10)*p*p*p)*(X.length:Int) := by sorry
theorem step198 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,103,115,116,124,126,135,136,145,146,156]) = ((32)*p)*(X.length:Int) := by sorry
theorem step199 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,104,113,114,125,126,135,136,145,146,156]) = ((8)*p + (8)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step200 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,104,113,115,124,126,135,136,145,146,156]) = ((32)*p)*(X.length:Int) := by sorry
theorem step201 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,104,113,115,125,126,134,136,145,146,156]) = ((8)*p + (8)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step202 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,104,114,115,123,126,135,136,145,146,156]) = ((32)*p)*(X.length:Int) := by sorry
theorem step203 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,104,114,115,125,126,134,135,136,146,156]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step204 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,104,115,116,123,124,135,136,145,146,156]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step205 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,104,115,116,123,125,134,136,145,146,156]) = ((16)*p*p)*(X.length:Int) := by sorry
theorem step206 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,104,115,116,124,125,134,135,136,146,156]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step207 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,104,115,116,125,126,134,135,136,145,146]) = ((8)*p + (6)*p*p*p)*(X.length:Int) := by sorry
theorem step208 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,105,106,113,115,116,123,124,125,134,136,145,146,156]) = ((16)*p)*(X.length:Int) := by sorry
theorem step209 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,105,106,113,115,116,124,125,126,134,135,136,145,146]) = ((18)*p)*(X.length:Int) := by sorry
theorem step210 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,105,113,116,124,126,135,136,145,146,156]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step211 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,105,113,116,125,126,134,136,145,146,156]) = ((32)*p)*(X.length:Int) := by sorry
theorem step212 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,105,115,116,123,126,134,136,145,146,156]) = ((32)*p)*(X.length:Int) := by sorry
theorem step213 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,106,113,114,115,123,124,126,135,136,145,146,156]) = ((20)*p)*(X.length:Int) := by sorry
theorem step214 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,106,113,114,116,123,124,125,135,136,145,146,156]) = ((8)*p + (6)*p*p)*(X.length:Int) := by sorry
theorem step215 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,106,113,114,116,123,125,126,134,135,145,146,156]) = ((20)*p)*(X.length:Int) := by sorry
theorem step216 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,106,113,116,123,124,135,145,146,156]) = ((-48)*p + (40)*p*p)*(X.length:Int) := by sorry
theorem step217 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,106,113,116,124,125,134,136,145,156]) = ((-32)*p + (32)*p*p)*(X.length:Int) := by sorry
theorem step218 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,106,113,116,124,125,135,136,145,146,156]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step219 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,106,113,116,124,126,135,136,145,146,156]) = ((32)*p)*(X.length:Int) := by sorry
theorem step220 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,106,115,116,123,125,134,136,145,146,156]) = ((16)*p*p)*(X.length:Int) := by sorry
theorem step221 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [102,106,115,116,123,126,134,135,145,146,156]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step222 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,102,103,104,112,113,115,124,125,134,135,145]) = ((8)*p)*(X.length:Int) := by sorry
theorem step223 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,105,106,113,114,115,116,123,124,125,126,134,135,146,156]) = ((12)*p)*(X.length:Int) := by sorry
theorem step224 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,105,113,114,116,123,125,126,136,145,146,156]) = massE X := by sorry
theorem step225 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,105,114,115,116,124,125,126,134,135,136,146,156]) = ((18)*p)*(X.length:Int) := by sorry
theorem step226 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,106,113,114,116,123,125,126,135,145,146,156]) = ((20)*p)*(X.length:Int) := by sorry
theorem step227 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,106,113,115,116,124,125,126,134,135,146,156]) = ((20)*p)*(X.length:Int) := by sorry
theorem step228 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,112,113,114,125,126,135,136,145,146,156]) = ((16)*p + (4)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step229 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,112,113,115,124,126,135,136,145,146,156]) = ((12)*p + (6)*p*p)*(X.length:Int) := by sorry
theorem step230 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,112,113,115,125,126,134,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step231 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,112,115,116,125,126,134,135,136,145,146]) = ((8)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step232 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,113,114,115,123,125,126,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step233 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,113,115,116,123,125,126,134,145,146,156]) = ((24)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step234 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,113,115,116,124,125,126,134,135,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step235 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,113,115,116,124,125,126,135,136,145,146]) = ((-4)*p + (14)*p*p)*(X.length:Int) := by sorry
theorem step236 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,113,115,124,126,135,136,145,146,156]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step237 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,113,115,124,126,135,146,156]) = ((8)*p + (8)*p*p*p)*(X.length:Int) := by sorry
theorem step238 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,113,115,124,126,136,145,156]) = ((16)*p + (-24)*p*p + (18)*p*p*p)*(X.length:Int) := by sorry
theorem step239 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,113,115,125,126,136,145,146,156]) = ((-32)*p + (32)*p*p)*(X.length:Int) := by sorry
theorem step240 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,113,116,125,126,136,145,146,156]) = ((-16)*p + (24)*p*p)*(X.length:Int) := by sorry
theorem step241 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,114,116,125,126,135,136,145,146,156]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step242 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,115,116,123,124,126,135,136,145,146,156]) = ((8)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step243 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,104,115,116,123,125,126,134,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step244 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,105,113,116,124,125,136,145,146,156]) = ((-16)*p + (24)*p*p)*(X.length:Int) := by sorry
theorem step245 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,105,114,115,116,124,125,126,134,135,136,146,156]) = ((20)*p)*(X.length:Int) := by sorry
theorem step246 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,105,114,116,125,126,134,135,146,156]) = ((-16)*p + (24)*p*p)*(X.length:Int) := by sorry
theorem step247 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,105,114,116,125,126,134,136,145,156]) = ((-8)*p + (10)*p*p*p)*(X.length:Int) := by sorry
theorem step248 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,106,114,115,116,124,125,126,134,135,136,146,156]) = ((20)*p)*(X.length:Int) := by sorry
theorem step249 (q : good X p) : card X [0,1,2,3,4,5] (decode [103,104,113,115,124,125,134,135,145]) = ((16)*p)*(X.length:Int) := by sorry
theorem step250 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,106,114,115,124,126,135,136,145,146,156]) = ((32)*p)*(X.length:Int) := by sorry
theorem step251 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,106,114,116,123,124,125,135,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step252 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [103,106,114,116,123,125,126,134,135,145,146,156]) = ((8)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step253 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [104,105,106,112,113,114,115,124,125,126,134,135,136,146,156]) = ((14)*p)*(X.length:Int) := by sorry
theorem step254 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [104,105,112,113,116,124,126,135,136,145,146,156]) = ((2))*massE X := by sorry
theorem step255 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [104,105,112,114,116,125,126,134,135,136,146,156]) = ((2))*massE X := by sorry
theorem step256 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [104,105,114,116,123,124,125,135,136,146,156]) = ((16)*p*p)*(X.length:Int) := by sorry
theorem step257 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [104,105,114,116,123,125,126,135,136,145,146]) = ((16)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step258 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [104,105,115,116,123,124,126,135,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step259 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [104,106,112,113,114,125,126,135,136,145,146,156]) = ((24)*p + (4)*p*p)*(X.length:Int) := by sorry
theorem step260 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [104,106,112,113,115,124,126,135,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step261 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [104,106,112,113,116,124,125,135,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step262 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [104,106,112,114,115,125,126,134,135,136,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step263 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [104,106,112,114,116,125,126,134,135,136,145,156]) = ((8)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step264 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [104,106,112,115,116,125,126,134,135,136,145,146]) = ((8)*p + (8)*p*p)*(X.length:Int) := by sorry
theorem step265 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [104,106,115,116,123,124,126,135,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step266 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [105,106,112,113,114,115,123,124,126,135,136,145,146,156]) = ((16)*p)*(X.length:Int) := by sorry
theorem step267 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [105,106,112,113,114,123,125,136,145,146,156]) = ((2))*massD X := by sorry
theorem step268 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [105,106,112,113,115,116,124,125,126,134,135,136,145,146]) = ((4)*p + (6)*p*p)*(X.length:Int) := by sorry
theorem step269 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [105,106,112,113,115,124,125,134,136,146,156]) = ((2))*massD X := by sorry
theorem step270 (q : good X p) : card X [0,1,2,3] (decode [103,113,123]) = ((1)*p*p*p)*(X.length:Int) := by sorry
theorem step271 (q : good X p) : card X [0,1,2,3,4,5] (decode [101,102,103,114,115,124,125,134,135]) = ((-10)*p + (9)*p*p + (2)*p*p*p)*(X.length:Int) := by sorry
theorem step272 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [105,106,112,113,115,124,126,134,136,145,156]) = ((-20)*p + (18)*p*p + (4)*p*p*p)*(X.length:Int) := by sorry
theorem step273 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [105,106,112,113,115,124,126,135,136,145,146,156]) = ((24)*p)*(X.length:Int) := by sorry
theorem step274 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [105,106,112,113,115,124,126,135,136,145,146]) = ((-16)*p + (8)*p*p)*(X.length:Int) + ((2))*massD X := by sorry
theorem step275 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [105,106,112,113,116,124,126,135,136,145,146,156]) = ((2))*massE X := by sorry
theorem step276 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [105,106,113,114,115,123,124,126,135,136,145,146,156]) = ((20)*p)*(X.length:Int) := by sorry
theorem step277 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [105,106,113,114,115,123,125,126,134,136,145,146,156]) = ((20)*p)*(X.length:Int) := by sorry
theorem step278 (q : good X p) : card X [0,1,2,3,4,5,6] (decode [105,106,113,115,116,124,125,126,134,135,136,145,146]) = ((4)*p + (8)*p*p)*(X.length:Int) := by sorry
end Strip
end
