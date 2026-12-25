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
-- Completion
open Lean.Grind Cuts Strata
open scoped Classical
namespace Completion
variable {R : Type} [CommRing R]
def wrap (b : List R) : List R :=
  let t := M b
  (-(t.a*t.b)) :: (b++[t.a*t.c])
variable {p : Nat} [NeZero p]
def accept (b : List (Fin p)) := decide (K b = 1 ∨ K b = -1)
def middles (p : Nat) [NeZero p] (k : Nat) := (words p k).filter accept
end Completion
end
section
-- Masks
open Cuts Strata Completion Diagonals Arcs Sieve
open scoped Classical
namespace Masks
abbrev D := Nat × Nat
def pack (f : D → Bool) : List D → Nat
  | [] => 0
  | d::ds => 2*pack f ds + (if f d then 1 else 0)
variable {p : Nat} [NeZero p]
def code (k : Nat) (b : List (Fin p)) :=
  pack (fun d => accept ((b.drop d.1).take (d.2-d.1-1))) (testList (k+2))
def scan (p : Nat) [NeZero p] (k : Nat) :=
  (middles p k).map (code k)
def ways (A : List Nat) (b : Nat) :=
  if b=0 then 0 else (A.filter (fun a => (a &&& b) == 0)).length
def counts (A B : List Nat) :=
  (B.length,(B.filter (fun b => b != 0)).length,(B.map (ways A)).sum)
end Masks
end
section
-- Census
open Cuts Strata Arcs Completion Diagonals Masks Sieve Labelled
open scoped Classical
namespace Census
variable {p : Nat} [NeZero p]
noncomputable def mask (k : Nat) (w : List (Fin p)) := pack (flag w) (testList (k+2))
noncomputable def raw (p : Nat) [NeZero p] (n : Nat) :=
  ((solutions p n).length,((solutions p n).filter rr).length,
    ((solutions (2*p) n).filter (oc p)).length)
end Census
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
-- PrismWalk
open Lean.Grind Cuts Rim Prism Anchors Arcs
namespace PrismWalk
abbrev S := List (Nat × Nat)
def s0 : S := [(0,2),(1,4),(3,5)]
def s1 : S := [(1,3),(0,4),(2,5)]
def s2 : S := [(0,3),(2,4),(1,5)]
variable {R : Type} [Field R]
def tour (P : Mat R) (q : Quad R) : List (Vec R) :=
  [q.1,q.2.2.2,q.2.2.1,q.2.1,bot P,top P]
end PrismWalk
end
section
-- PrismCount
open Lean.Grind Cuts Rim Prism Bases Placements Anchors Arcs PrismWalk Strata Labelled Residues
open scoped Classical
namespace PrismCount
variable {R : Type} [Field R]
variable {p : Nat} [NeZero p]
def value (p : Nat) [NeZero p] : Int :=
  2*(((List.finRange p).filter (fun x => decide (x*x-x+2=0))).length:Int)
noncomputable def character (p : Nat) [NeZero p] : Int :=
  if (-7:Fin p)=0 then 0 else if ∃ x : Fin p, x*x= -7 then 1 else -1
def number (m : Nat) [NeZero m] (s : S) : Int :=
  ((words m 6).filter (fun w =>
    let t := M w
    decide ((t.a=1 ∨ t.a= -1) ∧ t.b=0 ∧ t.c=0 ∧ t.d=t.a) &&
    s.all (fun d => let x := K (middle w d); decide (x=1 ∨ x= -1)))).length
end PrismCount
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
-- Batches
open Lean.Grind Cuts Strata Sieve Embeddings Diagonals Labelled Arcs
open scoped Classical
namespace Batches
abbrev Witness := Nat × List Nat × List Nat
abbrev Row := Graph × Int × Int × List Witness
def select (k : Nat) : Graph → Graph
  | [] => []
  | d::t => if k.testBit t.length then d::select k t else select k t
def cuts (n k : Nat) := select k (testList n)
def binary (n : Nat) :=
  (words 2 n).filter fun w =>
    let t := M w
    decide ((t.a=1 ∨ t.a= -1) ∧ t.b=0 ∧ t.c=0 ∧ t.d=t.a)
def compatible (B : List (List (Fin 2))) (s : Graph) : Int :=
  (B.filter fun w => s.all fun d =>
    let x := K (middle w d)
    decide (x=1 ∨ x= -1)).length
def test (n : Nat) (t : Graph) (r : Int) (u : Witness) :=
  let s := cuts n u.1
  decide (s≠[] ∧ -alt s=r) && Relabel.check n s t u.2.1 u.2.2
def check (n : Nat) (B : List (List (Fin 2))) (row : Row) :=
  let (t,a,b,us) := row
  match us with
  | [] => false
  | u::_ =>
    let s := cuts n u.1
    let r := -alt s
    let c := compatible B s
    decide (a=(us.length:Int)*r ∧ b=a*((B.length:Int)-c)) &&
      us.all (test n t r)
def keys (row : Row) := row.2.2.2.map Prod.fst
def mask : List Nat → Nat
  | [] => 0
  | i::l => 2^i ||| mask l
end Batches
end
section
-- Weights
open Lean.Grind Cuts Strata Sieve Embeddings Diagonals Labelled Arcs Batches GraphMass
open scoped Classical
namespace Weights
variable {p : Nat} [NeZero p]
noncomputable def term (p : Nat) [NeZero p] (n : Nat) (o : Bool) (s : Graph) : Int :=
  (if o then -alt s*((solutions 2 n).length-allow 2 n s)
      else if s=[] then 0 else -alt s)*allow p n s
def coeff (o : Bool) (row : Row) := if o then row.2.2.1 else row.2.1
noncomputable def tabulate (p : Nat) [NeZero p] (n : Nat) (o : Bool) (rows : List Row) :=
  total rows (fun r => coeff o r * H (Fin p) n r.1)
end Weights
end
section
-- HexData
open Batches Embeddings Diagonals Sieve
namespace HexData
def words2 : List (List (Fin 2)) := [[0,0,0,0,0,0],[0,0,0,1,0,1],[0,0,1,0,1,0],[0,1,0,0,0,1],[0,1,0,1,0,0],[0,1,1,0,1,1],[1,0,0,0,1,0],[1,0,1,0,0,0],[1,0,1,1,0,1],[1,1,0,1,1,0],[1,1,1,1,1,1]]
def row0 : Row := ([(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],1,11,[(511,[0,1,2,3,4,5],[0,1,2,3,4,5])])
def row1 : Row := ([(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-4,-40,[(238,[0,1,5,2,4,3],[0,1,3,5,4,2]),(365,[0,1,2,5,4,3],[0,1,2,5,4,3]),(371,[0,1,2,5,3,4],[0,1,2,4,5,3]),(413,[0,1,2,4,5,3],[0,1,2,5,3,4])])
def row2 : Row := ([(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)],3,27,[(98,[0,3,5,4,1,2],[0,4,5,1,3,2]),(140,[0,1,4,3,5,2],[0,1,5,3,2,4]),(273,[0,1,2,5,4,3],[0,1,2,5,4,3])])
def row3 : Row := ([(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],15,165,[(107,[0,1,4,5,2,3],[0,1,4,5,2,3]),(155,[0,1,4,2,5,3],[0,1,3,5,2,4]),(158,[0,2,4,1,5,3],[0,3,1,5,2,4]),(173,[2,0,1,4,5,3],[1,2,0,5,3,4]),(179,[2,0,1,4,3,5],[1,2,0,4,3,5]),(182,[4,2,0,1,5,3],[2,3,1,5,0,4]),(218,[0,2,4,3,5,1],[0,5,1,3,2,4]),(242,[4,2,0,3,5,1],[2,5,1,3,0,4]),(309,[2,3,0,1,4,5],[2,3,0,1,4,5]),(345,[0,2,3,4,5,1],[0,5,1,2,3,4]),(358,[4,2,3,0,1,5],[3,4,1,2,0,5]),(403,[2,0,3,4,1,5],[1,4,0,2,3,5]),(406,[2,4,3,0,1,5],[3,4,0,2,1,5]),(460,[4,5,2,3,0,1],[4,5,2,3,0,1]),(466,[4,2,5,3,0,1],[4,5,1,3,0,2])])
def row4 : Row := ([(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-6,-54,[(147,[1,0,2,4,3,5],[1,0,2,4,3,5]),(150,[1,4,2,0,3,5],[3,0,2,4,1,5]),(154,[0,1,4,2,5,3],[0,1,3,5,2,4]),(178,[4,1,0,2,5,3],[2,1,3,5,0,4]),(210,[1,4,2,5,3,0],[5,0,2,4,1,3]),(402,[4,1,5,2,0,3],[4,1,3,5,0,2])])
def row5 : Row := ([(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)],1,4,[(146,[0,1,4,2,5,3],[0,1,3,5,2,4])])
def row6 : Row := ([(0,1),(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],18,198,[(191,[0,1,3,2,4,5],[0,1,3,2,4,5]),(239,[0,1,3,4,2,5],[0,1,4,2,3,5]),(251,[0,1,3,4,5,2],[0,1,5,2,3,4]),(254,[0,4,3,1,5,2],[0,3,5,2,1,4]),(367,[0,1,4,3,2,5],[0,1,4,3,2,5]),(375,[0,4,1,3,2,5],[0,2,4,3,1,5]),(379,[0,1,4,3,5,2],[0,1,5,3,2,4]),(381,[0,4,1,3,5,2],[0,2,5,3,1,4]),(415,[0,1,4,2,3,5],[0,1,3,4,2,5]),(439,[4,0,1,3,2,5],[1,2,4,3,0,5]),(445,[4,0,1,3,5,2],[1,2,5,3,0,4]),(475,[0,1,4,5,3,2],[0,1,5,4,2,3]),(477,[0,4,1,5,3,2],[0,2,5,4,1,3]),(478,[0,4,5,1,3,2],[0,3,5,4,1,2]),(493,[4,0,1,5,3,2],[1,2,5,4,0,3]),(494,[4,0,5,1,3,2],[1,3,5,4,0,2]),(499,[4,0,1,5,2,3],[1,2,4,5,0,3]),(502,[4,5,0,1,3,2],[2,3,5,4,0,1])])
def row7 : Row := ([(0,1),(0,2),(0,4),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-30,-300,[(45,[2,0,1,3,5,4],[1,2,0,3,5,4]),(51,[2,0,1,3,4,5],[1,2,0,3,4,5]),(99,[0,1,3,5,2,4],[0,1,4,2,5,3]),(102,[3,4,2,0,1,5],[3,4,2,0,1,5]),(105,[0,1,3,5,4,2],[0,1,5,2,4,3]),(106,[0,1,5,3,4,2],[0,1,5,3,4,2]),(114,[3,4,0,2,5,1],[2,5,3,0,1,4]),(141,[2,0,1,5,3,4],[1,2,0,4,5,3]),(142,[0,2,5,1,3,4],[0,3,1,4,5,2]),(153,[0,1,3,4,5,2],[0,1,5,2,3,4]),(156,[0,4,3,1,5,2],[0,3,5,2,1,4]),(166,[5,2,0,1,3,4],[2,3,1,4,5,0]),(172,[4,0,1,3,5,2],[1,2,5,3,0,4]),(202,[0,2,5,4,3,1],[0,5,1,4,3,2]),(204,[3,5,2,4,0,1],[4,5,2,0,3,1]),(226,[5,2,0,4,3,1],[2,5,1,4,3,0]),(275,[2,0,4,3,1,5],[1,4,0,3,2,5]),(277,[2,4,0,1,3,5],[2,3,0,4,1,5]),(281,[0,2,4,3,5,1],[0,5,1,3,2,4]),(293,[4,2,0,1,3,5],[2,3,1,4,0,5]),(305,[4,2,0,1,5,3],[2,3,1,5,0,4]),(329,[0,2,4,5,3,1],[0,5,1,4,2,3]),(332,[3,5,4,2,0,1],[4,5,3,0,2,1]),(337,[0,4,2,5,3,1],[0,5,2,4,1,3]),(338,[3,4,5,2,0,1],[4,5,3,0,1,2]),(354,[5,2,4,0,1,3],[3,4,1,5,2,0]),(356,[5,4,2,0,1,3],[3,4,2,5,1,0]),(396,[5,3,4,2,0,1],[4,5,3,1,2,0]),(401,[4,0,2,5,1,3],[1,4,2,5,0,3]),(404,[4,5,2,0,1,3],[3,4,2,5,0,1])])
def row8 : Row := ([(0,1),(0,2),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-42,-462,[(111,[0,1,3,4,2,5],[0,1,4,2,3,5]),(123,[0,1,3,4,5,2],[0,1,5,2,3,4]),(159,[0,1,3,2,4,5],[0,1,3,2,4,5]),(175,[1,0,2,3,4,5],[1,0,2,3,4,5]),(183,[3,1,0,2,4,5],[2,1,3,0,4,5]),(187,[1,0,2,3,5,4],[1,0,2,3,5,4]),(189,[3,1,0,2,5,4],[2,1,3,0,5,4]),(190,[1,3,2,0,5,4],[3,0,2,1,5,4]),(219,[0,1,3,5,4,2],[0,1,5,2,4,3]),(222,[0,5,3,1,4,2],[0,3,5,2,4,1]),(235,[1,0,2,5,3,4],[1,0,2,4,5,3]),(237,[3,1,0,5,2,4],[2,1,4,0,5,3]),(243,[3,1,0,5,4,2],[2,1,5,0,4,3]),(246,[3,5,0,1,4,2],[2,3,5,0,4,1]),(250,[1,3,2,4,5,0],[5,0,2,1,3,4]),(311,[3,4,1,0,2,5],[3,2,4,0,1,5]),(317,[3,4,1,0,5,2],[3,2,5,0,1,4]),(347,[0,1,5,3,4,2],[0,1,5,3,4,2]),(349,[0,5,1,3,4,2],[0,2,5,3,4,1]),(359,[1,3,4,2,0,5],[4,0,3,1,2,5]),(363,[1,0,5,2,3,4],[1,0,3,4,5,2]),(366,[3,1,5,0,2,4],[3,1,4,0,5,2]),(373,[1,5,0,2,3,4],[2,0,3,4,5,1]),(374,[3,5,1,0,2,4],[3,2,4,0,5,1]),(377,[1,3,4,2,5,0],[5,0,3,1,2,4]),(407,[3,1,4,2,0,5],[4,1,3,0,2,5]),(411,[1,0,5,3,2,4],[1,0,4,3,5,2]),(414,[1,3,5,0,2,4],[3,0,4,1,5,2]),(429,[5,0,1,3,4,2],[1,2,5,3,4,0]),(435,[5,0,1,3,2,4],[1,2,4,3,5,0]),(437,[5,1,0,2,3,4],[2,1,3,4,5,0]),(438,[5,3,1,0,2,4],[3,2,4,1,5,0]),(461,[3,4,1,5,0,2],[4,2,5,0,1,3]),(462,[3,4,5,1,0,2],[4,3,5,0,1,2]),(467,[3,1,4,5,0,2],[4,1,5,0,2,3]),(470,[3,5,4,1,0,2],[4,3,5,0,2,1]),(473,[1,3,4,5,2,0],[5,0,4,1,2,3]),(474,[1,3,5,4,2,0],[5,0,4,1,3,2]),(476,[1,5,3,4,2,0],[5,0,4,2,3,1]),(486,[5,3,4,1,0,2],[4,3,5,1,2,0]),(492,[5,1,3,4,2,0],[5,1,4,2,3,0]),(498,[5,3,1,4,2,0],[5,2,4,1,3,0])])
def row9 : Row := ([(0,1),(0,2),(0,5),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-6,-66,[(39,[0,1,3,4,2,5],[0,1,4,2,3,5]),(57,[0,1,3,4,5,2],[0,1,5,2,3,4]),(201,[0,1,3,5,4,2],[0,1,5,2,4,3]),(330,[0,1,5,3,4,2],[0,1,5,3,4,2]),(340,[0,5,1,3,4,2],[0,2,5,3,4,1]),(420,[5,0,1,3,4,2],[1,2,5,3,4,0])])
def row10 : Row := ([(0,1),(0,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],6,66,[(91,[0,1,3,4,5,2],[0,1,5,2,3,4]),(171,[1,0,2,3,4,5],[1,0,2,3,4,5]),(181,[3,1,0,2,4,5],[2,1,3,0,4,5]),(310,[3,4,1,0,2,5],[3,2,4,0,1,5]),(454,[3,4,5,1,0,2],[4,3,5,0,1,2]),(472,[1,3,4,5,2,0],[5,0,4,1,2,3])])
def row11 : Row := ([(0,1),(0,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],18,180,[(25,[0,1,3,4,5,2],[0,1,5,2,3,4]),(35,[1,0,2,4,3,5],[1,0,2,4,3,5]),(37,[3,1,0,2,4,5],[2,1,3,0,4,5]),(38,[4,3,1,0,2,5],[3,2,4,1,0,5]),(41,[1,0,2,4,5,3],[1,0,2,5,3,4]),(49,[3,1,0,2,5,4],[2,1,3,0,5,4]),(73,[0,1,3,5,4,2],[0,1,5,2,4,3]),(74,[0,1,5,3,4,2],[0,1,5,3,4,2]),(137,[1,0,2,5,4,3],[1,0,2,5,4,3]),(164,[5,1,0,2,4,3],[2,1,3,5,4,0]),(200,[1,3,4,5,2,0],[5,0,4,1,2,3]),(276,[3,5,1,0,2,4],[3,2,4,0,5,1]),(292,[5,3,1,0,2,4],[3,2,4,1,5,0]),(322,[4,3,5,1,0,2],[4,3,5,1,0,2]),(324,[4,5,3,1,0,2],[4,3,5,2,0,1]),(328,[1,3,5,4,2,0],[5,0,4,1,3,2]),(336,[1,5,3,4,2,0],[5,0,4,2,3,1]),(388,[5,4,3,1,0,2],[4,3,5,2,1,0])])
def row12 : Row := ([(0,1),(0,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-6,-54,[(9,[0,1,3,4,5,2],[0,1,5,2,3,4]),(33,[2,0,1,3,4,5],[1,2,0,3,4,5]),(36,[4,2,0,1,3,5],[2,3,1,4,0,5]),(72,[0,2,4,5,3,1],[0,5,1,4,2,3]),(260,[4,5,2,0,1,3],[3,4,2,5,0,1]),(320,[3,4,5,2,0,1],[4,5,3,0,1,2])])
def row13 : Row := ([(0,1),(0,2),(1,4),(2,5),(3,4),(3,5),(4,5)],6,36,[(1,[1,0,2,5,3,4],[1,0,2,4,5,3]),(4,[3,4,1,0,2,5],[3,2,4,0,1,5]),(8,[0,1,4,3,5,2],[0,1,5,3,2,4]),(32,[4,1,0,2,5,3],[2,1,3,5,0,4]),(64,[1,4,3,5,2,0],[5,0,4,2,1,3]),(256,[5,3,4,1,0,2],[4,3,5,1,2,0])])
def row14 : Row := ([(0,1),(0,3),(0,5),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],42,462,[(47,[0,1,4,2,3,5],[0,1,3,4,2,5]),(55,[2,3,0,1,4,5],[2,3,0,1,4,5]),(59,[0,1,4,2,5,3],[0,1,3,5,2,4]),(61,[2,3,0,1,5,4],[2,3,0,1,5,4]),(103,[0,3,2,4,1,5],[0,4,2,1,3,5]),(118,[2,5,0,1,4,3],[2,3,0,5,4,1]),(121,[0,3,2,4,5,1],[0,5,2,1,3,4]),(122,[0,3,4,2,5,1],[0,5,3,1,2,4]),(143,[0,1,4,3,2,5],[0,1,4,3,2,5]),(167,[3,0,1,4,2,5],[1,2,4,0,3,5]),(185,[3,0,1,4,5,2],[1,2,5,0,3,4]),(188,[4,3,0,1,5,2],[2,3,5,1,0,4]),(203,[0,1,4,5,2,3],[0,1,4,5,2,3]),(205,[2,3,0,5,1,4],[2,4,0,1,5,3]),(217,[0,3,2,5,4,1],[0,5,2,1,4,3]),(220,[0,5,2,3,4,1],[0,5,2,3,4,1]),(227,[3,0,1,5,2,4],[1,2,4,0,5,3]),(233,[3,0,1,5,4,2],[1,2,5,0,4,3]),(279,[2,4,3,0,1,5],[3,4,0,2,1,5]),(283,[0,1,5,2,4,3],[0,1,3,5,4,2]),(295,[4,2,3,0,1,5],[3,4,1,2,0,5]),(313,[4,2,3,0,5,1],[3,5,1,2,0,4]),(331,[0,1,5,4,2,3],[0,1,4,5,3,2]),(334,[2,3,5,0,1,4],[3,4,0,1,5,2]),(341,[0,5,1,4,2,3],[0,2,4,5,3,1]),(342,[2,5,3,0,1,4],[3,4,0,2,5,1]),(346,[0,3,5,2,4,1],[0,5,3,1,4,2]),(348,[0,5,3,2,4,1],[0,5,3,2,4,1]),(362,[3,0,5,1,4,2],[1,3,5,0,4,2]),(372,[3,5,0,1,4,2],[2,3,5,0,4,1]),(398,[3,2,5,0,1,4],[3,4,1,0,5,2]),(421,[5,0,1,4,2,3],[1,2,4,5,3,0]),(422,[5,2,3,0,1,4],[3,4,1,2,5,0]),(428,[5,0,3,2,4,1],[1,5,3,2,4,0]),(433,[5,0,1,4,3,2],[1,2,5,4,3,0]),(436,[5,3,0,1,4,2],[2,3,5,1,4,0]),(457,[4,2,3,5,0,1],[4,5,1,2,0,3]),(458,[4,2,5,3,0,1],[4,5,1,3,0,2]),(465,[4,3,2,5,0,1],[4,5,2,1,0,3]),(468,[4,5,2,3,0,1],[4,5,2,3,0,1]),(482,[5,2,4,3,0,1],[4,5,1,3,2,0]),(484,[5,4,2,3,0,1],[4,5,2,3,1,0])])
def row15 : Row := ([(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-24,-264,[(27,[0,1,4,2,5,3],[0,1,3,5,2,4]),(43,[1,0,3,2,4,5],[1,0,3,2,4,5]),(53,[2,3,0,1,4,5],[2,3,0,1,4,5]),(54,[2,4,1,0,3,5],[3,2,0,4,1,5]),(75,[0,1,4,5,2,3],[0,1,4,5,2,3]),(89,[0,3,2,4,5,1],[0,5,2,1,3,4]),(90,[0,3,4,2,5,1],[0,5,3,1,2,4]),(139,[1,0,3,4,2,5],[1,0,4,2,3,5]),(163,[3,0,1,4,2,5],[1,2,4,0,3,5]),(165,[4,1,0,3,2,5],[2,1,4,3,0,5]),(169,[3,0,1,4,5,2],[1,2,5,0,3,4]),(177,[4,1,0,3,5,2],[2,1,5,3,0,4]),(180,[4,3,0,1,5,2],[2,3,5,1,0,4]),(216,[1,4,2,5,3,0],[5,0,2,4,1,3]),(278,[2,4,3,0,1,5],[3,4,0,2,1,5]),(294,[4,2,3,0,1,5],[3,4,1,2,0,5]),(308,[4,5,1,0,3,2],[3,2,5,4,0,1]),(326,[2,4,5,1,0,3],[4,3,0,5,1,2]),(344,[1,4,5,2,3,0],[5,0,3,4,1,2]),(390,[4,2,5,1,0,3],[4,3,1,5,0,2]),(450,[4,2,5,3,0,1],[4,5,1,3,0,2]),(452,[4,5,2,3,0,1],[4,5,2,3,0,1]),(456,[3,2,4,5,1,0],[5,4,1,0,2,3]),(464,[3,4,2,5,1,0],[5,4,2,0,1,3])])
def row16 : Row := ([(0,1),(0,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-12,-96,[(3,[1,0,3,4,2,5],[1,0,4,2,3,5]),(6,[2,4,3,0,1,5],[3,4,0,2,1,5]),(10,[0,1,5,2,4,3],[0,1,3,5,4,2]),(20,[2,5,1,0,3,4],[3,2,0,4,5,1]),(24,[0,3,4,2,5,1],[0,5,3,1,2,4]),(48,[4,3,0,1,5,2],[2,3,5,1,0,4]),(80,[1,5,2,4,3,0],[5,0,2,4,3,1]),(129,[3,0,1,5,2,4],[1,2,4,0,5,3]),(160,[5,1,0,3,4,2],[2,1,5,3,4,0]),(192,[3,4,2,5,1,0],[5,4,2,0,1,3]),(258,[4,2,5,1,0,3],[4,3,1,5,0,2]),(384,[5,2,4,3,0,1],[4,5,1,3,2,0])])
def row17 : Row := ([(0,1),(0,4),(0,5),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],3,33,[(124,[0,4,2,3,5,1],[0,5,2,3,1,4]),(271,[0,1,4,2,3,5],[0,1,3,4,2,5]),(481,[4,0,1,5,2,3],[1,2,4,5,0,3])])
def row18 : Row := ([(0,1),(0,4),(0,5),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5)],-3,-27,[(108,[0,4,2,3,5,1],[0,5,2,3,1,4]),(269,[0,1,4,2,3,5],[0,1,3,4,2,5]),(353,[4,0,1,5,2,3],[1,2,4,5,0,3])])
def row19 : Row := ([(0,1),(0,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],6,66,[(11,[0,1,5,2,3,4],[0,1,3,4,5,2]),(52,[2,4,0,1,5,3],[2,3,0,5,1,4]),(88,[0,4,2,3,5,1],[0,5,2,3,1,4]),(161,[4,0,1,5,2,3],[1,2,4,5,0,3]),(262,[2,3,4,0,1,5],[3,4,0,1,2,5]),(448,[5,2,3,4,0,1],[4,5,1,2,3,0])])
def row20 : Row := ([(0,1),(0,4),(1,5),(2,3),(2,4),(3,5),(4,5)],3,6,[(2,[0,1,5,3,2,4],[0,1,4,3,5,2]),(16,[0,4,2,3,5,1],[0,5,2,3,1,4]),(128,[4,0,1,5,3,2],[1,2,5,4,0,3])])
def row21 : Row := ([(0,1),(0,5),(1,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,5)],12,96,[(19,[0,1,2,4,3,5],[0,1,2,4,3,5]),(50,[4,2,1,0,5,3],[3,2,1,5,0,4]),(82,[0,5,2,4,3,1],[0,5,2,4,3,1]),(134,[2,4,3,1,0,5],[4,3,0,2,1,5]),(138,[1,0,5,2,4,3],[1,0,3,5,4,2]),(145,[2,1,0,5,3,4],[2,1,0,4,5,3]),(148,[2,5,0,1,3,4],[2,3,0,4,5,1]),(152,[1,2,4,3,5,0],[5,0,1,3,2,4]),(162,[5,0,1,2,4,3],[1,2,3,5,4,0]),(194,[2,4,3,5,0,1],[4,5,0,2,1,3]),(274,[4,2,5,0,1,3],[3,4,1,5,0,2]),(400,[5,2,4,3,1,0],[5,4,1,3,2,0])])
def row22 : Row := ([(0,1),(0,5),(1,2),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5)],12,108,[(13,[0,1,2,3,4,5],[0,1,2,3,4,5]),(44,[3,2,1,0,5,4],[3,2,1,0,5,4]),(76,[0,5,3,4,2,1],[0,5,4,2,3,1]),(97,[2,1,0,5,3,4],[2,1,0,4,5,3]),(100,[3,5,0,1,2,4],[2,3,4,0,5,1]),(104,[1,2,3,4,5,0],[5,0,1,2,3,4]),(261,[3,4,2,1,0,5],[4,3,2,0,1,5]),(265,[1,0,5,3,4,2],[1,0,5,3,4,2]),(268,[3,4,5,0,1,2],[3,4,5,0,1,2]),(289,[5,0,1,2,3,4],[1,2,3,4,5,0]),(321,[2,3,4,5,0,1],[4,5,0,1,2,3]),(352,[5,3,4,2,1,0],[5,4,3,1,2,0])])
def row23 : Row := ([(0,1),(0,5),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-12,-132,[(15,[0,1,4,2,3,5],[0,1,3,4,2,5]),(60,[2,4,1,0,5,3],[3,2,0,5,1,4]),(92,[0,5,2,3,4,1],[0,5,2,3,4,1]),(116,[2,5,0,1,4,3],[2,3,0,5,4,1]),(120,[1,4,2,3,5,0],[5,0,2,3,1,4]),(225,[4,1,0,5,2,3],[2,1,4,5,0,3]),(263,[2,3,4,1,0,5],[4,3,0,1,2,5]),(267,[1,0,5,2,3,4],[1,0,3,4,5,2]),(270,[2,3,5,0,1,4],[3,4,0,1,5,2]),(417,[5,0,1,4,2,3],[1,2,4,5,3,0]),(449,[4,2,3,5,0,1],[4,5,1,2,0,3]),(480,[5,2,3,4,1,0],[5,4,1,2,3,0])])
def row24 : Row := ([(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-9,-99,[(255,[0,2,1,3,4,5],[0,2,1,3,4,5]),(383,[0,2,3,1,4,5],[0,3,1,2,4,5]),(447,[2,0,3,1,4,5],[1,3,0,2,4,5]),(479,[0,2,3,4,1,5],[0,4,1,2,3,5]),(495,[2,0,3,4,1,5],[1,4,0,2,3,5]),(503,[2,3,0,4,1,5],[2,4,0,1,3,5]),(507,[2,0,3,4,5,1],[1,5,0,2,3,4]),(509,[2,3,0,4,5,1],[2,5,0,1,3,4]),(510,[2,3,4,0,5,1],[3,5,0,1,2,4])])
def row25 : Row := ([(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],24,240,[(109,[0,2,1,5,3,4],[0,2,1,4,5,3]),(110,[0,2,5,1,3,4],[0,3,1,4,5,2]),(115,[0,2,1,5,4,3],[0,2,1,5,4,3]),(157,[0,2,1,3,5,4],[0,2,1,3,5,4]),(174,[2,0,3,1,5,4],[1,3,0,2,5,4]),(206,[0,4,5,2,1,3],[0,4,3,5,1,2]),(230,[5,4,0,2,1,3],[2,4,3,5,1,0]),(234,[2,0,3,4,5,1],[1,5,0,2,3,4]),(236,[5,2,0,4,3,1],[2,5,1,4,3,0]),(285,[0,4,2,1,5,3],[0,3,2,5,1,4]),(301,[4,0,2,1,5,3],[1,3,2,5,0,4]),(307,[4,0,2,1,3,5],[1,3,2,4,0,5]),(333,[0,4,2,5,1,3],[0,4,2,5,1,3]),(339,[0,2,4,5,1,3],[0,4,1,5,2,3]),(355,[2,0,4,3,1,5],[1,4,0,3,2,5]),(357,[2,4,0,3,1,5],[2,4,0,3,1,5]),(361,[2,0,4,3,5,1],[1,5,0,3,2,4]),(364,[5,2,4,0,3,1],[3,5,1,4,2,0]),(369,[2,4,0,3,5,1],[2,5,0,3,1,4]),(370,[5,4,2,0,3,1],[3,5,2,4,1,0]),(397,[4,0,2,5,1,3],[1,4,2,5,0,3]),(405,[4,2,0,3,1,5],[2,4,1,3,0,5]),(409,[2,0,4,5,3,1],[1,5,0,4,2,3]),(412,[2,5,4,0,3,1],[3,5,0,4,2,1])])
def row26 : Row := ([(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)],-6,-42,[(17,[0,2,1,4,5,3],[0,2,1,5,3,4]),(34,[3,0,2,1,4,5],[1,3,2,0,4,5]),(66,[0,3,5,4,1,2],[0,4,5,1,3,2]),(132,[5,3,0,2,1,4],[2,4,3,1,5,0]),(136,[2,0,3,5,4,1],[1,5,0,2,4,3]),(272,[4,5,3,0,2,1],[3,5,4,2,0,1])])
def row27 : Row := ([(0,2),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-3,-33,[(30,[0,2,4,1,5,3],[0,3,1,5,2,4]),(240,[4,2,0,3,5,1],[2,5,1,3,0,4]),(387,[2,0,3,4,1,5],[1,4,0,2,3,5])])
def row28 : Row := ([(0,2),(0,3),(1,4),(1,5),(2,3),(2,4),(3,5),(4,5)],-3,-24,[(12,[0,2,4,1,5,3],[0,3,1,5,2,4]),(96,[4,2,0,3,5,1],[2,5,1,3,0,4]),(257,[2,0,3,5,1,4],[1,4,0,2,5,3])])
def row29 : Row := ([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],6,54,[(22,[1,4,2,0,3,5],[3,0,2,4,1,5]),(26,[0,2,4,1,5,3],[0,3,1,5,2,4]),(131,[2,0,3,4,1,5],[1,4,0,2,3,5]),(176,[4,2,0,3,5,1],[2,5,1,3,0,4]),(208,[2,4,1,5,3,0],[5,2,0,4,1,3]),(386,[4,1,5,2,0,3],[4,1,3,5,0,2])])
def row30 : Row := ([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)],-3,-9,[(18,[0,2,4,1,5,3],[0,3,1,5,2,4]),(130,[2,0,3,4,1,5],[1,4,0,2,3,5]),(144,[4,2,0,3,5,1],[2,5,1,3,0,4])])
def row31 : Row := ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-30,-330,[(63,[0,2,3,1,4,5],[0,3,1,2,4,5]),(119,[0,4,1,3,2,5],[0,2,4,3,1,5]),(125,[0,4,1,3,5,2],[0,2,5,3,1,4]),(126,[0,4,3,1,5,2],[0,3,5,2,1,4]),(207,[0,2,3,4,1,5],[0,4,1,2,3,5]),(221,[0,4,1,5,3,2],[0,2,5,4,1,3]),(231,[3,2,0,4,1,5],[2,4,1,0,3,5]),(249,[3,2,0,4,5,1],[2,5,1,0,3,4]),(252,[3,4,0,2,5,1],[2,5,3,0,1,4]),(287,[0,2,4,1,3,5],[0,3,1,4,2,5]),(303,[2,0,4,1,3,5],[1,3,0,4,2,5]),(315,[2,0,4,1,5,3],[1,3,0,5,2,4]),(335,[0,2,4,3,1,5],[0,4,1,3,2,5]),(343,[0,4,2,3,1,5],[0,4,2,3,1,5]),(350,[0,4,5,1,3,2],[0,3,5,4,1,2]),(378,[3,2,4,0,5,1],[3,5,1,0,2,4]),(380,[3,4,2,0,5,1],[3,5,2,0,1,4]),(399,[2,0,4,3,1,5],[1,4,0,3,2,5]),(423,[4,0,2,3,1,5],[1,4,2,3,0,5]),(430,[4,0,5,1,3,2],[1,3,5,4,0,2]),(441,[4,0,2,3,5,1],[1,5,2,3,0,4]),(444,[4,3,2,0,5,1],[3,5,2,1,0,4]),(459,[2,0,4,5,1,3],[1,4,0,5,2,3]),(469,[2,4,0,5,1,3],[2,4,0,5,1,3]),(483,[4,0,2,5,1,3],[1,4,2,5,0,3]),(485,[4,2,0,5,1,3],[2,4,1,5,0,3]),(489,[4,0,2,5,3,1],[1,5,2,4,0,3]),(490,[4,0,5,2,3,1],[1,5,3,4,0,2]),(497,[4,2,0,5,3,1],[2,5,1,4,0,3]),(500,[4,5,0,2,3,1],[2,5,3,4,0,1])])
def row32 : Row := ([(0,2),(0,4),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],6,60,[(14,[0,2,5,1,3,4],[0,3,1,4,5,2]),(28,[0,4,3,1,5,2],[0,3,5,2,1,4]),(112,[3,4,0,2,5,1],[2,5,3,0,1,4]),(224,[5,2,0,4,3,1],[2,5,1,4,3,0]),(259,[2,0,4,3,1,5],[1,4,0,3,2,5]),(385,[4,0,2,5,1,3],[1,4,2,5,0,3])])
def row33 : Row := ([(0,2),(0,4),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5)],12,108,[(21,[1,4,0,2,3,5],[2,0,3,4,1,5]),(42,[2,0,4,1,5,3],[1,3,0,5,2,4]),(67,[0,2,3,5,1,4],[0,4,1,2,5,3]),(70,[1,5,3,2,0,4],[4,0,3,2,5,1]),(81,[0,4,1,5,3,2],[0,2,5,4,1,3]),(133,[3,2,0,4,1,5],[2,4,1,0,3,5]),(168,[4,0,2,3,5,1],[1,5,2,3,0,4]),(196,[3,5,1,4,0,2],[4,2,5,0,3,1]),(280,[2,3,5,1,4,0],[5,3,0,1,4,2]),(290,[5,1,4,0,2,3],[3,1,4,5,2,0]),(304,[5,3,2,0,4,1],[3,5,2,1,4,0]),(392,[4,1,5,3,2,0],[5,1,4,3,0,2])])
def row34 : Row := ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],24,264,[(31,[0,2,3,1,4,5],[0,3,1,2,4,5]),(62,[1,3,2,0,5,4],[3,0,2,1,5,4]),(79,[0,2,3,4,1,5],[0,4,1,2,3,5]),(93,[0,5,1,3,4,2],[0,2,5,3,4,1]),(94,[0,5,3,1,4,2],[0,3,5,2,4,1]),(117,[1,5,0,2,3,4],[2,0,3,4,5,1]),(229,[3,2,0,5,1,4],[2,4,1,0,5,3]),(241,[3,2,0,5,4,1],[2,5,1,0,4,3]),(244,[3,5,0,2,4,1],[2,5,3,0,4,1]),(248,[2,3,1,4,5,0],[5,2,0,1,3,4]),(286,[1,3,5,0,2,4],[3,0,4,1,5,2]),(299,[2,0,5,1,3,4],[1,3,0,4,5,2]),(302,[3,1,5,0,2,4],[3,1,4,0,5,2]),(316,[3,4,2,0,5,1],[3,5,2,0,1,4]),(327,[1,3,4,2,0,5],[4,0,3,1,2,5]),(376,[2,3,4,1,5,0],[5,3,0,1,2,4]),(391,[3,1,4,2,0,5],[4,1,3,0,2,5]),(395,[2,0,5,3,1,4],[1,4,0,3,5,2]),(419,[5,0,2,3,1,4],[1,4,2,3,5,0]),(425,[5,0,2,3,4,1],[1,5,2,3,4,0]),(451,[3,1,4,5,0,2],[4,1,5,0,2,3]),(453,[3,4,1,5,0,2],[4,2,5,0,1,3]),(488,[5,1,3,4,2,0],[5,1,4,2,3,0]),(496,[5,3,1,4,2,0],[5,2,4,1,3,0])])
def row35 : Row := ([(0,2),(0,5),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],6,60,[(7,[0,2,4,3,1,5],[0,4,1,3,2,5]),(56,[3,4,2,0,5,1],[3,5,2,0,1,4]),(84,[0,5,1,3,4,2],[0,2,5,3,4,1]),(193,[4,2,0,5,1,3],[2,4,1,5,0,3]),(266,[2,0,5,1,3,4],[1,3,0,4,5,2]),(416,[5,0,2,4,3,1],[1,5,2,4,3,0])])
def row36 : Row := ([(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],18,198,[(127,[0,3,1,2,4,5],[0,2,3,1,4,5]),(223,[0,3,1,4,2,5],[0,2,4,1,3,5]),(247,[1,3,0,4,2,5],[2,0,4,1,3,5]),(253,[1,3,0,4,5,2],[2,0,5,1,3,4]),(319,[1,2,3,0,4,5],[3,0,1,2,4,5]),(351,[0,3,4,1,2,5],[0,3,4,1,2,5]),(382,[1,3,4,0,5,2],[3,0,5,1,2,4]),(431,[3,0,4,1,2,5],[1,3,4,0,2,5]),(443,[3,0,4,1,5,2],[1,3,5,0,2,4]),(446,[3,1,4,0,5,2],[3,1,5,0,2,4]),(463,[1,2,3,4,0,5],[4,0,1,2,3,5]),(471,[1,3,2,4,0,5],[4,0,2,1,3,5]),(487,[3,1,2,4,0,5],[4,1,2,0,3,5]),(491,[3,0,4,5,1,2],[1,4,5,0,2,3]),(501,[3,4,0,5,1,2],[2,4,5,0,1,3]),(505,[3,1,2,4,5,0],[5,1,2,0,3,4]),(506,[3,1,4,2,5,0],[5,1,3,0,2,4]),(508,[3,4,1,2,5,0],[5,2,3,0,1,4])])
def row37 : Row := ([(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-2,-22,[(215,[0,3,1,4,2,5],[0,2,4,1,3,5]),(442,[3,0,4,1,5,2],[1,3,5,0,2,4])])
def row38 : Row := ([(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)],6,60,[(151,[0,3,1,4,2,5],[0,2,4,1,3,5]),(186,[3,0,4,1,5,2],[1,3,5,0,2,4]),(211,[0,3,1,5,2,4],[0,2,4,1,5,3]),(214,[0,5,1,3,2,4],[0,2,4,3,5,1]),(410,[3,0,5,1,4,2],[1,3,5,0,4,2]),(434,[5,0,3,1,4,2],[1,3,5,2,4,0])])
def row39 : Row := ([(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-18,-180,[(29,[0,3,1,2,5,4],[0,2,3,1,5,4]),(46,[1,2,4,0,3,5],[3,0,1,4,2,5]),(77,[0,3,1,5,2,4],[0,2,4,1,5,3]),(78,[0,3,5,1,2,4],[0,3,4,1,5,2]),(101,[1,3,0,4,2,5],[2,0,4,1,3,5]),(113,[1,3,0,4,5,2],[2,0,5,1,3,4]),(228,[5,4,0,3,1,2],[2,4,5,3,1,0]),(232,[3,1,2,5,4,0],[5,1,2,0,4,3]),(284,[1,5,3,0,4,2],[3,0,5,2,4,1]),(291,[4,0,3,1,2,5],[1,3,4,2,0,5]),(297,[4,0,3,1,5,2],[1,3,5,2,0,4]),(300,[5,1,3,0,4,2],[3,1,5,2,4,0]),(323,[1,2,5,4,0,3],[4,0,1,5,3,2]),(325,[1,5,2,4,0,3],[4,0,2,5,3,1]),(360,[3,1,5,2,4,0],[5,1,3,0,4,2]),(368,[3,5,1,2,4,0],[5,2,3,0,4,1]),(389,[5,1,2,4,0,3],[4,1,2,5,3,0]),(393,[4,0,3,5,1,2],[1,4,5,2,0,3])])
def row40 : Row := ([(0,3),(0,4),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)],-6,-54,[(83,[0,3,1,5,2,4],[0,2,4,1,5,3]),(149,[1,3,0,4,2,5],[2,0,4,1,3,5]),(170,[3,0,4,1,5,2],[1,3,5,0,2,4]),(198,[1,5,2,3,0,4],[4,0,2,3,5,1]),(306,[5,1,3,0,4,2],[3,1,5,2,4,0]),(408,[3,1,5,2,4,0],[5,1,3,0,4,2])])
def row41 : Row := ([(0,3),(0,4),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],2,20,[(69,[0,3,1,5,2,4],[0,2,4,1,5,3]),(296,[4,0,3,1,5,2],[1,3,5,2,0,4])])
def row42 : Row := ([(0,3),(0,4),(1,3),(1,5),(2,4),(2,5),(3,5),(4,5)],-6,-48,[(5,[1,3,0,4,2,5],[2,0,4,1,3,5]),(40,[4,0,3,1,5,2],[1,3,5,2,0,4]),(65,[0,3,1,5,2,4],[0,2,4,1,5,3]),(68,[1,5,2,4,0,3],[4,0,2,5,3,1]),(264,[3,1,5,2,4,0],[5,1,3,0,4,2]),(288,[5,1,3,0,4,2],[3,1,5,2,4,0])])
def row43 : Row := ([(0,3),(0,5),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-6,-66,[(71,[0,3,2,4,1,5],[0,4,2,1,3,5]),(85,[0,5,1,4,2,3],[0,2,4,5,3,1]),(197,[2,3,0,5,1,4],[2,4,0,1,5,3]),(298,[3,0,5,1,4,2],[1,3,5,0,4,2]),(312,[4,2,3,0,5,1],[3,5,1,2,0,4]),(424,[5,0,3,2,4,1],[1,5,3,2,4,0])])
def row44 : Row := ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-6,-66,[(95,[0,4,1,2,3,5],[0,2,3,4,1,5]),(245,[1,4,0,5,2,3],[2,0,4,5,1,3]),(318,[1,2,4,0,5,3],[3,0,1,5,2,4]),(427,[4,0,5,1,2,3],[1,3,4,5,0,2]),(455,[1,2,3,4,0,5],[4,0,1,2,3,5]),(504,[4,1,2,3,5,0],[5,1,2,3,0,4])])
def row45 : Row := ([(0,4),(0,5),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-12,-120,[(23,[0,4,2,1,3,5],[0,3,2,4,1,5]),(58,[1,2,4,0,5,3],[3,0,1,5,2,4]),(86,[0,5,2,1,3,4],[0,3,2,4,5,1]),(135,[2,1,3,4,0,5],[4,1,0,2,3,5]),(184,[4,2,1,3,5,0],[5,2,1,3,0,4]),(195,[2,1,3,5,0,4],[4,1,0,2,5,3]),(209,[2,4,0,5,3,1],[2,5,0,4,1,3]),(212,[2,5,0,4,3,1],[2,5,0,4,3,1]),(282,[1,2,5,0,4,3],[3,0,1,5,4,2]),(394,[4,0,5,2,1,3],[1,4,3,5,0,2]),(418,[5,0,4,2,1,3],[1,4,3,5,2,0]),(432,[5,2,1,3,4,0],[5,2,1,3,4,0])])
def row46 : Row := ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],6,66,[(87,[0,4,1,3,2,5],[0,2,4,3,1,5]),(199,[1,3,2,4,0,5],[4,0,2,1,3,5]),(213,[1,4,0,5,2,3],[2,0,4,5,1,3]),(314,[3,1,4,0,5,2],[3,1,5,0,2,4]),(426,[4,0,5,1,3,2],[1,3,5,4,0,2]),(440,[4,1,3,2,5,0],[5,1,3,2,0,4])])
def table : List Row := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46]
end HexData
end
section
-- HexRows
open Cuts Embeddings Strata Diagonals Sieve Batches HexData Weights Residues GraphMass
namespace HexRows
variable {p : Nat} [NeZero p]
end HexRows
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
-- HexTerminal
open Lean.Grind Cuts Embeddings Strata Diagonals Sieve Batches HexData Weights Residues GraphMass
open Wheel WheelMass WheelSteps
namespace HexTerminal
variable {p : Nat} [NeZero p]
def rest := table.take 9 ++ table.drop 10
end HexTerminal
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
theorem step (X : List (Frame R)) (i : Nat) (l : List Nat) (f : Config R → Int) : total (runs X (i::l)) f=total (runs X l) (fun x => total X (fun z => f (put x i z))) := by sorry
theorem reorder (X : List (Frame R)) (l m : List Nat) (p : l.Perm m) (f : Config R → Int) : total (runs X l) f=total (runs X m) f := by sorry
def relation (t : Nat) (u v : Frame R) : Prop :=
  if t=1 then sign (cross u.x v.x) else if t=0 then cross u.x v.x=0 else same u.x v.x
def holds (x : Config R) (g : Tests) :=
  ∀ d ∈ g, relation d.1 (x d.2.1) (x d.2.2)
noncomputable def ind (b : Prop) : Int := if b then 1 else 0
noncomputable def card (X : List (Frame R)) (l : List Nat) (g : Tests) :=
  total (runs X l) (fun x => ind (holds x g))
theorem times (a b : Prop) : ind (a ∧ b)=ind a * ind b := by sorry
theorem cons (x : Config R) (t a b : Nat) (g : Tests) : holds x ((t,a,b)::g) ↔ relation t (x a) (x b) ∧ holds x g := by sorry
theorem rev (t : Nat) (u v : Frame R) : relation t u v ↔ relation t v u := by sorry
def norm (d : Clause) : Clause := (d.1,min d.2.1 d.2.2,max d.2.1 d.2.2)
theorem normal (x : Config R) (g : Tests) : holds x (g.map norm) ↔ holds x g := by sorry
def similar (g h : Tests) :=
  let a := g.map norm
  let b := h.map norm
  a.all (fun d => decide (d ∈ b)) && b.all (fun d => decide (d ∈ a))
theorem congruent (x : Config R) (g h : Tests) (p : similar g h) : holds x g ↔ holds x h := by sorry
theorem change (X : List (Frame R)) (l m : List Nat) (g h : Tests) (p : l.Perm m) (q : similar g h) : card X l g = card X m h := by sorry
theorem plus {T : Type} (l : List T) (f g : T → Int) : total l (fun t => f t + g t)=total l f+total l g := by sorry
theorem minus {T : Type} (l : List T) (f g : T → Int) : total l (fun t => f t - g t)=total l f-total l g := by sorry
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
theorem graph_iff (s : Graph) (x : Config R) : holds x (graph s) ↔ satisfies s (points x) := by sorry
theorem lives (x : Config R) (n : Nat) : live n (points x) := by sorry
theorem equivalent (n : Nat) (s : Graph) (b : Relabel.within n s) (x y : MapV R) (r : alike n x y) (h : satisfies s x) : satisfies s y := by sorry
def matchesOn (y : MapV R) (l : List Nat) (x : Config R) :=
  ∀ i ∈ l, same (y i) (points x i)
theorem one (X : List (Frame R)) (h : transversal X) (y : MapV R) (l : List Nat) (d : l.Nodup) (nz : ∀ i ∈ l, y i≠(0,0)) : total (runs X l) (fun x => ind (matchesOn y l x))=1 := by sorry
theorem from_index (X : List (Frame R)) (h : transversal X) (n : Nat) (s : Graph) (b : Relabel.within n s) (m : Int) (r : realizes R n s m) : card X (List.range n) (graph s)=m := by sorry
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
theorem substitute (i a : Nat) (g : Tests) (x : Config R) : holds (put x i (x a)) g ↔ holds x (replaceAt i a g) := by sorry
theorem left (t : Nat) (u v w : Frame R) (h : same u.x v.x) : relation t u w ↔ relation t v w := by sorry
theorem edit (x : Config R) (i : Nat) (u v : Frame R) (h : same u.x v.x) (g : Tests) : holds (put x i u) g ↔ holds (put x i v) g := by sorry
theorem same_total (X : List (Frame R)) (h : transversal X) (u : Frame R) : total X (fun v => ind (same u.x v.x))=1 := by sorry
theorem merge (X : List (Frame R)) (h : transversal X) (l : List Nat) (i a : Nat) (g : Tests) (d : a≠i) : card X (i::l) ((2,a,i)::g)=card X l (replaceAt i a g) := by sorry
def avoids (i : Nat) (g : Tests) :=
  g.all (fun d => decide (d.2.1≠i ∧ d.2.2≠i))
theorem unchanged (i : Nat) (g : Tests) (n : avoids i g) (x : Config R) (z : Frame R) : holds (put x i z) g ↔ holds x g := by sorry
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
theorem vertex (X : List (Frame R)) (a : Nat) : card X [a] []=(X.length:Int) := by sorry
theorem edge_weight (v w : Frame R) : ind (relation 1 v w)=hit (edge v w) := by sorry
theorem line_weight (v w : Frame R) : ind (relation 0 v w)=hit (line v w) := by sorry
theorem same_weight (v w : Frame R) : ind (relation 2 v w)=hit (v == w) := by sorry
theorem leaf {X : List (Frame R)} {p : Int} (q : good X p) (l : List Nat) (i a : Nat) (g : Tests) (d : a≠i) (n : avoids i g) : card X (i::l) ((1,a,i)::g)=p * card X l g := by sorry
theorem two {X : List (Frame R)} {p : Int} (q : good X p) (v w : Frame R) (t : Nat) (s : t=0 ∨ t=1) : total X (fun z => ind (relation 1 v z)*ind (relation t z w)) = if t=0 then 1-ind (relation 0 v w) else 2*(1-ind (relation 0 v w))+p*ind (relation 2 v w) := by sorry
theorem pair {X : List (Frame R)} {p : Int} (q : good X p) (l : List Nat) (i a b t : Nat) (g : Tests) (d : a≠i ∧ b≠i ∧ (t=0 ∨ t=1)) (n : avoids i g) : card X (i::l) ((1,a,i)::(t,i,b)::g)= if t=0 then card X l g - card X l ((0,a,b)::g) else 2*(card X l g - card X l ((0,a,b)::g))+p*card X l ((2,a,b)::g) := by sorry
end Integrate
end
section
-- Collisions
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Fusion Integrate
open scoped Classical
namespace Collisions
variable {R : Type} [Field R]
theorem impossible (u v : Frame R) (h : relation 1 u v) (a : relation 0 u v) : False := by sorry
theorem line_of_same (u v : Frame R) (e : relation 2 u v) : relation 0 u v := by sorry
theorem joint (u v z : Frame R) (a : relation 1 u z) (b : relation 1 v z) : relation 0 u v ↔ relation 2 u v := by sorry
theorem pluecker (u v c d : Frame R) : cross u.x v.x * cross c.x d.x = cross u.x c.x * cross v.x d.x - cross u.x d.x * cross v.x c.x := by sorry
theorem four (h : (3:R)≠0) (u v c d : Frame R) (a : relation 1 u v) (b : relation 1 u c) (f : relation 1 u d) (j : relation 1 v c) (k : relation 1 v d) (m : relation 1 c d) : False := by sorry
theorem color (u v c d : Frame R) (n : ¬relation 2 u v) (a : relation 1 u c) (b : relation 1 v c) (f : relation 1 u d) (j : relation 1 v d) (w : cross u.x c.x=cross v.x c.x ↔ cross u.x d.x=cross v.x d.x) : relation 2 c d := by sorry
theorem five (u v c d e : Frame R) (a : relation 1 u c) (b : relation 1 v c) (f : relation 1 u d) (j : relation 1 v d) (k : relation 1 u e) (m : relation 1 v e) : relation 2 u v ∨ relation 2 c d ∨ relation 2 c e ∨ relation 2 d e := by sorry
end Collisions
end
section
-- Rules
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Fusion Integrate Collisions
open scoped Classical
namespace Rules
variable {R : Type} [Field R]
def contains (g f : Tests) := f.all (fun d => decide (norm d ∈ g))
theorem subset (g f : Tests) (h : contains g f) (x : Config R) (b : holds x g) : holds x f := by sorry
theorem extinct (X : List (Frame R)) (l : List Nat) (g : Tests) (a : ∀ x : Config R, ¬holds x g) : card X l g=0 := by sorry
theorem clash (X : List (Frame R)) (l : List Nat) (g : Tests) (a b : Nat) (t : contains g [(1,a,b),(0,a,b)]) : card X l g=0 := by sorry
theorem loop (X : List (Frame R)) (l : List Nat) (g : Tests) (a : Nat) (t : contains g [(1,a,a)]) : card X l g=0 := by sorry
theorem clique {X : List (Frame R)} {p : Int} (q : good X p) (l : List Nat) (g : Tests) (a b c d : Nat) (t : contains g [(1,a,b),(1,a,c),(1,a,d),(1,b,c),(1,b,d),(1,c,d)]) : card X l g=0 := by sorry
theorem force (X : List (Frame R)) (l : List Nat) (g : Tests) (a b c : Nat) (t : contains g [(1,a,c),(1,b,c)]) : card X l ((0,a,b)::g) = card X l ((2,a,b)::g) := by sorry
theorem chain (x y z : Frame R) : relation 2 x y → relation 2 y z → relation 2 x z := by sorry
theorem shared (X : List (Frame R)) (l : List Nat) (g : Tests) (a b c d e : Nat) (t : contains g [(1,a,c),(1,b,c),(1,a,d),(1,b,d),(1,a,e),(1,b,e)]) : card X l g = card X l ((2,a,b)::g) + card X l ((2,c,d)::g) + card X l ((2,c,e)::g) + card X l ((2,d,e)::g) - 2 * card X l ((2,c,d)::(2,c,e)::g) - card X l ((2,a,b)::(2,c,d)::g) - card X l ((2,a,b)::(2,c,e)::g) - card X l ((2,a,b)::(2,d,e)::g) + 2 * card X l ((2,a,b)::(2,c,d)::(2,c,e)::g) := by sorry
end Rules
end
section
-- Computation
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Fusion Integrate Collisions Rules
namespace Computation
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
def decode (l : List Nat) : Tests := l.map fun k => (k/100,k/10%10,k%10)
theorem align {l m : List Nat} {g h : Tests} {n : Int} (e : card X m h=n) (c : l.Perm m ∧ similar g h=true) : card X l g=n := by sorry
theorem aliasing (q : good X p) {l m : List Nat} {g h : Tests} {n : Int} {a b : Nat} (e : card X m h=n) (c : a≠b ∧ l.Perm (b::m) ∧ similar (replaceAt b a g) h=true) : card X l ((2,a,b)::g)=n := by sorry
theorem adjacent (q : good X p) (l : List Nat) (i a b : Nat) (g : Tests) (c : a≠i ∧ b≠i ∧ avoids i g=true ∧ contains g [(1,a,b)]=true) : card X (i::l) ((1,a,i)::(1,i,b)::g) = 2*card X l g := by sorry
theorem fork (q : good X p) (l : List Nat) (i a b u t : Nat) (g : Tests) (c : a≠i ∧ b≠i ∧ (t=0 ∨ t=1) ∧ avoids i g=true ∧ contains g [(1,a,u),(1,b,u)]=true) {r s : Int} (v : card X l g=r) (w : card X l ((2,a,b)::g)=s) : card X (i::l) ((1,a,i)::(t,i,b)::g) = if t=0 then r-s else 2*(r-s)+p*s := by sorry
theorem openPair (q : good X p) (l : List Nat) (i a b : Nat) (g : Tests) (c : a≠i ∧ b≠i ∧ avoids i g=true) {r s z : Int} (v : card X l g=r) (w : card X l ((2,a,b)::g)=s) (u : card X l ((0,a,b)::g)=z) : card X (i::l) ((1,a,i)::(1,i,b)::g) = 2*(r-z)+p*s := by sorry
theorem cluster (l : List Nat) (g : Tests) (a b c d e : Nat) (t : contains g [(1,a,c),(1,b,c),(1,a,d),(1,b,d),(1,a,e),(1,b,e)]) {r s u v w m n j k : Int} (h₁ : card X l ((2,a,b)::g)=r) (h₂ : card X l ((2,c,d)::g)=s) (h₃ : card X l ((2,c,e)::g)=u) (h₄ : card X l ((2,d,e)::g)=v) (h₅ : card X l ((2,c,d)::(2,c,e)::g)=w) (h₆ : card X l ((2,a,b)::(2,c,d)::g)=m) (h₇ : card X l ((2,a,b)::(2,c,e)::g)=n) (h₈ : card X l ((2,a,b)::(2,d,e)::g)=j) (h₉ : card X l ((2,a,b)::(2,c,d)::(2,c,e)::g)=k) : card X l g = r+s+u+v-2*w-m-n-j+2*k := by sorry
end Computation
end
section
-- Eliminate
open Lean.Grind Farey Assignments Fusion Integrate Rules Computation
namespace Eliminate
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
end Eliminate
end
section
-- SumRows
open Lean.Grind Farey Assignments Integrate Eliminate Batches HexData Weights Sieve
namespace SumRows
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
noncomputable def amount (X : List (Frame R)) (r : Row) :=
  card X [0,1,2,3,4,5] (IndexSum.graph r.1)
noncomputable def termAt (X : List (Frame R)) (o : Bool) (r : Row) :=
  coeff o r * amount X r
noncomputable def column (X : List (Frame R)) (o : Bool) (l : List Row) :=
  total l (termAt X o)
theorem join (X : List (Frame R)) (o : Bool) (l m : List Row) : column X o (l++m)=column X o l+column X o m := by sorry
theorem part0 (q : good X p) : column X false [row0,row1,row2,row3,row4,row5,row6,row7] = ((-474)*p + (-3)*p*p + (2)*p*p*p)*(X.length:Int) + 3*amount X row2 ∧ column X true [row0,row1,row2,row3,row4,row5,row6,row7] = ((-4608)*p + (-72)*p*p + (8)*p*p*p)*(X.length:Int) + 27*amount X row2 := by sorry
theorem part1 (q : good X p) : column X false [row8,row10,row11,row12,row13,row14,row15,row16] = ((432)*p + (-192)*p*p + (24)*p*p*p)*(X.length:Int) ∧ column X true [row8,row10,row11,row12,row13,row14,row15,row16] = ((4008)*p + (-1584)*p*p + (144)*p*p*p)*(X.length:Int) := by sorry
theorem part2 (q : good X p) : column X false [row17,row18,row19,row20,row21,row22,row23,row24] = ((96)*p + (96)*p*p + (27)*p*p*p)*(X.length:Int) ∧ column X true [row17,row18,row19,row20,row21,row22,row23,row24] = ((780)*p + (1020)*p*p + (54)*p*p*p)*(X.length:Int) := by sorry
theorem part3 (q : good X p) : column X false [row25,row26,row27,row28,row29,row30,row31,row32] = ((516)*p + (-108)*p*p + (-15)*p*p*p)*(X.length:Int) ∧ column X true [row25,row26,row27,row28,row29,row30,row31,row32] = ((4692)*p + (-744)*p*p + (-45)*p*p*p)*(X.length:Int) := by sorry
theorem part4 (q : good X p) : column X false [row33,row34,row35,row36,row37,row38,row39,row40] = ((12)*p + (24)*p*p)*(X.length:Int) ∧ column X true [row33,row34,row35,row36,row37,row38,row39,row40] = ((48)*p + (216)*p*p)*(X.length:Int) := by sorry
theorem part5 (q : good X p) : column X false [row41,row42,row43,row44,row45,row46] = ((-64)*p + (-72)*p*p)*(X.length:Int) ∧ column X true [row41,row42,row43,row44,row45,row46] = ((-736)*p + (-576)*p*p)*(X.length:Int) := by sorry
theorem collected (q : good X p) : column X false HexTerminal.rest = (38*p^2-255*p+518)*p*X.length + 3*amount X row2 ∧ column X true HexTerminal.rest = (161*p^2-1740*p+4184)*p*X.length + 27*amount X row2 := by sorry
end SumRows
end
section
-- JoinSix
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Integrate SumRows Embeddings
open HexTerminal HexData Batches Residues Weights GraphMass PrismCount
namespace JoinSix
theorem endpoints : table.all (fun r => r.1.all (fun e => decide (e.1<6 ∧ e.2<6))) := by sorry
theorem bound (r : Row) (h : r ∈ table) : Relabel.within 6 r.1 := by sorry
theorem included (r : Row) (m : r ∈ rest) : r ∈ table := by sorry
theorem prism_row : Relabel.check 6 PrismWalk.s0 row2.1 [0,1,2,5,4,3] [0,1,2,5,4,3] := by sorry
variable {p : Nat} [NeZero p]
theorem prism_mass (hp : prime p) (odd : p%2=1) (big : 5≤p) : 2*H (Fin p) 6 row2.1 = (p:Int)*((p:Int)^2-1)*(30+2*character p) := by sorry
theorem member : row2 ∈ table := by sorry
theorem graph_sums (hp : prime p) (odd : p%2=1) (big : 5≤p) : 2*tabulate p 6 false rest = (p:Int)*((p:Int)^2-1)*(38*(p:Int)^2-255*p+608+6*character p) ∧ 2*tabulate p 6 true rest = (p:Int)*((p:Int)^2-1)*(161*(p:Int)^2-1740*p+4994+54*character p) := by sorry
end JoinSix
end
section
-- SixWords
open Lean.Grind Strata Residues PrismCount HexTerminal WheelSteps
namespace SixWords
noncomputable def red (p : Nat) [NeZero p] : Int :=
  (((solutions p 6).filter rr).length:Int)
noncomputable def blocked (p : Nat) [NeZero p] : Int :=
  (((solutions (2*p) 6).filter (oc p)).length:Int)
theorem at_three : red 3=61 ∧ blocked 3=3 := by sorry
variable {p : Nat} [NeZero p]
omit [NeZero p] in
theorem cancel_edges (big : 5≤p) (x y : Int) (a : (p:Int)*((p:Int)^2-1)*x = (p:Int)*((p:Int)^2-1)*y) : x=y := by sorry
theorem counts (hp : prime p) (odd : p%2=1) (big : 5≤p) : red p + 6*unrestricted p=38*(p:Int)^2-255*p+608+6*character p ∧ blocked p + 66*unrestricted p=161*(p:Int)^2-1740*p+4994+54*character p := by sorry
theorem at_five : red 5=265 ∧ blocked 5=133 := by sorry
theorem closed (hp : prime p) (odd : p%2=1) (big : 7≤p) : red p=38*(p:Int)^2-255*p+608+6*character p ∧ blocked p=161*(p:Int)^2-1740*p+4994+54*character p := by sorry
theorem original (hp : prime p) (odd : p%2=1) : (((solutions p 6).filter rr).length:Int) = (if p=3 then 61 else if p=5 then 265 else 38*(p:Int)^2-255*p+608+6*character p) ∧ (((solutions (2*p) 6).filter (oc p)).length:Int) = (if p=3 then 3 else if p=5 then 133 else 161*(p:Int)^2-1740*p+4994+54*character p) := by sorry
end SixWords
end
