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
theorem symm (u v : V R) (h : same u v) : same v u := by sorry
theorem compose (u v w : V R) (h : same u v) (e : same v w) : same u w := by sorry
theorem swap_edge (u v : V R) : edge u v ↔ edge v u := by sorry
theorem keep (u v a b : V R) (h : same u a) (k : same v b) : edge u v ↔ edge a b := by sorry
def cycle (n : Nat) : Graph :=
  (0,n-1)::(List.range (n-1)).map (fun i => (i,i+1))
theorem border (n : Nat) (x : MapV R) : satisfies (cycle n) x ↔ edge (x 0) (x (n-1)) ∧ ∀ i, i+1<n → edge (x i) (x (i+1)) := by sorry
def live (n : Nat) (x : MapV R) := ∀ i<n, x i≠(0,0)
def index (n : Nat) (g : Graph) (L : List (MapV R)) :=
  (∀ x ∈ L, live n x ∧ satisfies g x) ∧
  ∀ y, live n y ∧ satisfies g y → total L (fun x => hit (decide (alike n x y)))=1
def realizes (R : Type) [CommRing R] (n : Nat) (g : Graph) (m : Int) :=
  ∃ L : List (MapV R), index n g L ∧ (L.length:Int)=m
theorem canonical (n : Nat) (g : Graph) (a b : Int) (ha : realizes R n g a) (hb : realizes R n g b) : a=b := by sorry
noncomputable def H (R : Type) [CommRing R] (n : Nat) (g : Graph) : Int :=
  if h : ∃ m, realizes R n g m then Classical.choose h else 0
theorem evaluate (n : Nat) (g : Graph) (m : Int) (r : realizes R n g m) : H R n g=m := by sorry
end Embeddings
end
section
-- WalkIndex
open Lean.Grind Cuts Embeddings Anchors
namespace WalkIndex
variable {R : Type} [CommRing R]
def pos (P : Mat R) (z : List (V R)) (i : Nat) : V R :=
  ((bot P::top P::z)[i]?).getD (0,0)
theorem step_pos (P : Mat R) (u : V R) (z : List (V R)) (i : Nat) : pos P (u::z) (i+1) = pos (appendV P u) z i := by sorry
theorem reading (P : Mat R) (z : List (V R)) (i : Nat) (h : i≤z.length) : bot (lastFrame P (z.take i))=pos P z i ∧ top (lastFrame P (z.take i))=pos P z (i+1) := by sorry
theorem walk_edges (P : Mat R) (z : List (V R)) : walks P z ↔ ∀ i, 0<i → i≤z.length → edge (pos P z i) (pos P z (i+1)) := by sorry
theorem closed_ends (P : Mat R) (z : List (V R)) (n : Nat) (l : z.length=n) : closed P z ↔ walks P z ∧ same (pos P z n) (bot P) ∧ same (pos P z (n+1)) (top P) := by sorry
theorem cycle_ok (P : Mat R) (h : oriented P) (z : List (V R)) (c : closed P z) (n : Nat) (l : z.length=n) (hn : 3≤n) : satisfies (cycle n) (pos P z) := by sorry
theorem chord (P : Mat R) (z : List (V R)) (w : List R) (n : Nat) (l : z.length=n) (len : w.length=n) (h : oriented P) (f : follows P (shift w) z) (i j : Nat) (a : Frieze.diagonal n i j) : edge (pos P z i) (pos P z j) ↔ Arcs.flag w (i,j) = true := by sorry
theorem chord_list (P : Mat R) (z : List (V R)) (w : List R) (n : Nat) (l : z.length=n) (len : w.length=n) (h : oriented P) (f : follows P (shift w) z) (s : Graph) (a : admissible n s) : satisfies s (pos P z) ↔ s.all (Arcs.flag w) := by sorry
theorem append_ok (g s : Graph) (x : MapV R) : satisfies (g++s) x ↔ satisfies g x ∧ satisfies s x := by sorry
theorem bounded (n : Nat) (s : Graph) (a : admissible n s) (d : Nat × Nat) (h : d ∈ s) : d.1<n ∧ d.2<n := by sorry
theorem copy (n : Nat) (s : Graph) (a : admissible n s) (x y : MapV R) (h : alike n x y) (g : satisfies s x) : satisfies s y := by sorry
theorem equiv_iff (z w : List (V R)) (h : z.length=w.length) : Cuts.equiv z w ↔ ∀ i<z.length, same (z[i]?.getD (0,0)) (w[i]?.getD (0,0)) := by sorry
theorem matching (P : Mat R) (z w : List (V R)) (n : Nat) (lz : z.length=n) (lw : w.length=n) (cz : closed P z) (cw : closed P w) : Cuts.equiv z w ↔ alike n (pos P z) (pos P w) := by sorry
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
omit [CommRing R] in
theorem tour_length (n : Nat) (x : MapV R) : (tour n x).length=n := by sorry
theorem place (P : Mat R) (n : Nat) (hn : 3≤n) (x : MapV R) (m : start P x) (i : Nat) (a : i<n+2) : same (pos P (tour n x) i) (extend n x i) := by sorry
theorem inside (P : Mat R) (n : Nat) (hn : 3≤n) (x : MapV R) (m : start P x) : alike n (pos P (tour n x)) x := by sorry
theorem closed_tour (P : Mat R) (n : Nat) (hn : 3≤n) (x : MapV R) (m : start P x) (g : satisfies (cycle n) x) : closed P (tour n x) := by sorry
theorem recover_word (P : Mat R) (h : oriented P) (n : Nat) (hn : 3≤n) (s : Graph) (a : admissible n s) (x : MapV R) (m : start P x) (g : satisfies (cycle n++s) x) : ∃ w, w.length=n ∧ solution w ∧ s.all (Arcs.flag w) ∧ alike n (pos P (route P w)) x ∧ ∀ v, v.length=n → solution v → alike n (pos P (route P v)) x → v=w := by sorry
theorem nonzero (h : (0:R)≠1) (u v : V R) (e : edge u v) : u ≠ (0,0) := by sorry
theorem cycle_live (h : (0:R)≠1) (n : Nat) (hn : 3≤n) (x : MapV R) (g : satisfies (cycle n) x) : live n x := by sorry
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
theorem restrict (P : Mat (Fin p)) (h : oriented P) (n : Nat) (hn : 3≤n) (s : Graph) (a : admissible n s) (x : A p) (m : x ∈ sectionAt P n s) : satisfies (cycle n++s) x := by sorry
theorem mass_one (P : Mat (Fin p)) (h : oriented P) (n : Nat) (hn : 3≤n) (s : Graph) (a : admissible n s) (x : A p) (g : satisfies (cycle n++s) x) : total (sectionAt P n s) (fun y => hit (decide (alike n y x))) = hit (decide (same (x 0) (bot P))) * hit (decide (same (top P) (x 1))) := by sorry
theorem realize (nz : (0:Fin p)≠1) (E : List (Mat (Fin p))) (fe : frames E) (n : Nat) (hn : 3≤n) (s : Graph) (a : admissible n s) : realizes (Fin p) n (cycle n++s) ((E.length:Int)*allow p n s) := by sorry
theorem index_odd (hp : Residues.prime p) (odd : p%2=1) : ∃ E : List (Mat (Fin p)), Residues.ordered E ∧ frames E := by sorry
def binary : List (Mat (Fin 2)) :=
  [⟨0,1,1,0⟩,⟨1,0,0,1⟩,⟨1,1,1,0⟩,⟨1,0,1,1⟩,⟨1,1,0,1⟩,⟨0,1,1,1⟩]
theorem index_two : frames binary := by sorry
theorem by_edges (n : Nat) (hn : 3≤n) (s : Graph) (a : admissible n s) : H (Fin 2) n (cycle n++s)=6*allow 2 n s := by sorry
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
theorem image (s t : Graph) (f : Nat → Nat) (h : (s.map (mark f)).Perm t) (x : MapV R) : satisfies t x ↔ satisfies s (x ∘ f) := by sorry
theorem rename_index (n : Nat) (s t : Graph) (f g : Nat → Nat) (p : permutes n f g) (b : within n s) (e : (s.map (mark f)).Perm t) (L : List (MapV R)) (r : index n s L) : index n t (L.map (fun x => x ∘ g)) := by sorry
theorem rename (n : Nat) (s t : Graph) (f g : Nat → Nat) (p : permutes n f g) (b : within n s) (e : (s.map (mark f)).Perm t) (m : Int) (r : realizes R n s m) : realizes R n t m := by sorry
theorem cycle_within (n : Nat) (hn : 3≤n) (s : Graph) (a : Anchors.admissible n s) : within n (cycle n++s) := by sorry
def toIndex (l : List Nat) (i : Nat) := l[i]?.getD 0
def check (n : Nat) (s t : Graph) (l r : List Nat) :=
  (List.range n).all (fun i =>
    let f := toIndex l
    let g := toIndex r
    decide (f i<n ∧ g i<n ∧ f (g i)=i ∧ g (f i)=i)) &&
    decide (((cycle n++s).map (mark (toIndex l))).Perm t)
theorem transport (n : Nat) (hn : 3≤n) (s t : Graph) (l r : List Nat) (a : Anchors.admissible n s) (h : check n s t l r) (m : Int) (v : realizes R n (cycle n++s) m) : realizes R n t m := by sorry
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
theorem valid (k : Nat) (s : Graph) : (select k s).Sublist s := by sorry
theorem admissible (n k : Nat) : Anchors.admissible n (cuts n k) := by sorry
def binary (n : Nat) :=
  (words 2 n).filter fun w =>
    let t := M w
    decide ((t.a=1 ∨ t.a= -1) ∧ t.b=0 ∧ t.c=0 ∧ t.d=t.a)
def compatible (B : List (List (Fin 2))) (s : Graph) : Int :=
  (B.filter fun w => s.all fun d =>
    let x := K (middle w d)
    decide (x=1 ∨ x= -1)).length
theorem binary_exact (n : Nat) : solutions 2 n=binary n := by sorry
theorem compatible_exact (n : Nat) (s : Graph) : allow 2 n s=compatible (binary n) s := by sorry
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
theorem member (l : List Nat) (k : Nat) : (mask l).testBit k = true ↔ k ∈ l := by sorry
theorem bijective (a b : List Nat) (nd : a.Nodup) (h : a ⊆ b) (e : a.length=b.length) : a.Perm b := by sorry
theorem coverage (l : List Nat) (n : Nat) (e : l.length=n) (m : mask l = 2^n-1) : (List.range n).Perm l := by sorry
end Batches
end
section
-- Weights
open Lean.Grind Cuts Strata Sieve Embeddings Diagonals Labelled Arcs Batches GraphMass
open scoped Classical
namespace Weights
variable {p : Nat} [NeZero p]
theorem tested (E : List (Mat (Fin p))) (f : frames E) (nz : (0:Fin p)≠1)
    (n : Nat) (hn : 3≤n) (t : Graph) (r : Int) (u : Witness) (m : test n t r u) :
    let s := cuts n u.1
    s≠[] ∧ -alt s=r ∧
    realizes (Fin p) n t ((E.length:Int)*allow p n s) ∧
    H (Fin p) n t = (E.length:Int)*allow p n s ∧ H (Fin 2) n t=6*allow 2 n s := by sorry
noncomputable def term (p : Nat) [NeZero p] (n : Nat) (o : Bool) (s : Graph) : Int :=
  (if o then -alt s*((solutions 2 n).length-allow 2 n s)
      else if s=[] then 0 else -alt s)*allow p n s
def coeff (o : Bool) (row : Row) := if o then row.2.2.1 else row.2.1
theorem block (E : List (Mat (Fin p))) (f : frames E) (nz : (0:Fin p)≠1) (n : Nat) (hn : 3≤n) (B : List (List (Fin 2))) (be : Batches.binary n=B) (row : Row) (m : check n B row) (o : Bool) : total (keys row) (fun k => (E.length:Int)*term p n o (cuts n k)) = coeff o row * H (Fin p) n row.1 := by sorry
theorem empty (p : Nat) [NeZero p] (n : Nat) (o : Bool) : term p n o []=0 := by sorry
noncomputable def tabulate (p : Nat) [NeZero p] (n : Nat) (o : Bool) (rows : List Row) :=
  total rows (fun r => coeff o r * H (Fin p) n r.1)
theorem collect (E : List (Mat (Fin p))) (f : frames E) (nz : (0:Fin p)≠1) (n : Nat) (hn : 3≤n) (o : Bool) (B : List (List (Fin 2))) (be : Batches.binary n=B) (rows : List Row) (m : rows.all (check n B)) (u : ((0::rows.flatMap keys).map (cuts n)).Perm (subsets (testList n))) (v : cuts n 0=[]) : (E.length:Int)*total (subsets (testList n)) (term p n o)=tabulate p n o rows := by sorry
theorem original (hp : Residues.prime p) (odd : p%2=1) (n : Nat) (hn : 5≤n) (B : List (List (Fin 2))) (be : Batches.binary n=B) (rows : List Row) (m : rows.all (check n B)) (u : ((0::rows.flatMap keys).map (cuts n)).Perm (subsets (testList n))) (v : cuts n 0=[]) : ∃ E : List (Mat (Fin p)), Residues.ordered E ∧ (E.length:Int)*(((solutions p n).filter rr).length:Int)=tabulate p n false rows ∧ (E.length:Int)*(((solutions (2*p) n).filter (oc p)).length:Int)=tabulate p n true rows := by sorry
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
theorem row0_ok : check 6 words2 row0 := by sorry
theorem row1_ok : check 6 words2 row1 := by sorry
theorem row2_ok : check 6 words2 row2 := by sorry
theorem row3_ok : check 6 words2 row3 := by sorry
theorem row4_ok : check 6 words2 row4 := by sorry
theorem row5_ok : check 6 words2 row5 := by sorry
theorem row6_ok : check 6 words2 row6 := by sorry
theorem row7_ok : check 6 words2 row7 := by sorry
theorem row8_ok : check 6 words2 row8 := by sorry
theorem row9_ok : check 6 words2 row9 := by sorry
theorem row10_ok : check 6 words2 row10 := by sorry
theorem row11_ok : check 6 words2 row11 := by sorry
theorem row12_ok : check 6 words2 row12 := by sorry
theorem row13_ok : check 6 words2 row13 := by sorry
theorem row14_ok : check 6 words2 row14 := by sorry
theorem row15_ok : check 6 words2 row15 := by sorry
theorem row16_ok : check 6 words2 row16 := by sorry
theorem row17_ok : check 6 words2 row17 := by sorry
theorem row18_ok : check 6 words2 row18 := by sorry
theorem row19_ok : check 6 words2 row19 := by sorry
theorem row20_ok : check 6 words2 row20 := by sorry
theorem row21_ok : check 6 words2 row21 := by sorry
theorem row22_ok : check 6 words2 row22 := by sorry
theorem row23_ok : check 6 words2 row23 := by sorry
theorem row24_ok : check 6 words2 row24 := by sorry
theorem row25_ok : check 6 words2 row25 := by sorry
theorem row26_ok : check 6 words2 row26 := by sorry
theorem row27_ok : check 6 words2 row27 := by sorry
theorem row28_ok : check 6 words2 row28 := by sorry
theorem row29_ok : check 6 words2 row29 := by sorry
theorem row30_ok : check 6 words2 row30 := by sorry
theorem row31_ok : check 6 words2 row31 := by sorry
theorem row32_ok : check 6 words2 row32 := by sorry
theorem row33_ok : check 6 words2 row33 := by sorry
theorem row34_ok : check 6 words2 row34 := by sorry
theorem row35_ok : check 6 words2 row35 := by sorry
theorem row36_ok : check 6 words2 row36 := by sorry
theorem row37_ok : check 6 words2 row37 := by sorry
theorem row38_ok : check 6 words2 row38 := by sorry
theorem row39_ok : check 6 words2 row39 := by sorry
theorem row40_ok : check 6 words2 row40 := by sorry
theorem row41_ok : check 6 words2 row41 := by sorry
theorem row42_ok : check 6 words2 row42 := by sorry
theorem row43_ok : check 6 words2 row43 := by sorry
theorem row44_ok : check 6 words2 row44 := by sorry
theorem row45_ok : check 6 words2 row45 := by sorry
theorem row46_ok : check 6 words2 row46 := by sorry
def table : List Row := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46]
theorem checked : table.all (check 6 words2) := by sorry
theorem first : binary 6=words2 := by sorry
theorem size : table.length=47 ∧ (table.flatMap keys).length=511 := by sorry
theorem distinct : (table.map Prod.fst).Nodup := by sorry
theorem complete : mask (0::table.flatMap keys)=2^512-1 := by sorry
theorem raw : (List.range 512).map (cuts 6)=subsets (testList 6) := by sorry
end HexData
end
section
-- HexRows
open Cuts Embeddings Strata Diagonals Sieve Batches HexData Weights Residues GraphMass
namespace HexRows
variable {p : Nat} [NeZero p]
theorem positions : (List.range 512).Perm (0::table.flatMap keys) := by sorry
theorem labelled : ((0::table.flatMap keys).map (cuts 6)).Perm (subsets (testList 6)) := by sorry
theorem representatives (hp : prime p) (odd : p%2=1) (row : Row) (m : row ∈ table) : realizes (Fin p) 6 row.1 (H (Fin p) 6 row.1) := by sorry
theorem normalized (hp : prime p) (odd : p%2=1) : ∃ E : List (Mat (Fin p)), ordered E ∧ (E.length:Int)*(((solutions p 6).filter rr).length:Int)=tabulate p 6 false table ∧ (E.length:Int)*(((solutions (2*p) 6).filter (oc p)).length:Int)=tabulate p 6 true table := by sorry
theorem counts (hp : prime p) (odd : p%2=1) : (p:Int)*((p:Int)^2-1)*(((solutions p 6).filter rr).length:Int)=2*tabulate p 6 false table ∧ (p:Int)*((p:Int)^2-1)*(((solutions (2*p) 6).filter (oc p)).length:Int)=2*tabulate p 6 true table := by sorry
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
theorem initial (P : Mat R) : ray P 0=top P := by sorry
theorem normal (P : Mat R) (h : oriented P) (x : R) : cross (bot P) (ray P x)=1 := by sorry
theorem difference (P : Mat R) (h : oriented P) (x y : R) : cross (ray P x) (ray P y) = x-y := by sorry
theorem represented (P : Mat R) (h : oriented P) (v : V R) (e : edge (bot P) v) : ∃ x, same v (ray P x) := by sorry
theorem unique (P : Mat R) (h : oriented P) (x y : R) : same (ray P x) (ray P y) ↔ x=y := by sorry
theorem one_to_one (P : Mat R) (h : oriented P) (t u : Four R) (r : alike 6 (render P t) (render P u)) : t=u := by sorry
theorem formula (P : Mat R) (h : oriented P) (t : Four R) : satisfies wheel (render P t) ↔ accepts t := by sorry
theorem complete (P : Mat R) (h : oriented P) (x : MapV R) (m : start P x) (g : satisfies wheel x) : ∃ t, accepts t ∧ alike 6 (render P t) x := by sorry
def inject (x : MapV R) :=
  ((List.range 6).map x).Pairwise (fun a b => ¬same a b)
theorem injection (P : Mat R) (h : oriented P) (nz : (0:R)≠1) (t : Four R) : inject (render P t) ↔ simple t := by sorry
theorem criterion (x : MapV R) : inject x ↔ ∀ i j : Nat, i<j → j<6 → ¬same (x i) (x j) := by sorry
theorem invariant (x y : MapV R) (a : alike 6 x y) : inject x ↔ inject y := by sorry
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
theorem sample (t : Four (Fin p)) : t ∈ samples p ↔ accepts t := by sorry
theorem no_dup (h : 3 ≤ p) : (samples p).Nodup := by sorry
theorem excluded (h : 7 ≤ p) (t : Four (Fin p)) : ¬accepts t := by sorry
def unrestricted (p : Nat) : Int := if p=3 then 10 else if p=5 then 2 else 0
def injectionCount (p : Nat) : Int := if p=5 then 2 else 0
theorem three : ((samples 3).length:Int)=unrestricted 3 ∧ ((strict 3).length:Int)=injectionCount 3 := by sorry
theorem five : ((samples 5).length:Int)=unrestricted 5 ∧ ((strict 5).length:Int)=injectionCount 5 := by sorry
theorem values (hp : prime p) (odd : p%2=1) : ((samples p).length:Int)=unrestricted p ∧ ((strict p).length:Int)=injectionCount p := by sorry
end WheelSteps
end
section
-- WheelMass
open Lean.Grind Cuts Strata Sieve Labelled Embeddings WalkCover Wheel WheelSteps Residues GraphMass
open scoped Classical
namespace WheelMass
variable {p : Nat} [NeZero p]
noncomputable def score (x : A p) := hit (decide (inject x))
theorem weight (P : Mat (Fin p)) (h : oriented P) (nz : (0:Fin p)≠1) : total ((samples p).map (render P)) score=((strict p).length:Int) := by sorry
theorem unique_mass (P : Mat (Fin p)) (h : oriented P) (k : 3 ≤ p) (x : A p) (g : satisfies wheel x) : total ((samples p).map (render P)) (fun y => hit (decide (alike 6 y x))) = hit (decide (same (x 0) (bot P))) * hit (decide (same (top P) (x 1))) := by sorry
theorem wheel_index (hp : prime p) (odd : p%2=1) (E : List (Mat (Fin p))) (fe : frames E) : ∃ L : List (A p), index 6 wheel L ∧ (L.length:Int)=(E.length:Int)*unrestricted p ∧ total L score=(E.length:Int)*injectionCount p := by sorry
theorem unchanged (f g : Nat → Nat) (r : Relabel.permutes 6 f g) (x : A p) : score (x ∘ g) = score x := by sorry
theorem scale_right {X : Type} (l : List X) (u : Int) (f : X → Int) : total l (fun a => f a * u) = total l f * u := by sorry
theorem independent (s : Graph) (L K : List (A p)) (u : index 6 s L) (v : index 6 s K) : total L score=total K score := by sorry
end WheelMass
end
section
-- HexTerminal
open Lean.Grind Cuts Embeddings Strata Diagonals Sieve Batches HexData Weights Residues GraphMass
open Wheel WheelMass WheelSteps
namespace HexTerminal
variable {p : Nat} [NeZero p]
theorem row_is_wheel : Relabel.check 6 spokes row9.1 [5,0,1,3,4,2] [1,2,5,3,4,0] := by sorry
theorem wheel_value (hp : prime p) (odd : p%2=1) (E : List (Mat (Fin p))) (fe : frames E) : H (Fin p) 6 row9.1=(E.length:Int)*unrestricted p ∧ ∀ K : List (A p), index 6 row9.1 K → total K score=(E.length:Int)*injectionCount p := by sorry
theorem coded_E (hp : prime p) (odd : p%2=1) : ∃ L : List (A p), index 6 row9.1 L ∧ 2*total L score=(p:Int)*((p:Int)^2-1)*(if p=5 then 2 else 0) := by sorry
def rest := table.take 9 ++ table.drop 10
theorem remove (p : Nat) [NeZero p] (o : Bool) (A B : List Row) : tabulate p 6 o (A ++ row9 :: B) = tabulate p 6 o (A ++ B) + coeff o row9 * H (Fin p) 6 row9.1 := by sorry
theorem split (p : Nat) [NeZero p] (o : Bool) : tabulate p 6 o table=tabulate p 6 o rest + (if o then -66 else -6) * H (Fin p) 6 row9.1 := by sorry
theorem from_words (hp : prime p) (odd : p%2=1) : (p:Int)*((p:Int)^2-1)*((((solutions p 6).filter rr).length:Int)+6*unrestricted p) = 2*tabulate p 6 false rest ∧ (p:Int)*((p:Int)^2-1)*((((solutions (2*p) 6).filter (oc p)).length:Int)+66*unrestricted p) = 2*tabulate p 6 true rest := by sorry
end HexTerminal
end
