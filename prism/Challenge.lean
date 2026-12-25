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
theorem forced (x y z : R) (a : fits x y z) (b : clean x y z) : x*y=2 ∧ (1-x)*z=1+x ∧ z*(1-y)= -2 := by sorry
theorem determinant (x y z : R) (a : x*y=2) (b : (1-x)*z=1+x) : x*(1-x)*(1+z-y*z)= -2 := by sorry
theorem recover (x y z : R) (odd : (2:R) ≠ 0) (a : fits x y z) (b : clean x y z) : x*x-x+2=0 ∧ branch x=(x,y,z) := by sorry
theorem extend (x : R) (odd : (2:R) ≠ 0) (q : x*x-x+2=0) :
    let y := 2*x⁻¹
    let z := (1+x)*(1-x)⁻¹
    fits x y z ∧ clean x y z := by sorry
def collapsed (R : Type) [Field R] : List (Point R) :=
  [(0,1,-1),(0,-1,-1),(0,1,1),(0,3,1),
   (1,0,0),(1,0,-2),(1,2,0),(1,2,2),
   (-1,0,0),(3,0,-2),(2,1,-1),(-2,-1,-1),(-1,-2,0),(2,1,-3)]
theorem bad (x y z : R) (odd : (2:R)≠0) : (x,y,z) ∈ collapsed R ↔ fits x y z ∧ ¬clean x y z := by sorry
theorem distinct (odd : (2:R)≠0) (three : (3:R)≠0) : (collapsed R).Nodup := by sorry
end Rim
end
section
-- Placements
open Lean.Grind Strata Rim
open scoped Classical
namespace Placements
variable {R : Type} [Field R] [DecidableEq R]
def roots (l : List R) := (l.filter (fun x => decide (x*x-x+2=0))).map branch
theorem nodup (l : List R) (nd : l.Nodup) : (roots l).Nodup := by sorry
theorem spec (l : List R) (full : ∀ x, x ∈ l) (odd : (2:R)≠0) (x y z : R) : (x,y,z) ∈ roots l ↔ fits x y z ∧ clean x y z := by sorry
def doubled (l : List (Point R)) : List (Param R) :=
  l.map (fun a => (1,a)) ++ l.map (fun a => (-1,a))
omit [DecidableEq R] in
theorem double_mem (l : List (Point R)) (t x y z : R) : (t,x,y,z) ∈ doubled l ↔ Cuts.sign t ∧ (x,y,z) ∈ l := by sorry
omit [DecidableEq R] in
theorem double_nd (l : List (Point R)) (nd : l.Nodup) (odd : (2:R)≠0) : (doubled l).Nodup := by sorry
theorem enumeration (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R)≠0) :
    let r := doubled (roots l)
    r.Nodup ∧ (∀ t x y z, (t,x,y,z) ∈ r ↔ Cuts.sign t ∧ fits x y z ∧ clean x y z) ∧
      (r.length:Int)=2+2*Roots.chi (-7:R) := by sorry
theorem all_maps (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : (2:R)≠0) (three : (3:R)≠0) :
    let r := doubled (roots l ++ collapsed R)
    r.Nodup ∧ (∀ t x y z, (t,x,y,z) ∈ r ↔ Cuts.sign t ∧ fits x y z) ∧
      (r.length:Int)=30+2*Roots.chi (-7:R) := by sorry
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
theorem base_ok : oriented (base R) := by sorry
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
theorem sym (a b : Vec R) (h : same a b) : same b a := by sorry
theorem trans (a b c : Vec R) (j : same a b) (k : same b c) : same a c := by sorry
theorem joint (a b c d : Vec R) (h : same a b) (k : same c d) : same a c ↔ same b d := by sorry
theorem rev (a b : Vec R) : sign (cross a b) ↔ sign (cross b a) := by sorry
theorem edges (a b c d : Vec R) (h : same a b) (k : same c d) : sign (cross a c) ↔ sign (cross b d) := by sorry
theorem transfer (P : Mat R) (q r : Quad R) (e : rel q r) : links P q ↔ links P r := by sorry
theorem separate (P : Mat R) (q r : Quad R) (e : rel q r) : apart P q ↔ apart P r := by sorry
theorem test (t x y z : R) (h : sign t) : links (base R) (draw (t,x,y,z)) ↔ fits x y z := by sorry
theorem no_repeat (t x y z : R) (h : sign t) : apart (base R) (draw (t,x,y,z)) ↔ clean x y z := by sorry
theorem unique (t x y z u v w r : R) (h : sign t) (k : sign u) (odd : (2:R)≠0) (e : rel (draw (t,x,y,z)) (draw (u,v,w,r))) : (t,x,y,z)=(u,v,w,r) := by sorry
theorem unit_side (a b : R) (h : sign a) : ∃ w : R, same (a,b) (1,w) := by sorry
theorem end_side (t a b : R) (h : sign t) (k : sign (cross (1,t) (a,b))) : ∃ z, same (a,b) (t*z,1+z) := by sorry
theorem parametrise (q : Quad R) (e : links (base R) q) : ∃ t x y z, sign t ∧ fits x y z ∧ rel q (draw (t,x,y,z)) := by sorry
theorem rel_sym (a b : Quad R) (e : rel a b) : rel b a := by sorry
theorem rel_trans (a b c : Quad R) (h : rel a b) (k : rel b c) : rel a c := by sorry
theorem adjacent (a b : Vec R) (e : sign (cross a b)) : ¬same a b := by sorry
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
theorem inverse (P : Mat R) (h : oriented P) (v : Vec R) : plane P (coords P v)=v ∧ coords P (plane P v)=v := by sorry
theorem det (P : Mat R) (h : oriented P) (v w : Vec R) : cross (plane P v) (plane P w) = cross v w := by sorry
theorem classes (P : Mat R) (h : oriented P) (v w : Vec R) : same (plane P v) (plane P w) ↔ same v w := by sorry
theorem equivalent (P : Mat R) (h : oriented P) (q r : Quad R) : rel (liftQ (plane P) q) (liftQ (plane P) r) ↔ rel q r := by sorry
theorem change_basis (P : Mat R) (h : oriented P) (q : Quad R) : (links P (liftQ (plane P) q) ↔ links (base R) q) ∧ (apart P (liftQ (plane P) q) ↔ apart (base R) q) := by sorry
theorem prism_drawing (P : Mat R) (h : oriented P) (q : Quad R) : links P q ∧ apart P q ↔ ∃ t x y z, sign t ∧ fits x y z ∧ clean x y z ∧ rel q (liftQ (plane P) (draw (t,x,y,z))) := by sorry
def represents (P : Mat R) (r : Param R) : Quad R := liftQ (plane P) (draw r)
def counts (P : Mat R) (n : Int) :=
  ∃ l : List (Param R), l.Nodup ∧ (l.length:Int)=n ∧
    (∀ q, links P q ∧ apart P q ↔ ∃ r ∈ l, rel q (represents P r)) ∧
    ∀ a ∈ l, ∀ b ∈ l, rel (represents P a) (represents P b) → a=b
theorem injective_count [DecidableEq R] (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R)≠0) (P : Mat R) (h : oriented P) : counts P (2+2*Roots.chi (-7:R)) := by sorry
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
theorem close (P : Mat R) (h : oriented P) (q : Quad R) (g : links P q) : closed P (tour P q) := by sorry
theorem chords (P : Mat R) (h : oriented P) (w : List R) (n : w.length=6) (a d c b u v : Vec R) (f : follows P (shift w) [a,d,c,b,u,v]) : (s0.all (flag w)) = true ↔ sign (cross (bot P) a) ∧ sign (cross (top P) c) ∧ sign (cross d b) := by sorry
theorem representation (w : List R) (a : solution w) (n : w.length=6) (f : s0.all (flag w)) : ∃ t x y z, sign t ∧ fits x y z ∧ follows (base R) (shift w) (tour (base R) (draw (t,x,y,z))) := by sorry
theorem lift (t x y z : R) (a : sign t) (b : fits x y z) : ∃ w : List R, (solution w ∧ w.length=6 ∧ s0.all (flag w)) ∧ follows (base R) (shift w) (tour (base R) (draw (t,x,y,z))) := by sorry
theorem single (P : Mat R) (w : List R) (q r : Quad R) (a : follows P w (tour P q)) (b : follows P w (tour P r)) : rel q r := by sorry
end PrismWalk
end
section
-- PrismCount
open Lean.Grind Cuts Rim Prism Bases Placements Anchors Arcs PrismWalk Strata Labelled Residues
open scoped Classical
namespace PrismCount
variable {R : Type} [Field R]
theorem match_count (A : List (Param R)) (W : List (List R)) (n : A.Nodup) (m : W.Nodup) (a : ∀ t x y z, (t,x,y,z) ∈ A ↔ sign t ∧ fits x y z) (b : ∀ w, w ∈ W ↔ solution w ∧ w.length=6 ∧ s0.all (flag w)) (odd : (2:R)≠0) : A.length=W.length := by sorry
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
theorem exact_num (s : S) : allow p 6 s=number p s := by sorry
theorem boundary : value 3=0 ∧ value 5=0 ∧ value 7=2 ∧ number 3 s0=22 := by sorry
theorem prime_count (hp : prime p) (odd : p%2=1) : value p=2+2*character p ∧ allow p 6 s0=value p+(if p=3 then 22 else 28) := by sorry
end PrismCount
end
section
-- PrismLabels
open PrismWalk PrismCount Diagonals Labelled Sieve Strata
namespace PrismLabels
def graph : S := [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)]
def joined (i j : Nat) : Bool := graph.contains (min i j,max i j)
def code := (List.range 6).flatMap fun i =>
  ((List.range 6).filter (fun j => i<j)).map (fun j => (i,j))
def next (a : Nat) (seen : List Nat) :=
  (List.range 6).filter (fun b => joined a b && !seen.contains b)
def listings := (List.range 6).flatMap fun a =>
  (next a [a]).flatMap fun b =>
  (next b [a,b]).flatMap fun c =>
  (next c [a,b,c]).flatMap fun d =>
  (next d [a,b,c,d]).flatMap fun e =>
  (next e [a,b,c,d,e]).filterMap fun f =>
    if joined f a then some [a,b,c,d,e,f] else none
def chords (l : List Nat) : S :=
  (testList 6).filter (fun ij => joined (l[ij.1]?.getD 6) (l[ij.2]?.getD 6))
def iso (s : S) : Prop := ∃ a b c d e f : Nat,
  [a,b,c,d,e,f].Perm (List.range 6) ∧
  joined a b ∧ joined b c ∧ joined c d ∧ joined d e ∧ joined e f ∧ joined f a ∧
  chords [a,b,c,d,e,f]=s
def isD (s : S) := [s0,s1,s2].contains s
theorem next_iff (a b : Nat) (k : List Nat) : b ∈ next a k ↔ b<6 ∧ joined a b ∧ b ∉ k := by sorry
theorem codeD : code.map (fun d => if joined d.1 d.2 then 1 else 2) = [1,1,1,2,2,1,2,1,2,2,2,1,1,1,1] := by sorry
theorem search : listings.length=6*2*3 ∧ listings.all (fun l => isD (chords l)) := by sorry
theorem identify (s : S) : iso s ↔ isD s := by sorry
theorem three : ((subsets (testList 6)).filter isD).Perm [s0,s1,s2] := by sorry
theorem binary : (solutions 2 6).length=11 ∧ allow 2 6 s0=2 ∧ allow 2 6 s1=2 ∧ allow 2 6 s2=2 := by sorry
def rim : S := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]
def pinned (s : S) :=
  ((words 3 4).filter (fun t =>
    let w := (0:Fin 3)::1::t
    (rim++s).all (fun d => w[d.1]? != w[d.2]?))).length
theorem colours : pinned []=11 ∧ pinned s0=2 ∧ pinned s1=2 ∧ pinned s2=2 := by sorry
theorem weights (s : S) (h : iso s) : s.length=3 ∧ -alt s=1 ∧ pinned s=2 ∧ allow 2 6 s=(pinned s:Int) ∧ -alt s*((solutions 2 6).length-allow 2 6 s)=9 := by sorry
end PrismLabels
end
section
-- HexPrism
open Lean.Grind Cuts Arcs Strata Labelled Sieve Diagonals PrismWalk PrismCount PrismLabels Residues
open scoped Classical
namespace HexPrism
variable {p : Nat} [NeZero p]
theorem shift_eq (m : Nat) [NeZero m] (n : Nat) (f g : List (Fin m) → Bool) (h : ∀ w : List (Fin m), w.length=n → solution w → f (Anchors.shift w)=g w) : ((solutions m n).filter f).length=((solutions m n).filter g).length := by sorry
theorem rotated (w : List (Fin p)) (n : w.length=6) (h : solution w) : s0.all (flag (Anchors.shift w))=s1.all (flag w) ∧ s1.all (flag (Anchors.shift w))=s2.all (flag w) := by sorry
theorem congruent : allow p 6 s0=allow p 6 s1 ∧ allow p 6 s1=allow p 6 s2 := by sorry
def loss (p : Nat) : Int := if p=3 then 22 else 28
theorem input (hp : prime p) (odd : p%2=1) (s : S) (h : iso s) : allow p 6 s=value p+loss p := by sorry
theorem normalized (hp : prime p) (odd : p%2=1) : ∃ E : List (Mat (Fin p)), ordered E ∧ ∀ s, iso s → Anchors.hom E 6 s=(E.length:Int)*(value p+loss p) := by sorry
def others := (subsets (testList 6)).filter fun s => !isD s
theorem outside : others.length=509 ∧ ∀ s ∈ others, ¬iso s := by sorry
theorem split_sum (l : List S) (f : S → Int) : total l f=total (l.filter isD) f+total (l.filter fun s => !isD s) f := by sorry
theorem triangular (f : S → Int) (u : Int) (h : ∀ s, iso s → f s=u) : total (subsets (testList 6)) f=total others f+3*u := by sorry
noncomputable def rRest (p : Nat) [NeZero p] : Int :=
  total others (fun s => (if s=[] then 0 else -alt s)*allow p 6 s)
noncomputable def oRest (p : Nat) [NeZero p] : Int :=
  total others (fun s => -alt s*((solutions 2 6).length-allow 2 6 s)*allow p 6 s)
theorem original (hp : prime p) (odd : p%2=1) : value p=2+2*character p ∧ (((solutions p 6).filter rr).length:Int) = rRest p+3*loss p+3*value p ∧ (((solutions (2*p) 6).filter (oc p)).length:Int) = oRest p+27*loss p+27*value p := by sorry
end HexPrism
end
section
-- DrawingD
open Lean.Grind Cuts Rim Prism PrismLabels PrismCount Strata Residues
namespace DrawingD
variable {R : Type} [CommRing R]
def verts (P : Mat R) (q : Quad R) :=
  [bot P,top P,q.1,q.2.1,q.2.2.1,q.2.2.2]
def obey (P : Mat R) (q : Quad R) :=
  let w := verts P q
  ∀ d ∈ graph, sign (cross (w[d.1]?.getD (0,0)) (w[d.2]?.getD (0,0)))
def valid (P : Mat R) (q : Quad R) :=
  obey P q ∧ (verts P q).Pairwise (fun u v => ¬same u v)
def equal (q r : Quad R) :=
  same q.1 r.1 ∧ same q.2.1 r.2.1 ∧ same q.2.2.1 r.2.2.1 ∧ same q.2.2.2 r.2.2.2
def classes (P : Mat R) (n : Int) :=
  ∃ l : List (Quad R), l.Nodup ∧ (l.length:Int)=n ∧
    (∀ q, valid P q ↔ ∃ r ∈ l, equal q r) ∧
    ∀ a ∈ l, ∀ b ∈ l, equal a b → a=b
theorem literal {K : Type} [Field K] (P : Mat K) (h : oriented P) (q : Quad K) : valid P q ↔ links P q ∧ apart P q := by sorry
theorem enumerate {K : Type} [Field K] (P : Mat K) (h : oriented P) (n : Int) (r : Bases.counts P n) : classes P n := by sorry
theorem D {p : Nat} [NeZero p] (hp : prime p) (odd : p%2=1) : ∀ P : Mat (Fin p), oriented P → classes P (value p) := by sorry
end DrawingD
end
section
-- DTerm
open Cuts Strata Labelled Diagonals Sieve PrismLabels PrismCount HexPrism Residues
namespace DTerm
theorem blocks {X : Type} (q : List (List X)) (ne : ∀ b ∈ q, b≠[]) : q.length≤q.flatten.length ∧ (q.length=q.flatten.length → ∀ b ∈ q, b.length=1) := by sorry
def stepDown (m n : Nat) :=
  n<m ∨ ∃ q ∈ Mobius.partitions (List.range m), n=q.length ∧ ¬∀ b ∈ q, b.length=1
theorem smaller (m n : Nat) (e : stepDown m n) : n<m := by sorry
def reach (m : Nat) : List Nat → Nat → Prop
  | [], k => m=k
  | n::t, k => stepDown m n ∧ reach n t k
theorem no_return (m n : Nat) (l : List Nat) (h : reach m l n) : n≤m ∧ (n=m → l=[]) := by sorry
theorem coefficients : total (subsets (testList 6)) (fun s => if isD s then -alt s else 0) = 3 ∧ total (subsets (testList 6)) (fun s => if isD s then -alt s*((solutions 2 6).length-allow 2 6 s) else 0) = 27 := by sorry
theorem prism {p : Nat} [NeZero p] (hp : prime p) (odd : p%2=1) : ∃ E : List (Mat (Fin p)), ordered E ∧ (∀ P ∈ E, DrawingD.classes P (value p)) ∧ (∀ s, iso s → Anchors.hom E 6 s=(E.length:Int)*(value p+loss p)) ∧ value p=2+2*character p ∧ (((solutions p 6).filter rr).length:Int) = rRest p+3*loss p+3*value p ∧ (((solutions (2*p) 6).filter (oc p)).length:Int) = oRest p+27*loss p+27*value p := by sorry
end DTerm
end
