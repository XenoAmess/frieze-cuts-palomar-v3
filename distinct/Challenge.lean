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
namespace CutBits
end CutBits
namespace Motions
end Motions
namespace CarrySeven
end CarrySeven
namespace SevenPack
end SevenPack
namespace SevenData
end SevenData
namespace HeptRows
end HeptRows
namespace FourCheck
end FourCheck
namespace SevenRest
end SevenRest
namespace Transfer
end Transfer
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
namespace Strip
end Strip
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
namespace Bundles
end Bundles
section
-- SevenLinear
open Lean.Grind Cuts Strata Weights Farey Embeddings GraphMass Residues Delete Integrate
open SevenData FourCheck Batches Assignments Computation Fibres
namespace SevenLinear
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
def base (o : Bool) (t : Int) :=
  if o then 406*t^3-7924*t^2+62062*t-100688 else 56*t^3-658*t^2+4060*t-6146
noncomputable def correction (T : Type) [CommRing T] (o : Bool) : Int :=
  (if o then -238 else -14) * FullMaps.mass T 6 (decode [1,102,103,114,115,123,124,135,145]) +
  (if o then 1120 else 56) * FullMaps.mass T 6 (decode [1,102,104,113,115,124,125,134,135,145]) +
  (if o then -903 else -49) * FullMaps.mass T 6 (decode [101,102,103,112,114,125,134,135,145]) +
  (if o then 651 else 35) * FullMaps.mass T 6 (decode [101,102,105,113,115,124,125,134,135,145]) +
  (if o then -532 else -28) * FullMaps.mass T 7 (decode [101,102,103,112,114,126,135,136,145,146,156]) +
  (if o then -147 else -7) * FullMaps.mass T 7 (decode [101,102,103,112,116,126,134,135,145,146,156]) +
  (if o then 294 else 14) * FullMaps.mass T 7 (decode [101,102,103,114,115,124,126,135,136,145,146,156]) +
  (if o then -252 else -14) * FullMaps.mass T 7 (decode [101,102,103,114,115,124,126,135,136,146,156]) +
  (if o then 1029 else 49) * FullMaps.mass T 7 (decode [101,102,104,113,115,124,126,135,136,145,146,156]) +
  (if o then 140 else 7) * FullMaps.mass T 7 (decode [101,102,106,113,116,124,126,135,136,145,146,156])
end SevenLinear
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
theorem apart_pairs (x : Config R) (l : List Nat) : apart x (pairs l) ↔ ∀ i ∈ l, ∀ j ∈ l, same (x i).x (x j).x → i=j := by sorry
theorem apart_normal (x : Config R) (h : Tests) : apart x (h.map norm) ↔ apart x h := by sorry
theorem agree (x : Config R) (h k : Tests) (c : similar h k) : apart x h ↔ apart x k := by sorry
theorem unforced (x : Config R) (g h : Tests) (t : holds x g) : apart x (plain g ++ h) ↔ apart x h := by sorry
theorem recode (x : Config R) (g h f k : Tests) (c : similar (tidy g) f) (e : similar (plain f ++ h) (plain f ++ k)) : (holds x g ∧ apart x h) ↔ (holds x f ∧ apart x k) := by sorry
theorem edit_apart (x : Config R) (i : Nat) (u v : Frame R) (h : same u.x v.x) (g : Tests) : apart (put x i u) g ↔ apart (put x i v) g := by sorry
theorem put_apart (x : Config R) (i a : Nat) (h : Tests) : apart (put x i (x a)) h ↔ apart x (replaceAt i a h) := by sorry
theorem erase (q : good X p) (l : List Nat) (g h : Tests) (a i : Nat) (d : a≠i) : sift X (i::l) g ((1,a,i)::h) = sift X (i::l) g h - sift X l (replaceAt i a g) (replaceAt i a h) := by sorry
theorem branch (q : good X p) (a i : Nat) {l m : List Nat} {g h f k : Tests} {u v : Int} (base : sift X l g h=u) (sub : sift X m f k=v) (c : a≠i ∧ l.Perm (i::m) ∧ similar (tidy (replaceAt i a g)) f=true ∧ similar (plain f ++ replaceAt i a h) (plain f ++ k)=true) : sift X l g ((1,a,i)::h)=u-v := by sorry
theorem start {l : List Nat} {g : Tests} {v : Int} (a : card X l g=v) : sift X l g []=v := by sorry
theorem finish {l : List Nat} {g h : Tests} {v : Int} (a : sift X l g h=v) (t : similar (plain g ++ pairs l) (plain g ++ h)) : inj X l g=v := by sorry
theorem blocked (q : good X p) (l : List Nat) (g h : Tests) (a b c d : Nat) (t : contains g [(1,a,b),(1,a,c),(1,a,d),(1,b,c),(1,b,d),(1,c,d)]) : sift X l g h=0 := by sorry
theorem conflict (X : List (Frame R)) (l : List Nat) (g h : Tests) (a b : Nat) (t : contains g [(1,a,b),(0,a,b)]) : sift X l g h=0 := by sorry
end Separate
end
section
-- DistinctRows
open Lean.Grind Farey Assignments Fusion Integrate Rules Computation Transfer Fibres Strip Separate
namespace DistinctRows
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
theorem exactB (q : good X p) : inj X [0,1,2,3,4,5] (decode [1,102,103,114,115,123,124,135,145]) = ((-6)*p)*(X.length:Int) + massB X := by sorry
theorem exactC (q : good X p) : inj X [0,1,2,3,4,5] (decode [1,102,104,113,115,124,125,134,135,145]) = massC X := by sorry
theorem exactD (q : good X p) : inj X [0,1,2,3,4,5] (decode [101,102,103,112,114,125,134,135,145]) = ((-28)*p)*(X.length:Int) + massD X := by sorry
theorem exactE (q : good X p) : inj X [0,1,2,3,4,5] (decode [101,102,105,113,115,124,125,134,135,145]) = massE X := by sorry
theorem exactF (q : good X p) : inj X [0,1,2,3,4,5,6] (decode [101,102,103,112,114,126,135,136,145,146,156]) = ((-28)*p + (-4)*p*p)*(X.length:Int) + ((-1))*massE X + massF X := by sorry
theorem exactG (q : good X p) : inj X [0,1,2,3,4,5,6] (decode [101,102,103,112,116,126,134,135,145,146,156]) = ((-4))*massE X + massG X := by sorry
theorem exactH (q : good X p) : inj X [0,1,2,3,4,5,6] (decode [101,102,103,114,115,124,126,135,136,145,146,156]) = ((-3))*massE X + massH X := by sorry
theorem exactI (q : good X p) : inj X [0,1,2,3,4,5,6] (decode [101,102,103,114,115,124,126,135,136,146,156]) = ((-20)*p + (-10)*p*p)*(X.length:Int) + ((-2))*massE X + massI X := by sorry
theorem exactK (q : good X p) : inj X [0,1,2,3,4,5,6] (decode [101,102,104,113,115,124,126,135,136,145,146,156]) = ((-2))*massE X + massK X := by sorry
theorem exactL (q : good X p) : inj X [0,1,2,3,4,5,6] (decode [101,102,106,113,116,124,126,135,136,145,146,156]) = ((-20)*p)*(X.length:Int) + massL X := by sorry
end DistinctRows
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
theorem stable (n : Nat) (g : Tests) (b : bounded n g) (x y : MapV R) (e : alike n x y) : valid n g x ↔ valid n g y := by sorry
theorem agree (n : Nat) (g : Tests) (b : bounded n g) (L M : List (MapV R)) (a : Embeddings.index n [] L) (c : Embeddings.index n [] M) : number n L g=number n M g := by sorry
noncomputable def value (T : Type) [CommRing T] (n : Nat) (g : Tests) : Int :=
  if e : ∃ L : List (MapV T), Embeddings.index n [] L then number n (Classical.choose e) g else 0
variable {K : Type} [Field K]
theorem eval (X : List (Frame K)) (n : Nat) (g : Tests) : number n (maps X n) g=Separate.inj X (List.range n) g := by sorry
theorem from_index (n : Nat) (g : Tests) (b : bounded n g) (L : List (MapV R)) (h : Embeddings.index n [] L) : value R n g = number n L g := by sorry
theorem from_transversal (X : List (Frame K)) (h : transversal X) (n : Nat) (g : Tests) (b : bounded n g) : value K n g = Separate.inj X (List.range n) g := by sorry
end DistinctIndex
end
section
-- SmallIndex
open Lean.Grind Farey Cuts Strata Sieve Labelled Embeddings IndexSum Assignments Delete FullMaps
open scoped Classical
open DistinctIndex Residues Computation
namespace SmallIndex
def colour (v : V (Fin 3)) : Fin 4 :=
  if v.1=0 then 0 else if v.2=0 then 1 else if v.1=v.2 then 2 else 3
theorem identify : ∀ a b c d : Fin 3, (a,b) ≠ (0,0) → (c,d) ≠ (0,0) → colour (a,b) = colour (c,d) → (a,b)=(c,d) ∨ (a,b)=Cuts.flip (c,d) := by sorry
theorem repeated (x : MapV (Fin 3)) (n : Nat) (v : live n x) (h : 5 ≤ n) : ¬uniqueImages n x := by sorry
theorem too_many (n : Nat) (g : Tests) (h : 5≤n) : value (Fin 3) n g=0 := by sorry
def test (x : MapV (Fin 3)) :=
  [0,1,2,3].all fun i => [0,1,2,3].all fun j =>
    decide (i≥j) || decide (cross (x i) (x j) = 1 ∨ cross (x i) (x j) = -1)
def tetra := decode [101,102,103,112,113,123]
theorem character (x : MapV (Fin 3)) : valid 4 tetra x ↔ test x = true := by sorry
theorem three : prime 3 := by sorry
theorem tetra_value : value (Fin 3) 4 tetra = 24 := by sorry
end SmallIndex
end
section
-- SevenTable
open Lean.Grind Cuts Strata Weights Farey Embeddings GraphMass Residues Delete Integrate
open Assignments Computation Fibres DistinctRows DistinctIndex Separate
namespace SevenTable
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
def mainTerm (o : Bool) (p : Int) :=
  if o then 406*p^3-7924*p^2+57414*p-144536 else 56*p^3-658*p^2+3808*p-8526
noncomputable def residual (T : Type) [CommRing T] (o : Bool) (p : Int) : Int :=
  (if o then 294*p^2-6020*p+31738 else 14*p^2-294*p+1603) * value T 4 (decode [101,102,103,112,113,123]) +
  (if o then -238 else -14) * value T 6 (decode [1,102,103,114,115,123,124,135,145]) +
  (if o then 1120 else 56) * value T 6 (decode [1,102,104,113,115,124,125,134,135,145]) +
  (if o then -903 else -49) * value T 6 (decode [101,102,103,112,114,125,134,135,145]) +
  (if o then 1967 else 91) * value T 6 (decode [101,102,105,113,115,124,125,134,135,145]) +
  (if o then -532 else -28) * value T 7 (decode [101,102,103,112,114,126,135,136,145,146,156]) +
  (if o then -147 else -7) * value T 7 (decode [101,102,103,112,116,126,134,135,145,146,156]) +
  (if o then 294 else 14) * value T 7 (decode [101,102,103,114,115,124,126,135,136,145,146,156]) +
  (if o then -252 else -14) * value T 7 (decode [101,102,103,114,115,124,126,135,136,146,156]) +
  (if o then 294 else 14) * value T 7 (decode [101,102,104,112,115,126,134,135,136,145,146,156]) +
  (if o then 1029 else 49) * value T 7 (decode [101,102,104,113,115,124,126,135,136,145,146,156]) +
  (if o then 140 else 7) * value T 7 (decode [101,102,106,113,116,124,126,135,136,145,146,156])
noncomputable def rhs (n : Nat) [NeZero n] (o : Bool) : Int :=
  (n:Int)*((n:Int)^2-1)*mainTerm o n+2*residual (Fin n) o n
theorem exactA (q : good X p) : inj X [0,1,2,3] (decode [101,102,103,112,113,123]) = 0 := by sorry
theorem exactJ (q : good X p) : inj X [0,1,2,3,4,5,6] (decode [101,102,104,112,115,126,134,135,136,145,146,156]) = 0 := by sorry
theorem translate (q : good X p) (size : 2*(X.length:Int)=p^2-1) (o : Bool) : p*(p^2-1)*SevenLinear.base o p+2*SevenLinear.correction R o = p*(p^2-1)*mainTerm o p+2*residual R o p := by sorry
theorem regular {n : Nat} [NeZero n] (hp : prime n) (big : 5≤n) (o : Bool) : (n:Int)*((n:Int)^2-1)*SevenLinear.base o n+2*SevenLinear.correction (Fin n) o = rhs n o := by sorry
theorem small (o : Bool) : rhs 3 o = if o then 0 else 24*182 := by sorry
theorem from_words {n : Nat} [NeZero n] (hp : prime n) (odd : n%2=1) : (n:Int)*((n:Int)^2-1)*(((solutions n 7).filter rr).length:Int) = rhs n false ∧ (n:Int)*((n:Int)^2-1)*(((solutions (2*n) 7).filter (oc n)).length:Int) = rhs n true := by sorry
end SevenTable
end
