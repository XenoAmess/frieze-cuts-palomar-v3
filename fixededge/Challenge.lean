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
namespace WheelMass
end WheelMass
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
namespace Fusion
end Fusion
namespace Integrate
end Integrate
namespace Collisions
end Collisions
namespace Rules
end Rules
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
namespace Fibres
end Fibres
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
namespace Separate
end Separate
namespace DistinctRows
end DistinctRows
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
namespace SmallIndex
end SmallIndex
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
end SevenTable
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
namespace HexData
end HexData
namespace HexRows
end HexRows
namespace HexTerminal
end HexTerminal
namespace Eliminate
end Eliminate
namespace SumRows
end SumRows
namespace JoinSix
end JoinSix
namespace SixWords
end SixWords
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
theorem equivalent {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b) (P : Mat R) (x y : MapV R) (e : alike n x y) : meets n g a b P x ↔ meets n g a b P y := by sorry
theorem independent {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b) (P : Mat R) (L M : List (MapV R)) (u : Embeddings.index n [] L) (v : Embeddings.index n [] M) : fibre n g a b P L=fibre n g a b P M := by sorry
theorem from_index {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b) (L : List (MapV R)) (u : Embeddings.index n [] L) : fixed R n g a b=fibre n g a b (initial R) L := by sorry
variable {K : Type} [Field K]
theorem move (P : Mat K) (h : oriented P) (n : Nat) (g : Tests) (a b : Nat) (x : MapV K) : meets n g a b P (plane P ∘ x) ↔ meets n g a b (initial K) x := by sorry
theorem rotate (P : Mat K) (h : oriented P) (n : Nat) (L : List (MapV K)) (t : Embeddings.index n [] L) : Embeddings.index n [] (L.map fun x => plane P ∘ x) := by sorry
theorem uniform {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b) (L : List (MapV K)) (u : Embeddings.index n [] L) (P : Mat K) (h : oriented P) : fibre n g a b P L = fixed K n g a b := by sorry
def catalogue (n : Nat) (g : Tests) (a b : Nat) (D : List (MapV R)) :=
  (∀ x ∈ D, live n x ∧ meets n g a b (initial R) x) ∧
  ∀ y, live n y → meets n g a b (initial R) y →
    total D (fun x => hit (decide (alike n x y)))=1
theorem placements {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b) (L : List (MapV R)) (u : Embeddings.index n [] L) (D : List (MapV R)) (d : catalogue n g a b D) : fixed R n g a b=(D.length:Int) := by sorry
variable {p : Nat} [NeZero p]
theorem all_maps (hp : prime p) (n : Nat) : ∃ L : List (MapV (Fin p)), Embeddings.index n [] L := by sorry
theorem count_catalogue (hp : prime p) {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b) (D : List (MapV (Fin p))) (d : catalogue n g a b D) : fixed (Fin p) n g a b=(D.length:Int) := by sorry
theorem normalized (hp : prime p) (odd : p%2=1) {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b) : 2*value (Fin p) n g=(p:Int)*((p:Int)^2-1)*fixed (Fin p) n g a b := by sorry
end Pin
end
section
-- SixTable
open Lean.Grind Cuts Strata Batches Sieve Labelled Farey Assignments Integrate Delete GraphMass
open Residues Embeddings Computation DistinctIndex FullMaps Pin HexData WheelSteps
namespace SixTable
variable {p : Nat} [NeZero p]
omit [NeZero p] in
theorem cancel (hp : prime p) (x y : Int) (e : (p:Int)*((p:Int)^2-1)*x=(p:Int)*((p:Int)^2-1)*y) : x=y := by sorry
noncomputable def A (p : Nat) [NeZero p] := fixed (Fin p) 4 (decode [101,102,103,112,113,123]) 0 1
noncomputable def D (p : Nat) [NeZero p] := fixed (Fin p) 6 (decode [101,102,103,112,114,125,134,135,145]) 0 1
noncomputable def E (p : Nat) [NeZero p] := fixed (Fin p) 6 (decode [101,102,105,113,115,124,125,134,135,145]) 0 1
theorem regular (hp : prime p) (odd : p%2=1) (big : 5≤p) : A p=0 ∧ D p=2+2*PrismCount.character p ∧ E p=unrestricted p := by sorry
theorem exception : A 3=2 ∧ D 3=0 ∧ E 3=0 := by sorry
theorem from_words (hp : prime p) (odd : p%2=1) : (((solutions p 6).filter rr).length:Int)= 38*(p:Int)^2-255*p+602+(12*(p:Int)-95)*A p+3*D p-6*E p ∧ (((solutions (2*p) 6).filter (oc p)).length:Int)= 161*(p:Int)^2-1740*p+4940+(126*(p:Int)-961)*A p+27*D p-66*E p := by sorry
end SixTable
end
section
-- BothTables
open Lean.Grind Cuts Strata Batches Sieve Labelled Farey Assignments Integrate Delete GraphMass
open Residues Embeddings Computation DistinctIndex FullMaps Pin
namespace BothTables
variable {p : Nat} [NeZero p]
noncomputable def B (p : Nat) [NeZero p] := fixed (Fin p) 6 (decode [1,102,103,114,115,123,124,135,145]) 0 2
noncomputable def C (p : Nat) [NeZero p] := fixed (Fin p) 6 (decode [1,102,104,113,115,124,125,134,135,145]) 0 2
noncomputable def F (p : Nat) [NeZero p] := fixed (Fin p) 7 (decode [101,102,103,112,114,126,135,136,145,146,156]) 0 1
noncomputable def G (p : Nat) [NeZero p] := fixed (Fin p) 7 (decode [101,102,103,112,116,126,134,135,145,146,156]) 0 1
noncomputable def H (p : Nat) [NeZero p] := fixed (Fin p) 7 (decode [101,102,103,114,115,124,126,135,136,145,146,156]) 1 4
noncomputable def I (p : Nat) [NeZero p] := fixed (Fin p) 7 (decode [101,102,103,114,115,124,126,135,136,146,156]) 0 1
noncomputable def J (p : Nat) [NeZero p] := fixed (Fin p) 7 (decode [101,102,104,112,115,126,134,135,136,145,146,156]) 0 1
noncomputable def K (p : Nat) [NeZero p] := fixed (Fin p) 7 (decode [101,102,104,113,115,124,126,135,136,145,146,156]) 0 2
noncomputable def L (p : Nat) [NeZero p] := fixed (Fin p) 7 (decode [101,102,106,113,116,124,126,135,136,145,146,156]) 0 1
noncomputable def seven (p : Nat) [NeZero p] (o : Bool) :=
  SevenTable.mainTerm o p +
  (if o then 294*(p:Int)^2-6020*(p:Int)+31738 else 14*(p:Int)^2-294*(p:Int)+1603) * SixTable.A p +
  (if o then -238 else -14) * B p +
  (if o then 1120 else 56) * C p +
  (if o then -903 else -49) * SixTable.D p +
  (if o then 1967 else 91) * SixTable.E p +
  (if o then -532 else -28) * F p +
  (if o then -147 else -7) * G p +
  (if o then 294 else 14) * H p +
  (if o then -252 else -14) * I p +
  (if o then 294 else 14) * J p +
  (if o then 1029 else 49) * K p +
  (if o then 140 else 7) * L p
theorem rebase (hp : prime p) (odd : p%2=1) (o : Bool) : SevenTable.rhs p o = (p:Int)*((p:Int)^2-1)*seven p o := by sorry
theorem from_words (hp : prime p) (odd : p%2=1) : (((solutions p 6).filter rr).length:Int)= 38*(p:Int)^2-255*p+602+(12*(p:Int)-95)*SixTable.A p+3*SixTable.D p-6*SixTable.E p ∧ (((solutions (2*p) 6).filter (oc p)).length:Int)= 161*(p:Int)^2-1740*p+4940+(126*(p:Int)-961)*SixTable.A p+27*SixTable.D p-66*SixTable.E p ∧ (((solutions p 7).filter rr).length:Int)=seven p false ∧ (((solutions (2*p) 7).filter (oc p)).length:Int)=seven p true := by sorry
theorem vanished (hp : prime p) (odd : p%2=1) : J p=0 := by sorry
noncomputable def rest (p : Nat) [NeZero p] (o : Bool) :=
  (if o then -238 else -14) * B p +
  (if o then 1120 else 56) * C p +
  (if o then -532 else -28) * F p +
  (if o then -147 else -7) * G p +
  (if o then 294 else 14) * H p +
  (if o then -252 else -14) * I p +
  (if o then 1029 else 49) * K p +
  (if o then 140 else 7) * L p
theorem residual_eight (hp : prime p) (odd : p%2=1) (big : 5≤p) : (((solutions p 7).filter rr).length:Int)= 56*(p:Int)^3-658*(p:Int)^2+3808*p-8624-98*PrismCount.character p+ (if p=5 then 182 else 0)+rest p false ∧ (((solutions (2*p) 7).filter (oc p)).length:Int)= 406*(p:Int)^3-7924*(p:Int)^2+57414*p-146342-1806*PrismCount.character p+ (if p=5 then 3934 else 0)+rest p true := by sorry
end BothTables
end
