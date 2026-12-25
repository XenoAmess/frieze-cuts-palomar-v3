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
section
-- CutBits
open Embeddings Batches Diagonals Sieve
namespace CutBits
abbrev Tag := (Nat × Nat) × Nat
def tags : Graph → List Tag
  | [] => []
  | d::s => (d,s.length)::tags s
end CutBits
end
section
-- Motions
open Embeddings Batches Diagonals Sieve CutBits
namespace Motions
abbrev Move := Nat × Nat × Nat × Nat
def moves : List Move :=
  [(106181136,106181136,62129658859368976,62129658859368976),
   (6636321,88285446,52220566866812071,14304418821862996),
   (17191986,70389861,37508812091406691,33272515745483416),
   (34628931,52495956,18309787995571501,2948218110165451),
   (52495956,34628931,2948218110165451,18309787995571501),
   (70389861,17191986,33272515745483416,37508812091406691),
   (88285446,6636321,14304418821862996,52220566866812071),
   (19088736,19088736,34353230726575771,34353230726575771),
   (36984321,36984321,15333379999584856,15333379999584856),
   (54878226,54878226,59168463916153876,59168463916153876),
   (72745251,72745251,53147245040077216,53147245040077216),
   (90182196,90182196,38767461459510631,38767461459510631),
   (100737861,100737861,19569775731343651,19569775731343651),
   (1193046,1193046,354421617425101,354421617425101)]
def digit (n i : Nat) := n / 16^i % 16
def vertex (u : Move) := digit u.1
def back (u : Move) := digit u.2.1
def slot (u : Move) := digit u.2.2.1
def undo (u : Move) := digit u.2.2.2
def labels := tags (testList 7)
def act (u : Move) (d : Tag) : Tag := (Relabel.mark (vertex u) d.1,slot u d.2)
def turn (u : Move) (k : Nat) :=
  mask ((labels.filter (fun d => k.testBit d.2)).map (fun d => slot u d.2))
def approved (u : Move) :=
  (List.range 7).all (fun i =>
    decide (vertex u i<7 ∧ back u i<7 ∧ vertex u (back u i)=i ∧ back u (vertex u i)=i)) &&
  decide (((cycle 7).map (Relabel.mark (vertex u))).Perm (cycle 7)) &&
  decide ((labels.map (act u)).Perm labels) &&
  labels.all (fun d => decide (undo u (slot u d.2)=d.2))
end Motions
end
section
-- CarrySeven
open Embeddings Batches Motions Relabel Sieve
namespace CarrySeven
def lookup (f : Nat → Nat) := (List.range 7).map f
def carry (u : Move) (w : Witness) : Witness :=
  (turn u w.1,lookup (toIndex w.2.1 ∘ back u),lookup (vertex u ∘ toIndex w.2.2))
end CarrySeven
end
section
-- SevenPack
open Embeddings Batches Motions CarrySeven Sieve Diagonals
namespace SevenPack
abbrev Entry := Nat × Int × Int × List Nat
def pairs : Graph := (List.range 7).flatMap fun i =>
  ((List.range 7).filter (fun j => decide (i<j))).map (fun j => (i,j))
def graph (e : Entry) := select e.1 pairs
def firstKey (z : Nat) := z % 16384
def extra (z : Nat) := moves.tail.take (z / 16384 % 16)
def witness (z : Nat) : Witness :=
  (firstKey z,lookup (digit (z / 262144)),lookup (digit (z / 262144 / 16^7)))
def group (z : Nat) : List Witness :=
  witness z :: (extra z).map (fun u => carry u (witness z))
def expand (e : Entry) : Row := (graph e,e.2.1,e.2.2.1,e.2.2.2.flatMap group)
def orbit (z : Nat) := firstKey z :: (extra z).map (fun u => turn u (firstKey z))
def codes (e : Entry) := e.2.2.2.flatMap orbit
def amount (l : List Nat) := (l.map fun z => (extra z).length+1).sum
def inspect (B : List (List (Fin 2))) (e : Entry) :=
  match e.2.2.2 with
  | [] => false
  | z::l =>
    let s := cuts 7 (firstKey z)
    let r := -alt s
    decide (e.2.1=(amount (z::l):Int)*r ∧ e.2.2.1=e.2.1*((B.length:Int)-compatible B s)) &&
      (z::l).all (fun w => test 7 (graph e) r (witness w))
def bitsOf (l : List Entry) := mask (l.flatMap codes)
def batchMask : List (List Entry) → Nat
  | [] => 0
  | h::t => bitsOf h ||| batchMask t
end SevenPack
end
section
-- SevenData
open Batches SevenPack Embeddings Diagonals Sieve
namespace SevenData
def words2 : List (List (Fin 2)) := [[0,0,0,0,1,1,1],[0,0,0,1,1,1,0],[0,0,1,0,0,1,1],[0,0,1,1,0,0,1],[0,0,1,1,1,0,0],[0,1,0,0,1,1,0],[0,1,0,1,1,1,1],[0,1,1,0,0,1,0],[0,1,1,1,0,0,0],[0,1,1,1,1,0,1],[1,0,0,0,0,1,1],[1,0,0,1,0,0,1],[1,0,0,1,1,0,0],[1,0,1,0,1,1,1],[1,0,1,1,1,1,0],[1,1,0,0,0,0,1],[1,1,0,0,1,0,0],[1,1,0,1,0,1,1],[1,1,1,0,0,0,0],[1,1,1,0,1,0,1],[1,1,1,1,0,1,0]]
def block0 : List Entry := [(2097151,-1,-21,[7471833223512497078271]),(2027007,35,735,[6066169694865271658494,7251066769228167224815,6070763366517401935357,7324835731127515852255]),(1994975,7,133,[3718195514180515237318]),(1994239,-70,-1470,[3714209824919695609790,6066169694865271658366,6135343929611522627518,4894783431303021943741,6070763366517401820541,6209112891556169620925,4968552393202370456507]),(1993055,23,483,[2588422502861261344156,3695227147284841074090,2610597110563133820582,6056948574625021826662,4967471524893822036377]),(1985791,-28,-588,[6212625694869552467385,7393199317681128820167,4810655472834434142150]),(1977855,182,3822,[6213706563178100788667,6209112891556169731517,3714209824919695609278,7394009965888866307543,7172649248024705846750,7389416294266935135719,7168055576402774674926,7467508712322948878007,4811466121042171744214,4806872449420240572390,4894783431303021941693,7324834675596349248471,4899106891068466222055,7329158131496322963063,7466680120342955272667]),(1922303,-231,-4851,[6346026902923722835422,6360096077793219790526,6364166206004707298493,7470970854550448999655,5188186270790327422365,3994102920490336341406,5188203159289936694699,2818122985789339159982,2745215324986590580156,5119027864890357272021,5978533164534205615580,5978515220502427160042,7401812452515949530791,7167430701405795208878,6225832509570628406965,3921735696023738748598,5977941002788204138214,5174693415388371325853,7392625108728505276007,4004404904964158237083])]
def block1 : List Entry := [(1908219,-42,-840,[3921735696023738863062,2745755761322741681638,6360704063777207063229,7467508712322948764391]),(1889535,-35,-735,[6134804548806538003962,6135344985142689105654,7245341567877610949807,4884177448960039948181]),(1875967,-133,-2793,[7315648387853454626239,6135344985142689222135,6135294319629705629182,4954771377792995135415,6134720101915482607606,7389417349798101734335,7389383572799826908143,6209113947087336330231,6209080170089061389309,7380160341500192986863,7388809363299728726959,7393132818943011040159]),(1875455,56,1176,[6135344985142689222134,7467508712322948879039,7458285481019304268527,7389417349798101734319]),(1875451,-7,-140,[7389417349798101619375]),(1856767,140,2940,[6134804548806538118522,6143450404577035634106,6135344985142689220214,6152637756578604730038,4884177448960040061845,3708197514228843891606,2601392869805264161702,6064767945066034711669,7380194118498467925163,2745215324986590580028])]
def block2 : List Entry := [(1855743,-42,-882,[6134804548806538118458,6135344985142689105462,3708197514228843776902,4953335846615686269844]),(1855583,-28,-532,[7106955099812532797834,5930992045381920440770]),(1852535,-7,-147,[6212625694869552464280]),(1843199,56,1176,[4954771377792995249079,6135344985142689222007,6135294319629705629054,6134720101915482607478]),(1842687,-14,-294,[6135344985142689222006]),(1842683,28,532,[3921735696023738862934,2745755761322741681510]),(1842015,-42,-882,[3709616152784381625238,6144497495888311715226,6153144411553729709718,4885596087515577682325,2745705095809757973564]),(1841659,-28,-504,[3921735696023738860886,2745705095809757973606,3921110812796532133204]),(1841503,14,294,[3939568899432051589782]),(1841499,-14,-252,[7328550145512335573638,6153144411553729708692]),(1840477,-21,-315,[6359589422852186522274,7324024027388611757126]),(1840383,-84,-1764,[7329158131496323072663,6153178188551001948851,6152637756578604729014,7324834675596349359191,7237230866679248405614,7236690434450159782958])]
def block3 : List Entry := [(1840351,42,840,[6153178188551001948850,5977941002788204135138,7393976188891594179655]),(1838591,70,1470,[7467508712322948874935,7394009965888866305367,6066169694865271768438,7168055576402774674542,6065544811638065155444]),(1818623,-49,-1029,[7471563007533848303615,7466969335881718259199,7383979252972045574127,6203405630160469336061,7462645880238435839487,7388876917569013002175]),(1748479,315,6615,[7402623100449949697503,6226643157504628459003,6079089400676087973374,7471798390984058554047,6364993742438316738295,6004455958754127464190,7328618755055092452543,7457137063079965576431,7324025082919778471327,7250526336999078710703,6069952714187502472693,6129619779701113572858,6056121033780413812220,7383369155686020632239,1577237380788961365742,6202778640252673150709,6129585998323041652470,4972065204760077356951,5169741918428229226397,4898566458839377481639,5095973995572402016213,1568016247409320234986,7393200373212295418783,7383402932957029963375,7246135327071412525487,7315310617348829981087])]
def block4 : List Entry := [(1722495,14,294,[6350367247080711209418]),(1716447,28,532,[4893888332082066965410,7402623100449949582435,7462864375204136192165]),(1715711,-210,-4410,[6079089400676087973246,6226643157504628573627,7402623100449949697495,7471798390984058554039,6004455958754127464174,4972065204760077355927,4898566458839377595303,4893972778973122481077,3713669388583544507318,6152638812109771328631,3718482619172156296510,6069952714187502472565,6129619779701113572730,6056121033780413812092,6129585998323041652342]),(1714527,49,1029,[6226643157504628457881,6153144411553729823130,7402623100449949696451,1568016247409320231874,4898566458839377480069]),(1714415,63,1134,[6364993742438316737173,7471798390984058552995,7462577270695679181478,3939029522990820967510,2758675467133557769318,1637730930538169601066])]
def block5 : List Entry := [(1710331,84,1680,[7180435901699448586908,6004489735768445502150,2684889615707834368902,3866070152997969020186,6360670286779935049877,3639809642210949286548]),(1707263,-28,-588,[6004489735768445502186,7388875862037846508871]),(1707262,28,448,[6004489735768445502122,7388875862037846508870]),(1687551,189,3969,[7466969335881718255103,7393200373212295417791,6212626750400719179767,5991269199147222388734,7471563007533848417279,7470986687518832695039,7402387716999739561855,7402656877447221827519,7324025082919778474943,7176453382125637557231,5995879759314061319165,7328618755055092456831,7329158131496322964927,7250526336999078718399,7176740486603895581663]),(1682943,28,588,[7466969335881718138111,7393200373212295301023,5986945743503939964668,7324025082919778359711])]
def block6 : List Entry := [(1682942,-21,-441,[7393200373212295301022,5986945743503939964604,7324025082919778359709]),(1655935,14,294,[6069951658656335872440]),(1648127,133,2793,[5179591079986282578839,5105822105720448041907,2745215324986590577590,6360164687335976551543,6355790566179710534782,7471798390984058553559,5189013807223936746907,7402623100449949582999,4003611145255086410135,2823307754910806804903,3995183784675778972734,5991235417769150353012]),(1647967,42,798,[7470986687518832804011,7394009965888866304647,6066168639334105170612]),(1647855,84,1680,[7452847384452004003997,7471798390984058552519,7401811396984723947915,7235795343748268769678,6152062492094755717586,6055222772376898847202]),(1643775,-112,-2352,[6360670286779935047867,7467474935325676749015,1646412675188540785358,1577271157803279401692,5175267624343000269703,5180366895665581344027,7329158131496323074199,1564517157194087221972])]
def block7 : List Entry := [(1642367,112,2352,[6365027519435588977083,7471832167981330678231,5189047584221208986939,2827901427046120899902,7402656877447221823031,5179523525716998310791,2749454333753916869556,1568874389849741151188]),(1634559,126,2646,[6143451460108202230714,7180435901699448587726,7255069343621409097278,6212626750400719178169,7393200373212295416263,1347590733543116065692,1421089479463815826346,1490247877134561528774,7107782636277343931549]),(1622015,-70,-1470,[7393200373212295416767,6212626750400719178743,7466969335881718254975,5105822105720448044919,1564050621182056288126]),(1620831,140,2800,[7328568089542108857694,6153144411553729824214,7106937155780754228910,7324025082919778470567,6143451460108202232501,7255120009134392691815,4967471524893822242133,1425700040355430485340,1352201294434730724714,1352167513056658804326])]
def block8 : List Entry := [(1619703,126,2646,[7315378171618114356126,6143451460108202230742,7329158131496323073438,7453692864932550493854,7388876917569013107101,7393200373212295416235,6212626750400719178197,7462645880238435945533,1343554382876375207484]),(1618175,-84,-1764,[7471798390984058552731,6364993742438316851667,6143451460108202230706,5995772086339376989154,6153178188551001949299,7393200373212295416199]),(1617407,-182,-3822,[7393200373212295414687,6212626750400719176691,6065629258529120666614,7466969335881718252671,7470986687518832805087,7452847384452004005103,7394009965888866305439,7401811396984723949215,7324025082919778470303,7250526336999078709679,6069952714187502471669,7328618755055092452415,1559727165538773978748])]
def block9 : List Entry := [(1615359,56,1176,[7393200373212295414175,6212626750400719176179,6208218847866381353970,7453659087934275552463,7315310617348829972879]),(1615199,7,140,[7324025082919778353295]),(1611007,-56,-1176,[7329158131496323072159,7457170840094283612367,7388876917569013105039,6134804548806538117618]),(1608959,-14,-294,[6069952714187502469620]),(1608958,14,266,[6069952714187502469588]),(1601791,-14,-294,[6143451460108202115898,6212626750400719063353]),(1597727,7,133,[4967471524893822124312]),(1591423,-7,-147,[6069952714187502354744]),(1589247,7,147,[6212626750400719063927]),(1588063,-28,-560,[3860666880455142900566,3939568899432051590550,4967471524893822126421]),(1585807,14,210,[4954501157692184412482]),(1585407,14,294,[4972874797436648128915,6143451460108202115890]),(1585395,7,119,[3866070152997968904578]),(1585375,-14,-266,[6143451460108202230322]),(1585374,7,84,[6143451460108202115618]),(1584639,49,1029,[6212626750400719176563,6065629258529120551798,7470986687518832690395,7394009965888866305431,6069952714187502356853]),(1583455,-28,-560,[6364182038973090988185,7470986687518832689347,5180400672662853468547]),(1583343,-56,-1008,[6364993742438316851349,7471798390984058552483,3929842170989251871058,2749454333753916866914])]
def block10 : List Entry := [(1582591,-70,-1470,[6212626750400719176051,7394009965888866304407,6213706563178100900275,5105822105720448041779,2745215324986590577462]),(1582431,-28,-532,[6143451460108202229873,7470986687518832803979]),(1581567,7,147,[6212626750400719061299]),(1581407,21,378,[6143451460108202229809,7453659087934275551369]),(1581343,-7,-105,[6213706563178100785169]),(1581199,7,70,[5189013807223936745473]),(1578239,42,882,[7329158131496323072151,6153178188551001948339,6134804548806538117490]),(1577215,-28,-588,[6153178188551001948211,7467474935325676748947]),(1577055,-14,-224,[7393976188891594178563]),(1576191,7,147,[6069952714187502354804]),(1576190,-7,-105,[6069952714187502354772]),(1575039,7,147,[4008744193831630897171]),(1575027,7,42,[4004420737931657183234]),(1574687,14,224,[7402656877447221821475]),(1574519,14,210,[7471832167981330677781]),(1574143,-14,-294,[7329158131496323072023]),(1521631,168,3528,[2758996348640289834942,6364418477952462441949,7471223126498204143083,5188438542738082451133,4007883935899711655614,5119263248338503028455,3644426552283997884318,2463852945961069531054,2679738611263453892540,6359843805845287704190,3570690312128502798238,2758726132646541482429,6005284550719906208221,3939029522990820862395])]
def block11 : List Entry := [(1451487,-126,-2646,[6209112891556169728441,6135343929611522621882,7389416294266935132615,7458252759554201436619,7180975278107531100622,6351161006500002611674,6004996390709478769130,1578352021731027928010,1647239156074881436106]),(1445887,-49,-1029,[4899106891068466217911,6079410282182819923319,3718533284685139773879,6152317930619082476670,6069327835340092837748]),(1445727,-84,-1596,[7471561952002681815719,7402047835964095283883,7254474024026343424686,6364757303456940114613,2758996348640289834342,3938708641500132232278]),(1445615,-154,-3080,[7177227086741541438109,5996923684030776034019,5987702563742396662502,4894783431303021937571,2681174142440762983334,7181296159583061361758,7402386661468572959847,7402047835964095284331,7462644824707269347495,7462000950677655472301,7392826714905641700395])]
def block12 : List Entry := [(1445375,98,2058,[7181550542641515152093,6005570599696194028267,6004996390709478769390,4899106891068466217895,7389416294266935133543,7466968280350551656631,7172649248024705846366]),(1417215,-217,-4557,[7462916096232184301055,7471223126498204141311,7389417349798101731263,7466648454391029402879,7177228142273710739183,5996924739562945335037,5992350067455770709758,7392862602965306003359,7388268931343374831535,4820944804348565344221,4825268264114009624555,6207678415910027350005,5987182178119616401404,7388302708614384162671,7392625108728505276319,7315648387853454629311,7328261985504739416543,7246473097576037067199]),(1353207,-28,-588,[6350872846489575178716,6133909453965380241848]),(1351679,266,5586,[7389417349798101730239,6209113947087336326135,7462916096232184300927,7471561952002681816511,6364757303456940115447,7471223126498204141279,7458251704022032140015,7315648387853454625215,6135344985142689221111,7392862602965306002335,7388268931343374830511,6207678415910027348981,6133909453965380242422,7466648454391029517439,7315378171618114358591,1565131489490604609150,1643204915762802937579,5100873771229756215157,1559963600154450415484])]
def block13 : List Entry := [(1349535,-70,-1470,[7389417349798101729693,7315648387853454623134,6209113947087336325603,5119263248338503025603,7323687312672789055883]),(1349367,-126,-2520,[7402386661468572959147,6226406718523251835349,6152637756578604728790,6355195246584644977340,7471223126498204140231,7236942705898746758030,7315378171618114356510,6129579660738019412436,6133909453965380242100]),(1347071,154,3234,[7466968280350551654591,7457677495035316879599,7251066769228167332271,6070763366517401928181,6066169694865271767542,7181550542641515152079,6004996390709478769404,7388268931343374828431,7393199317681128817951,6064734163687962790388,5991229080184128228084])]
def block14 : List Entry := [(1331455,42,882,[4968552393202370560339,6144532328416750551603,6135344985142689219126]),(1323487,28,588,[6209113947087336325433,6135344985142689218874]),(1318911,-42,-882,[6209113947087336326007,7471561952002681816503,6135344985142689220983]),(1317727,70,1400,[5102309302407065190755,5188777368242560123285,4008203761859233792406,5119602073842980700579,6226067893018774160067]),(1317371,42,756,[5102309302407065190741,3921735696023738859862,6209113947087336325685]),(1315471,-14,-182,[6226406718523251834913]),(1315071,-7,-147,[6135344985142689103926]),(1315059,-7,-84,[3921735696023738744852]),(1315039,7,133,[6135344985142689103922]),(1315038,-7,-63,[6135344985142689103906]),(1314303,-56,-1176,[7466968280350551654583,6070763366517401928053,6066169694865271767414,7181550542641515152077]),(1313119,14,252,[4008203761859233792022]),(1313007,14,266,[7181550542641515151433])]
def block15 : List Entry := [(1312255,28,588,[7466968280350551654455,7393199317681128816919]),(1312095,14,252,[7324024027388611870727]),(1286143,-14,-294,[7384215691679684988879,6203625176246337507321]),(1286139,35,735,[7384215691679684988367,6203625176246337621497,5170606398453672267719]),(1271295,-98,-2058,[4008745249362797611703,4004421793462823898455,3990590113055735237982,2823848187139895545191,2810016506732806884718,3843018394742405943126,2662444788419477589862]),(1267455,-378,-7938,[5119873345352796160955,2758726132646541476798,5189048639752375583703,6226677990033067296123,6079139010657904969150,6355196302131913770478,6365028574966755575415,6350926678581018052222,6004490791300614801118,3939569954963218188731,2758996348640289835453,4008745249362797611479,2828171643039869258215,4824459726694926994333,3643886120311600663454,4824729942673575857067,2463582729967321172910,4820119370185549499349,3639815979795971525590,2459242373473043172326,6005050222800921644157,7467473879794451172539,6360669231248709471447,2685497602206207266109,3989779464847997750846,5996099305399929491061,5180365840134355766935])]
def block16 : List Entry := [(1253371,-84,-1764,[2823848187139895543614,5096820531566066486201,3916517141176488512442,2735943534853560159164,5170606398453672266695,6203625176246337621369]),(1252187,21,441,[7254475079573612216732,7384754013120118753673]),(1251227,42,798,[6079409226651653325226,7255118953603226091974,1641852780067544843146]),(1251071,84,1764,[2758996348640289833405,2758726132646541476286,2828171643039869256167,6355196302131913769454,7177228142273710736331,5992314179396106406362]),(1251039,-21,-441,[2758996348640289833404,5992314179396106291672]),(1250809,21,399,[2685497602206207264042,2823848187139895428646]),(1249119,-56,-1120,[6356110392155275886781,7462915040701017587943,2827901427046120898990,2758996348640289833446,5170606398453672264587]),(1248763,-42,-840,[5175807001040922297643,2823848187139895543086,7389416294266935133735])]
def block17 : List Entry := [(1218271,-7,-147,[6056357468396090130936]),(1216511,-70,-1470,[7255390225128141046207,6079410282182819922423,7251066769228167333183,7384754013120118752975,7384215691679684987791,6056357468396090248180]),(1216351,-28,-560,[7255120009134392688815,7384215691679684985487,6056087252402341774068]),(1215999,21,441,[7251066769228167333167,7384754013120118752847]),(1215995,-21,-441,[6130126430295438869234,7384754013120118752335]),(1197311,70,1470,[6153179244082168545395,7467473879794451169435,7457171895626452910283,7388875862037846507911,6134803493275371520434]),(1185503,14,294,[2758996348640289833276]),(1183743,42,882,[6079410282182819922295,7462915040701017702839,4899106891068466217783]),(1183583,70,1330,[6079140066189071564917,7462915040701017702567,7461730734700009308333,2758996348640289833318,7384754013120118866571]),(1183231,-14,-294,[4899106891068466217767])]
def block18 : List Entry := [(1183227,28,560,[6130126430295438869106,4899106891068466217763]),(1182559,-21,-378,[6079140066189071564853,4898566458839377477909]),(1182203,-7,-133,[4899106891068466102563]),(1182047,7,126,[4898566458839377477893]),(1182043,-7,-112,[7384754013120118751241]),(1181327,-7,-84,[7315647332322287910918]),(1181083,-14,-168,[7389416294266935132165]),(1180927,-14,-294,[7388875862037846507783]),(1172991,-168,-3528,[7467509767854115472063,6360705119308373770999,7394011021420032902495,6066168639334105171446,7380159285968023799471,7172366365174895168175,5991775849741547686645,7168059798544604941423,6065538474053042916852,1634036572033697140334,1551331475083748396778,4811472458627193982805]),(1167231,-154,-3234,[7471833223512497275359,6365028574966755574267,5995829089421280625658,7401776564454279824847,7402657932978388420159,7171825933202497948111,5991235417769150466553,1637802706691590147022,1568880727434763389916,1568610511456114527210,7329123298967825370271])]
def block19 : List Entry := [(1155071,98,2058,[7462916096232184300031,7389417349798101731135,7176689820833276971983,5996099305399929490425,5991775849741547686906,5987182178119616515068,5996924739562945335033]),(1150975,-7,-147,[5996099305399929375736]),(1150974,7,147,[5996099305399929375672]),(1150847,28,588,[6078495136628291092988,5991235417769150466552]),(1150463,7,147,[5991775849741547571960]),(1150462,-7,-133,[5991775849741547571896]),(1140223,70,1470,[6360705119308373770871,5180401728194020066135,6066168639334105171382,4004421793462823897431,2823848187139895544167]),(1139039,-28,-560,[5180401728194020065603,4008204817390400389654]),(1134463,70,1470,[6365028574966755574139,5189048639752375583547,2827901427046120899390,4008745249362797611323,2828171643039869258045]),(1133167,-42,-840,[6365028574966755573817,5189048639752375583001,4008745249362797609242])]
def block20 : List Entry := [(1132319,-28,-476,[5189048639752375583267,2827901427046120899110]),(1132207,-42,-672,[6365028574966755573845,2818984299252425113926,5189048639752375583253]),(1132151,-42,-756,[6365028574966755573859,7246201825809530306950,6069951658656335872418]),(1131775,14,294,[6069951658656335872436]),(1131774,-14,-266,[6069951658656335872404]),(1123839,-84,-1764,[6360164687335976550519,2823848187139895542119,7251065713697000735143,6070762310986235330997,6066168639334105170358,7181551598173684449995]),(1118123,-14,-266,[2823307754910806917404]),(1118079,-28,-588,[2828171643039869255997,2827901427046120898878]),(1118047,14,280,[2827901427046120898862]),(1118046,-14,-252,[2827901427046120898858]),(1116159,-7,-147,[2828171643039869141303]),(1115999,-14,-252,[7255118953603226091559]),(1115935,7,105,[2827901427046120783910]),(1115823,14,210,[7255389169596974448677]),(1115647,7,147,[2823848187139895427367]),(1107455,28,588,[7394011021420032901471,7467509767854115471935])]
def block21 : List Entry := [(1106431,-28,-588,[7394011021420032901463,7467509767854115471927]),(1106271,-14,-266,[7394011021420032901191]),(1102079,42,882,[7329159187027489669207,7388876917569013104967,7324835731127515955735]),(1099711,-14,-294,[7471833223512497275195]),(1099551,-14,-252,[7402657932978388418603]),(1099383,-14,-266,[7471833223512497274909]),(1099199,28,588,[7467509767854115471419,7394011021420032901403]),(1099007,14,294,[7329159187027489669151]),(1091071,-28,-588,[7466969335881718251583,7393200373212295414047]),(1089535,-42,-882,[7462916096232184299903,7389417349798101730111,7315648387853454625087]),(1088351,28,532,[7462916096232184299623,2758995293109123236262]),(1087995,14,252,[7389417349798101729831]),(1087391,42,840,[7462916096232184299581,7389417349798101729565,7315648387853454623006]),(1086973,14,266,[7389417349798101729579]),(1085439,14,294,[7255390225128141046079])]
def block22 : List Entry := [(1085279,14,280,[7255120009134392688687]),(1084927,-14,-294,[7251066769228167332143]),(1048575,14,294,[7471816335013831614463,7471529230535573483519]),(978431,-245,-5145,[6056948574625021921278,7329142298528824118751,7255356448129866223087,6153162355583502994939,6079376505184545099261,7324818842628850405055,6144515439918085000951,4899073114070191394749,4968535504703705010135,1426814685678296846302,4894749654304747114471,1353028835279338950638,7402641044479722869727,7471816335013831726719,7237235088821078677999,6056931686110313273853,1500583647622943841245,7246135327071412526447,7311004050720427305439]),(946399,-7,-119,[3718195514180515237190]),(945663,140,2940,[6056948574625022035838,4972858964469149289403,4899073114070191393725,3718482619172156296126,4968535504703705009111,4894749654304747113447,6153162355583502994811,6079376505184545099133,6144515439918085000823,6213688619148209770199])]
def block23 : List Entry := [(944479,-84,-1680,[6153162355583502992730,6056408138288870819178,6144515439918084998742,6056948574625021920870,4967184420417451543189,2610597110563133934246,6143164355631831534677]),(937759,-42,-798,[4893398570018493645738,5931818526298519061958,3717401754986713663942]),(937647,-77,-1617,[3861730860265025782682,2662765678413068993436,4876104747174517228486,4968535504703704893849,2588979827953713236380,3695784472377292966314,6144515439918084885561]),(937215,56,1176,[7471814223951439544795,5995876592719499838442,7401795564016340256199,7171838599816968358350]),(929279,-154,-3234,[4899073114070191391677,7471273791995085538267,4894749654304747111399,5996957461028048159723,5987770117753986827246,7402335995971691562471,3718482619172156295614,7466680120342955379163,7172649248024705845726,7168055576402774673902,6152351707633400630395])]
def block24 : List Entry := [(873727,119,2499,[5180384839695354512283,5174693415388371321757,5106886085530330694611,5100924441122536899555,2748964571690343547878,6360688230809708217467,7470970854550448997607,4004404904964158228891,3994102920490336340382,2818122985789339158958,4008728360864131943483]),(871807,210,4410,[7471814223951439545019,7462590992583622083262,6365009575405697843927,7402638933417330689371,2827327218091492066670,5189029640191317853783,1647020661155482257006,4004404904964158343831,7176738375541503511211,7167515144173686049454,3921685030510755269302,5996164752729927273173,4008728360864132058199,2818106097033038482734,1637797428760899178030]),(859999,196,4116,[7458285481019304264157,7457997320963578347998,6351480832473562563051,2750315655976597013436,5175774279573814068167,1647020661155482256334,6005622320725244724186,3921685030510755269050,2745705095809758087612,7181332047676817492427,6005352104731496368601,1578097638672574138844,1577827422693925276138,5992383844470088748153])]
def block25 : List Entry := [(859643,112,2240,[7458285481019304264381,6351480832473562563303,5175774279573814068139,2823814410141620716462,6052334847911928219110,3921685030510755269078,2745705095809758087654,7177278807770592136299]),(840959,98,2058,[7393994132921367347871,6213690730210601943795,6066119029352288174838,7467492879355449918559,7462071671283807110255,7245341567877610948783,7314499969398727724079]),(827391,49,1029,[7389383572799826904047,6209080170089061385213,6135294319629705628158,1491396303835499695067,1565165266504922533499]),(827231,42,882,[7389383572799826903503,6209080170089061384697,6135294319629705626106,1422221013542982749130]),(826879,-70,-1470,[7458285481019304264431,6351480832473562563325,7389383572799826903983,6135294319629705628150,1643255581259684335211])]
def block26 : List Entry := [(826875,28,560,[7389383572799826903727,6209080170089061384949,1565165266504922533482]),(808191,-98,-2058,[6213690730210601943667,6066119029352288174710,7402638933417330688667,6226658990472009564883,5100924441122536899427,7471814223951439545435,6064767945066034710645]),(807167,7,147,[6213690730210601828947]),(807007,14,224,[6213690730210601943121]),(804127,14,252,[7402638933417330688067]),(803959,14,266,[7471814223951439544345]),(794623,-14,-294,[6209080170089061499773]),(794463,-42,-882,[6209080170089061499257,6135294319629705625978,7458285481019304264141]),(794111,14,294,[7458285481019304264429]),(794107,-28,-532,[6209080170089061499509,7458285481019304264365]),(793439,7,140,[6209080170089061384553]),(793083,7,119,[6209080170089061384805]),(792927,-14,-280,[6351480832473562562665]),(792923,7,112,[6209080170089061384289]),(792207,14,252,[7237230866679248404508]),(791963,14,238,[7458285481019304263721]),(791901,28,392,[7458285481019304263749,7236690434450159779910])]
def block27 : List Entry := [(791807,42,882,[7457745049046907043949,7237230866679248404590,2750315655976597012837]),(791775,-14,-266,[7237230866679248404526]),(791774,14,182,[7237230866679248404522]),(790015,-14,-294,[7181584319638787277421]),(789855,-28,-560,[7181043887666390057037,7168055576402774671438]),(770047,105,2205,[7471529230535573473279,7458035320119726657279,7384266357450303819743,7383979252972045684719,6203692734638727467003,6203405630160469446653,7466918670368734665215,7310767611499404958687,7311037827734745226879,7462595214725452245503]),(699903,-119,-2499,[7255356448129866220015,6079376505184545096189,6079089400676087972350,7383979252972045681615,6056408138288870818812,6129619779701113571834,6056121033780413811196,1504366675159299607499,1499772995293044378585,1568948285827153235577]),(696063,-238,-4998,[7458303425051082834655,6351498776505341133563,6350922456439187784446,7251032992229892506991,7389365628770053735855,7384804678617000265311,7177260863738813564527,7328568089542108858559,7181025943604412500207,7310767611499405068959,1578403742760078625501,1647579037159658048235,1647002717093504699118,6129619779701113572086,7311037827734745336927,7250458782729794440495,7176684542902586002991])]
def block28 : List Entry := [(673919,-14,-294,[6153162355583502991443]),(667871,-7,-119,[7462864375204136190117]),(667135,56,1176,[6079376505184545096061,6079089400676087972222,7462068504689245635053,4899073114070191391549]),(665951,-7,-140,[2758675467133557768252]),(665839,-21,-357,[6079376505184545095781,2758675467133557768294]),(663295,56,1176,[7458303425051082834651,4899073114070191391591,7389365628770053735847,6152588146596787734647]),(662111,-28,-560,[6351498776505341132889,7389365628770053734789]),(661755,-14,-266,[5171195385390987428419]),(659231,-14,-266,[6152588146596787732538]),(659119,-28,-504,[3938978857477837373526,4899073114070191391045]),(658875,-14,-266,[4899073114070191391017]),(658687,14,294,[7177260863738813563469]),(658686,-14,-210,[4899073114070191391269]),(642879,21,441,[7393132818943011147079,4810678703041227624262]),(638975,-168,-3528,[7471529230535573586943,7402353940001464731519,7466918670368734661119,7176740486603895688159,7176453382125637553135,5996166863792319450107,5995879759314061315069,5991269199147222387710,7181334158739209670271,7181602263670565850847,6005622320725244727035,4819899824099681324925])]
def block29 : List Entry := [(634799,98,1960,[5188744646775451780459,2828119922011821262254,7181334158739209668190,7402353940001464616551,6355790566179710535869,7462595214725452237031,1642717260092987886237,1559727165538773977830,1647310932228301868125]),(634367,-49,-1029,[7462595214725452235007,7388809363299728836383,5996166863792319449849,5986945743503940078332]),(634366,42,840,[7388809363299728836382,5996166863792319449785,5986945743503940078268]),(607359,-14,-294,[7329140187466431938587]),(599551,-21,-441,[6355790566179710533758,2828137866041594429805]),(599391,-14,-266,[7254542633585202380845]),(599279,-14,-280,[7314512636013198131230]),(595199,14,294,[2823814410141620715821]),(593791,-14,-294,[7181602263670565847643]),(593519,-14,-280,[7181602263670565847115]),(593279,14,294,[7177278807770592133707]),(585983,-42,-882,[7471816335013831721307,7402641044479722865211,7255069343621409096254])]
def block30 : List Entry := [(583103,-28,-588,[7471816335013831721559,7315310617348830087495]),(573439,42,882,[7471529230535573586815,7466918670368734660991,7393132818943011146559]),(572255,-42,-840,[7402353940001464729949,7328568089542108856670,7471529230535573586493]),(571295,-42,-798,[7471529230535573586535,2758944627612241839526,7255069343621409097831]),(571127,-70,-1400,[7471529230535573586283,7246135327071412634398,7255069343621409097789,7250458782729794439453,7323957528650494200107]),(569599,14,294,[7255069343621409095742]),(568831,84,1764,[7462595214725452349567,7255356448129866219887,7388809363299728835359,7315597722340471031871,7315310617348830087455,7246135327071412635951]),(567063,7,112,[7315310617348829970950]),(566783,-7,-147,[7315310617348829972751]),(566719,14,294,[2828119922011821261221])]
def block31 : List Entry := [(566701,14,238,[7314494691468036751626]),(566687,-14,-266,[7245319401190619300110]),(566623,-7,-140,[7315310617348829970447]),(562431,14,294,[7250458782729794437391]),(560815,-14,-252,[7393132818943011144199]),(560759,-14,-266,[7393132818943011143947]),(524287,-42,-882,[7471275903057477718015,7466682231405347560447,7466680120342955269887,7462071671283807005695]),(507903,7,147,[7466682231405347445503]),(507891,14,280,[4003324040778715600734,6359877582859605744317]),(507871,-35,-735,[7466682231405347443455,7392913268735924721503,7328331650578721757887]),(473055,-63,-1323,[2463886723232078858094,4007917712914029693627,4007883935899711654590,3938742418514450270935,3864973455845027434071]),(472783,-56,-1176,[7328293651422573445790,6152349596571008451286,7311035716672353159339,3938742418514450270870]),(472543,70,1470,[6351161006500002611934,4007917712914029693115,3938742418514450270423,3990590113055735237278,3917125135905029573334])]
def block32 : List Entry := [(466427,28,560,[2822733545956178085678,3917125135905029573306]),(454143,238,4998,[7402100612523368858591,6226120669578047734779,6056948574625022034942,7462879152639348000239,7471275903057477715583,7328331650578721753567,7254545800179763857903,6152351707633400629755,6078565857234442734077,1500583647622943951837,1426814685678296845278,1504907107388388232171,1353028835279338949614,7466680120342955379935,7323737978443407773247,1569758938157052808829,7392911157673532542623]),(442335,112,2352,[7328331650578721753791,6152351707633400630007,7323737978443407773023,7249952128044449877359,4971778100283706658647,1430867929208400858974,4897992249884748762983,1357082078809442963310])]
def block33 : List Entry := [(440023,-56,-1120,[6359807917785623511738,7236947983829437728078,7167718861461521122862,1638594355595964009130]),(437759,-28,-588,[7328331650578721753311,1426814685678296845022]),(437747,-56,-1120,[7093949899565180601742,7310716945728786351646,7457965655045744314525,1431104368429423086236]),(437727,70,1470,[7466680120342955376863,7379367637322346743183,7392911157673532540447,7328331650578721753247,1565163155442530470620]),(422111,14,238,[6226120669578047734357]),(421375,-49,-1029,[6226120669578047734651,6056948574625021920126,6152351707633400629627,6078565857234442619261,4971778100283706542907]),(420191,35,665,[5119316024897776599651,6056948574625021919846,6359875471797213561946,6078565857234442618981]),(420079,56,1120,[6226120669578047734105,6152351707633400627546,6056948574625022034282,7471509175442405540293])]
def block34 : List Entry := [(412927,-7,-147,[6078565857234442617212]),(412926,7,133,[6078565857234442617180]),(409567,-21,-441,[6152351707633400629879,4971778100283706542935]),(408271,42,840,[6152351707633400627798,7466612566331365212826,6130734425023979931733]),(405223,14,266,[6152351707633400627770]),(404991,21,441,[6152351707633400629371,7466680120342955264219]),(404979,28,560,[3864973455845027316506,6152351707633400629305,6359875471797213563033]),(404959,-21,-441,[7466680120342955262171,7379367637322346743175]),(404958,14,252,[7379367637322346743174]),(403807,-7,-133,[6359875471797213560922]),(403795,-7,-112,[6359875471797213560856]),(403789,-7,-77,[6359875471797213560898]),(403663,14,238,[7181262382585789235274]),(402911,28,588,[7466680120342955376731,7392911157673532539419]),(402639,14,252,[7392911157673532538891]),(398559,-14,-266,[7384264246387911639563]),(397311,7,147,[4897992249884748645229]),(397151,14,266,[7176450215531076076077]),(397039,28,560,[7181296159583061360734,7167803304229411963213]),(396799,-14,-294,[4897992249884748759853]),(372207,56,1176,[6005284550719906202362,7388268931343374828879,7383891643609593366063,1578065972754740103914])]
def block35 : List Entry := [(368639,70,1470,[7388302708614384158575,7466648454391029401855,7172687247180854151903,5992383844470088747771,5992350067455770708734,7172417030945513885279]),(368127,-28,-588,[7388302708614384273199,5992383844470088747770]),(349439,-70,-1470,[6355267022738065408125,2827310329576783298926,7255353281535304745389,6079373338589983621605,5174693415388371436317]),(341471,-70,-1470,[6359877582859605852283,5179303975509911880475,4007917712914029692987,5992350067455770708089,7328329539516329576603]),(339439,-42,-882,[6005284550719906202330,5174659638117361992519,4007917712914029693015]),(337295,14,252,[7328329539516329574426]),(335355,-28,-560,[5992383844470088745594,5174693415388371436331]),(333055,7,147,[5174693415388371321613]),(333043,7,126,[5174693415388371321097]),(333037,7,91,[5174693415388371321349]),(316671,-28,-588,[7462071671283807109231,7245341567877610948655])]
def block36 : List Entry := [(308703,-42,-882,[7466682231405347553375,7249918350773440430415,7392913268735924716063]),(303103,-56,-1176,[7388302708614384272239,7466648454391029516415,1565165266504922647163,1647308821165909691099]),(302591,14,294,[7388302708614384272175]),(302587,-14,-280,[7388302708614384271919]),(301407,-14,-280,[7249952128044449874189]),(300959,14,280,[1565165266504922646617]),(300791,14,266,[1578133526766330266202]),(298495,-14,-294,[7388268931343374828303]),(262143,28,588,[7458305536113475013631,7384806789679392444287]),(260959,-56,-1176,[6005624431787636900830,6351500887567733311965,7458305536113475013099,5171197496453379608125]),(260603,-84,-1680,[1643240803822467237726,7458288647613865740989,6351483999068124039911,7384789901179783171421,7384806789679392443755,5171197496453379608167])]
def block37 : List Entry := [(257535,98,2058,[7458288647613865739007,7384789901179783169887,7181587486233348754159,6005607543288027630333,7177280918832984313455,5992381733407696572154,4825304152173673926493]),(245759,-42,-882,[7458035320119726656255,7384266357450303819615,7383979252972045684591]),(237567,7,147,[7384215691679684988751]),(237563,-21,-441,[7384215691679684988239,5170606398453672267591]),(222719,28,588,[6351483999068124037757,5171180607953770333021]),(222559,28,588,[6351483999068124037241,7389380406205265428877]),(218879,98,2058,[6351500887567733310075,6350926678581018051198,5171197496453379605339,4825304152173673923435,6005050222800921643133,3990623890070053275995,3990353673834713008699]),(218367,-14,-294,[5171197496453379605323]),(218363,14,294,[6130191877625436652242])]
def block38 : List Entry := [(204795,14,294,[3990623890070053276247]),(202651,-14,-252,[7311035716672353157658]),(202495,-14,-294,[3990623890070053275739]),(202463,7,147,[3990623890070053160987]),(202462,-7,-133,[3990623890070053160985]),(200543,14,280,[5170606398453672264459]),(192735,28,532,[7384806789679392440875,7237235088821078671918]),(191999,-70,-1470,[7458288647613865738879,7384789901179783168863,7311004050720427297119,7237235088821078673775,7310716945728786352703]),(190815,42,840,[7458288647613865738333,7236694656591990047054,7384789901179783168541]),(189855,42,840,[7458288647613865738347,7310716945728786352171,7237235088821078673453]),(186619,28,560,[7384806789679392440651,7310193402512689807902]),(185597,28,532,[7384806789679392440903,7250453504799103468814]),(183551,-14,-294,[7310193402512689809439]),(183550,14,266,[7310193402512689809437]),(175615,42,882,[7383979252972045681487,7311004050720427296863,7310716945728786352671])]
def block39 : List Entry := [(167935,7,147,[1431138145443741010523]),(167775,7,140,[7384215691679684985359]),(131071,-7,-147,[7181604374732957911935]),(129887,28,560,[1647023827750043616094,7181047054260951419229,7181334158739209668971]),(127631,-14,-266,[7181300381724891627850]),(127231,-14,-294,[7181587486233348751965]),(126463,-7,-147,[7177280918832984197743]),(126462,7,133,[7177280918832984197735]),(125355,-7,-133,[7177280918832984197161]),(125311,-35,-735,[7177280918832984310379,1647023827750043615854,7181047054260951418989,7176740486603895573035]),(125293,-7,-98,[7177280918832984195626]),(125279,14,280,[1647023827750043615822,5178960927332349347083]),(125278,-14,-252,[1647023827750043615814,5178960927332349347082]),(124415,42,882,[7181587486233348751983,7168059798544604940399,7172366365174895168047]),(124255,14,294,[7181047054260951531599]),(120063,-28,-588,[7177264030333375038031,7388787196870431294735]),(118655,28,588,[7181604374732958024287,7171825933202497947983]),(114687,21,441,[7181334158739209669247,7176740486603895573343]),(113503,-14,-280,[7181334158739209668715]),(113391,-42,-840,[7181300381724891628126,1647277155213983828061,7172417030945513883979])]
def block40 : List Entry := [(110079,7,147,[7388263653412683745039]),(110078,-7,-133,[7388263653412683745038]),(106495,-14,-294,[7172687247180854151775])]
def blocks : List (List Entry) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,block29,block30,block31,block32,block33,block34,block35,block36,block37,block38,block39,block40]
def entries := blocks.flatten
def table := entries.map expand
end SevenData
end
section
-- HeptRows
open Cuts Embeddings Strata Diagonals Sieve Batches SevenData Weights Residues GraphMass
namespace HeptRows
variable {p : Nat} [NeZero p]
def fingerprint (t : Graph) := mask (t.map fun d => 7*d.1 + d.2)
end HeptRows
end
section
-- FourCheck
open Lean.Grind Cuts Sieve Weights Embeddings Batches SevenData Assignments IndexSum Integrate
namespace FourCheck
abbrev Quad := Nat × Nat × Nat × Nat
def vertices := List.range 7
def quads : List Quad := vertices.flatMap fun a =>
  (vertices.filter (fun b => decide (a<b))).flatMap fun b =>
    (vertices.filter (fun c => decide (b<c))).flatMap fun c =>
      (vertices.filter (fun d => decide (c<d))).map fun d => (a,b,c,d)
def found (r : Row) (w : Quad) :=
  let (a,b,c,d) := w
  Rules.contains (graph r.1) [(1,a,b),(1,a,c),(1,a,d),(1,b,c),(1,b,d),(1,c,d)]
def keep (r : Row) := !(quads.any (found r))
def remaining := table.filter keep
variable {R : Type} [Field R]
noncomputable def value (X : List (Farey.Frame R)) (r : Row) := card X (List.range 7) (graph r.1)
noncomputable def column (X : List (Farey.Frame R)) (o : Bool) (l : List Row) :=
  total l (fun r => coeff o r * value X r)
end FourCheck
end
section
-- SevenRest
open Lean.Grind Cuts Farey Strata Residues Embeddings GraphMass Batches SevenData
open Weights FourCheck Assignments Integrate Delete
namespace SevenRest
variable {p : Nat} [NeZero p]
end SevenRest
end
section
-- Transfer
open Lean.Grind Farey Sieve Labelled Assignments Fusion Integrate Rules Computation
namespace Transfer
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
def perm (u i : Nat) := if i<7 then (u / 8^i)%8 else i
def valid (u : Nat) :=
  (List.range 7).all fun i => decide (perm (u/8^7) (perm u i)=i)
def mapTests (u : Nat) (g : Tests) :=
  g.map fun d => (d.1,perm u d.2.1,perm u d.2.2)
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
end Strip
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
theorem constant (n : Nat) (g : Tests) (b : bounded n g) (x y : MapV R) (e : alike n x y) : matchTests g x ↔ matchTests g y := by sorry
theorem agree (n : Nat) (g : Tests) (b : bounded n g) (L M : List (MapV R)) (a : Embeddings.index n [] L) (c : Embeddings.index n [] M) : count L g=count M g := by sorry
noncomputable def mass (T : Type) [CommRing T] (n : Nat) (g : Tests) : Int :=
  if e : ∃ L : List (MapV T), Embeddings.index n [] L then count (Classical.choose e) g else 0
variable {K : Type} [Field K]
def maps (X : List (Frame K)) (n : Nat) : List (MapV K) :=
  (runs X (List.range n)).map points
theorem complete (X : List (Frame K)) (h : transversal X) (n : Nat) : Embeddings.index n [] (maps X n) := by sorry
theorem evaluate (X : List (Frame K)) (n : Nat) (g : Tests) : count (maps X n) g=card X (List.range n) g := by sorry
theorem from_transversal (X : List (Frame K)) (h : transversal X) (n : Nat) (g : Tests) (b : bounded n g) : mass K n g = card X (List.range n) g := by sorry
end FullMaps
end
section
-- Bundles
open Lean.Grind Farey Assignments Integrate Batches Sieve Weights FourCheck Fibres Strip
namespace Bundles
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
def mini (k : Nat) (a b : Int) : Row := (select k SevenPack.pairs,a,b,[])
def trim (r : Row) : Row := (r.1,r.2.1,r.2.2.1,[])
theorem project (o : Bool) (l : List Row) : column X o l=column X o (l.map trim) := by sorry
theorem join (o : Bool) (l m : List Row) : column X o (l++m)=column X o l + column X o m := by sorry
def part0 : List Row := [mini 1994975 (7) (133),mini 1993055 (23) (483),mini 1908219 (-42) (-840),mini 1875451 (-7) (-140),mini 1855583 (-28) (-532),mini 1852535 (-7) (-147),mini 1842683 (28) (532),mini 1842015 (-42) (-882),mini 1841659 (-28) (-504)]
def part1 : List Row := [mini 1841503 (14) (294),mini 1841499 (-14) (-252),mini 1840477 (-21) (-315),mini 1840351 (42) (840),mini 1716447 (28) (532),mini 1714527 (49) (1029),mini 1714415 (63) (1134),mini 1710331 (84) (1680),mini 1707262 (28) (448)]
def part2 : List Row := [mini 1682942 (-21) (-441),mini 1647967 (42) (798),mini 1647855 (84) (1680),mini 1620831 (140) (2800),mini 1619703 (126) (2646),mini 1615199 (7) (140),mini 1608958 (14) (266),mini 1597727 (7) (133),mini 1588063 (-28) (-560)]
def part3 : List Row := [mini 1585807 (14) (210),mini 1585395 (7) (119),mini 1585375 (-14) (-266),mini 1585374 (7) (84),mini 1583455 (-28) (-560),mini 1583343 (-56) (-1008),mini 1582431 (-28) (-532),mini 1581407 (21) (378),mini 1581343 (-7) (-105)]
def part4 : List Row := [mini 1581199 (7) (70),mini 1577055 (-14) (-224),mini 1576190 (-7) (-105),mini 1575027 (7) (42),mini 1574687 (14) (224),mini 1574519 (14) (210),mini 1445727 (-84) (-1596),mini 1445615 (-154) (-3080),mini 1349535 (-70) (-1470)]
def part5 : List Row := [mini 1349367 (-126) (-2520),mini 1317727 (70) (1400),mini 1317371 (42) (756),mini 1315471 (-14) (-182),mini 1315059 (-7) (-84),mini 1315039 (7) (133),mini 1315038 (-7) (-63),mini 1313119 (14) (252),mini 1313007 (14) (266)]
def part6 : List Row := [mini 1312095 (14) (252),mini 1252187 (21) (441),mini 1251227 (42) (798),mini 1250809 (21) (399),mini 1249119 (-56) (-1120),mini 1248763 (-42) (-840),mini 1216351 (-28) (-560),mini 1215995 (-21) (-441),mini 1183583 (70) (1330)]
def part7 : List Row := [mini 1183227 (28) (560),mini 1182559 (-21) (-378),mini 1182203 (-7) (-133),mini 1182047 (7) (126),mini 1182043 (-7) (-112),mini 1181327 (-7) (-84),mini 1181083 (-14) (-168),mini 1150462 (-7) (-133),mini 1139039 (-28) (-560)]
def part8 : List Row := [mini 1133167 (-42) (-840),mini 1132319 (-28) (-476),mini 1132207 (-42) (-672),mini 1132151 (-42) (-756),mini 1131774 (-14) (-266),mini 1118123 (-14) (-266),mini 1118047 (14) (280),mini 1118046 (-14) (-252),mini 1115999 (-14) (-252)]
def part9 : List Row := [mini 1115935 (7) (105),mini 1115823 (14) (210),mini 1106271 (-14) (-266),mini 1099551 (-14) (-252),mini 1099383 (-14) (-266),mini 1088351 (28) (532),mini 1087995 (14) (252),mini 1087391 (42) (840),mini 1086973 (14) (266)]
def part10 : List Row := [mini 1085279 (14) (280),mini 946399 (-7) (-119),mini 944479 (-84) (-1680),mini 937759 (-42) (-798),mini 937647 (-77) (-1617),mini 859643 (112) (2240),mini 826875 (28) (560),mini 807007 (14) (224),mini 804127 (14) (252)]
def part11 : List Row := [mini 803959 (14) (266),mini 794107 (-28) (-532),mini 793439 (7) (140),mini 793083 (7) (119),mini 792927 (-14) (-280),mini 792923 (7) (112),mini 792207 (14) (252),mini 791963 (14) (238),mini 791901 (28) (392)]
def part12 : List Row := [mini 791775 (-14) (-266),mini 791774 (14) (182),mini 789855 (-28) (-560),mini 667871 (-7) (-119),mini 665951 (-7) (-140),mini 665839 (-21) (-357),mini 662111 (-28) (-560),mini 661755 (-14) (-266),mini 659231 (-14) (-266)]
def part13 : List Row := [mini 659119 (-28) (-504),mini 658875 (-14) (-266),mini 658686 (-14) (-210),mini 634799 (98) (1960),mini 634366 (42) (840),mini 599391 (-14) (-266),mini 599279 (-14) (-280),mini 593519 (-14) (-280),mini 572255 (-42) (-840)]
def part14 : List Row := [mini 571295 (-42) (-798),mini 571127 (-70) (-1400),mini 567063 (7) (112),mini 566701 (14) (238),mini 566687 (-14) (-266),mini 566623 (-7) (-140),mini 560815 (-14) (-252),mini 560759 (-14) (-266),mini 507891 (14) (280)]
def part15 : List Row := [mini 472783 (-56) (-1176),mini 466427 (28) (560),mini 440023 (-56) (-1120),mini 437747 (-56) (-1120),mini 422111 (14) (238),mini 420191 (35) (665),mini 420079 (56) (1120),mini 412926 (7) (133),mini 408271 (42) (840)]
def part16 : List Row := [mini 405223 (14) (266),mini 404979 (28) (560),mini 404958 (14) (252),mini 403807 (-7) (-133),mini 403795 (-7) (-112),mini 403789 (-7) (-77),mini 403663 (14) (238),mini 402639 (14) (252),mini 398559 (-14) (-266)]
def part17 : List Row := [mini 397151 (14) (266),mini 397039 (28) (560),mini 337295 (14) (252),mini 335355 (-28) (-560),mini 333043 (7) (126),mini 333037 (7) (91),mini 302587 (-14) (-280),mini 301407 (-14) (-280),mini 300959 (14) (280)]
def part18 : List Row := [mini 300791 (14) (266),mini 260603 (-84) (-1680),mini 222559 (28) (588),mini 218363 (14) (294),mini 202651 (-14) (-252),mini 202462 (-7) (-133),mini 200543 (14) (280),mini 192735 (28) (532),mini 190815 (42) (840)]
def part19 : List Row := [mini 189855 (42) (840),mini 186619 (28) (560),mini 185597 (28) (532),mini 183550 (14) (266),mini 167775 (7) (140),mini 129887 (28) (560),mini 127631 (-14) (-266),mini 126462 (7) (133),mini 125355 (-7) (-133)]
def part20 : List Row := [mini 125293 (-7) (-98),mini 125279 (14) (280),mini 125278 (-14) (-252),mini 124255 (14) (294),mini 113503 (-14) (-280),mini 113391 (-42) (-840),mini 110078 (-7) (-133)]
theorem link_table : remaining.map trim = part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17 ++ part18 ++ part19 ++ part20 := by sorry
theorem sum0 (q : good X p) : column X false part0 = ((-378)*p + (-140)*p*p)*(X.length:Int) + ((-84))*massE X + ((-28))*massF X + ((-7))*massG X ∧ column X true part0 = ((-7756)*p + (-2380)*p*p)*(X.length:Int) + ((-1764))*massE X + ((-532))*massF X + ((-147))*massG X := by sorry
theorem sum1 (q : good X p) : column X false part1 = ((4578)*p + (560)*p*p + (14)*p*p*p)*(X.length:Int) + ((84))*massE X + ((14))*massH X + ((-14))*massI X + ((49))*massK X ∧ column X true part1 = ((87192)*p + (11018)*p*p + (266)*p*p*p)*(X.length:Int) + ((1680))*massE X + ((294))*massH X + ((-252))*massI X + ((1029))*massK X := by sorry
theorem sum2 (q : good X p) : column X false part2 = ((4508)*p + (392)*p*p)*(X.length:Int) + ((105))*massE X + ((7))*massL X ∧ column X true part2 = ((89180)*p + (7448)*p*p)*(X.length:Int) + ((2205))*massE X + ((140))*massL X := by sorry
theorem sum3 (q : good X p) : column X false part3 = ((-2898)*p + (84)*p*p + (28)*p*p*p)*(X.length:Int) + ((-14))*massB X + ((56))*massC X ∧ column X true part3 = ((-52724)*p + (-406)*p*p + (210)*p*p*p)*(X.length:Int) + ((-238))*massB X + ((1120))*massC X := by sorry
theorem sum4 (q : good X p) : column X false part4 = ((-4452)*p + (-42)*p*p + (-28)*p*p*p + (70)*p*p*p*p)*(X.length:Int) + ((-70))*massE X ∧ column X true part4 = ((-85736)*p + (-2212)*p*p + (-294)*p*p*p + (532)*p*p*p*p)*(X.length:Int) + ((-1470))*massE X := by sorry
theorem sum5 (q : good X p) : column X false part5 = ((-1708)*p + (1694)*p*p + (-378)*p*p*p + (-14)*p*p*p*p)*(X.length:Int) ∧ column X true part5 = ((-30884)*p + (28322)*p*p + (-4564)*p*p*p + (-126)*p*p*p*p)*(X.length:Int) := by sorry
theorem sum6 (q : good X p) : column X false part6 = ((-476)*p + (924)*p*p)*(X.length:Int) + ((21))*massD X + ((21))*massE X ∧ column X true part6 = ((-11172)*p + (17220)*p*p)*(X.length:Int) + ((399))*massD X + ((441))*massE X := by sorry
theorem sum7 (q : good X p) : column X false part7 = ((-308)*p + (154)*p*p + (-434)*p*p*p)*(X.length:Int) ∧ column X true part7 = ((-4872)*p + (-392)*p*p + (-5432)*p*p*p)*(X.length:Int) := by sorry
theorem sum8 (q : good X p) : column X false part8 = ((-784)*p + (-2576)*p*p + (-84)*p*p*p)*(X.length:Int) ∧ column X true part8 = ((-17584)*p + (-44632)*p*p + (-1344)*p*p*p)*(X.length:Int) := by sorry
theorem sum9 (q : good X p) : column X false part9 = ((784)*p + (196)*p*p + (126)*p*p*p)*(X.length:Int) ∧ column X true part9 = ((16632)*p + (3080)*p*p + (1890)*p*p*p)*(X.length:Int) := by sorry
theorem sum10 (q : good X p) : column X false part10 = ((-448)*p + (504)*p*p + (14)*p*p*p)*(X.length:Int) + ((-77))*massE X ∧ column X true part10 = ((-5768)*p + (8232)*p*p + (210)*p*p*p)*(X.length:Int) + ((-1617))*massE X := by sorry
theorem sum11 (q : good X p) : column X false part11 = ((-2128)*p + (1512)*p*p + (196)*p*p*p)*(X.length:Int) ∧ column X true part11 = ((-35728)*p + (24640)*p*p + (2814)*p*p*p)*(X.length:Int) := by sorry
theorem sum12 (q : good X p) : column X false part12 = ((-3024)*p + (-560)*p*p + (84)*p*p*p)*(X.length:Int) ∧ column X true part12 = ((-58352)*p + (-10192)*p*p + (868)*p*p*p)*(X.length:Int) := by sorry
theorem sum13 (q : good X p) : column X false part13 = ((28)*p + (-672)*p*p + (-84)*p*p*p)*(X.length:Int) ∧ column X true part13 = ((1568)*p + (-12320)*p*p + (-1260)*p*p*p)*(X.length:Int) := by sorry
theorem sum14 (q : good X p) : column X false part14 = ((-3024)*p + (28)*p*p)*(X.length:Int) ∧ column X true part14 = ((-57008)*p + (-980)*p*p)*(X.length:Int) := by sorry
theorem sum15 (q : good X p) : column X false part15 = ((1316)*p + (322)*p*p + (28)*p*p*p)*(X.length:Int) + ((-56))*massE X ∧ column X true part15 = ((25172)*p + (6006)*p*p + (476)*p*p*p)*(X.length:Int) + ((-1176))*massE X := by sorry
theorem sum16 (q : good X p) : column X false part16 = ((-224)*p + (1036)*p*p + (-182)*p*p*p)*(X.length:Int) ∧ column X true part16 = ((-1344)*p + (16912)*p*p + (-2282)*p*p*p)*(X.length:Int) := by sorry
theorem sum17 (q : good X p) : column X false part17 = ((-560)*p + (616)*p*p + (70)*p*p*p)*(X.length:Int) ∧ column X true part17 = ((-10248)*p + (11200)*p*p + (910)*p*p*p)*(X.length:Int) := by sorry
theorem sum18 (q : good X p) : column X false part18 = ((840)*p + (-56)*p*p)*(X.length:Int) + ((84))*massE X ∧ column X true part18 = ((16128)*p + (-840)*p*p)*(X.length:Int) + ((1764))*massE X := by sorry
theorem sum19 (q : good X p) : column X false part19 = ((2660)*p + (378)*p*p)*(X.length:Int) + ((-42))*massD X ∧ column X true part19 = ((52836)*p + (7182)*p*p)*(X.length:Int) + ((-798))*massD X := by sorry
theorem sum20 (q : good X p) : column X false part20 = ((-448)*p + (-294)*p*p + (-28)*p*p*p)*(X.length:Int) + ((-28))*massD X + ((28))*massE X ∧ column X true part20 = ((-10220)*p + (-4844)*p*p + (-392)*p*p*p)*(X.length:Int) + ((-504))*massD X + ((588))*massE X := by sorry
theorem collected (q : good X p) : column X false remaining = ((-6146)*p + (4060)*p*p + (-658)*p*p*p + (56)*p*p*p*p)*(X.length:Int) + ((-14))*massB X + ((56))*massC X + ((-49))*massD X + ((35))*massE X + ((-28))*massF X + ((-7))*massG X + ((14))*massH X + ((-14))*massI X + ((49))*massK X + ((7))*massL X ∧ column X true remaining = ((-100688)*p + (62062)*p*p + (-7924)*p*p*p + (406)*p*p*p*p)*(X.length:Int) + ((-238))*massB X + ((1120))*massC X + ((-903))*massD X + ((651))*massE X + ((-532))*massF X + ((-147))*massG X + ((294))*massH X + ((-252))*massI X + ((1029))*massK X + ((140))*massL X := by sorry
end Bundles
end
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
theorem combine (q : good X p) (size : 2*(X.length:Int)=p^2-1) (o : Bool) : 2*column X o remaining=p*(p^2-1)*base o p+2*correction R o := by sorry
theorem evaluated {n : Nat} [NeZero n] (hp : prime n) (odd : n%2=1) (big : 5≤n) (o : Bool) : 2*tabulate n 7 o remaining = (n:Int)*((n:Int)^2-1)*base o n+2*correction (Fin n) o := by sorry
theorem from_words {n : Nat} [NeZero n] (hp : prime n) (odd : n%2=1) (big : 5≤n) : (n:Int)*((n:Int)^2-1)*(((solutions n 7).filter rr).length:Int) = (n:Int)*((n:Int)^2-1)*base false n+2*correction (Fin n) false ∧ (n:Int)*((n:Int)^2-1)*(((solutions (2*n) 7).filter (oc n)).length:Int) = (n:Int)*((n:Int)^2-1)*base true n+2*correction (Fin n) true := by sorry
end SevenLinear
end
