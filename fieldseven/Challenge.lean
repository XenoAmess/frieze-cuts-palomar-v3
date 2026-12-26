module
public import Std
@[expose] public section
open Lean.Grind
open scoped Classical
namespace Labelled
end Labelled
section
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
end Cuts
end
section
namespace Cuts
variable {R : Type} [CommRing R]
def cross (x y : R × R) := x.1*y.2-x.2*y.1
def top (P : Mat R) := (P.a,P.b)
def bot (P : Mat R) := (P.c,P.d)
def oriented (P : Mat R) := cross (bot P) (top P) = 1
end Cuts
end
section
namespace Cuts
variable {R : Type} [CommRing R]
def flip (z : R × R) := (-z.1,-z.2)
def same (v w : R × R) := v = w ∨ v = flip w
end Cuts
end
section
namespace Sieve
variable {α : Type}
def total (l : List α) (f : α → Int) := (l.map f).sum
def hit (b : Bool) : Int := if b then 1 else 0
end Sieve
end
section
open Cuts
namespace Strata
open scoped Fin.IntCast
variable {X Y : Type}
variable {p : Nat} [NeZero p]
def cart (l : List X) (r : List Y) :=
  l.flatMap (fun a => r.map (fun b => (a,b)))
noncomputable def rr (w : List (Fin p)) := decide (reducible w)
end Strata
end
section
namespace Residues
def prime (p : Nat) := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d=1 ∨ d=p
end Residues
end
section
namespace Roots
variable {R : Type} [Field R] [DecidableEq R]
noncomputable def chi (d : R) : Int :=
  if d = 0 then 0 else if ∃ y : R, y*y = d then 1 else -1
end Roots
end
section
open Cuts Sieve
namespace Embeddings
variable {R : Type} [CommRing R]
abbrev Graph := List (Nat × Nat)
abbrev V (R : Type) := R × R
abbrev MapV (R : Type) := Nat → V R
def edge (u v : V R) := sign (cross u v)
def satisfies (g : Graph) (x : MapV R) := ∀ e ∈ g, edge (x e.1) (x e.2)
def alike (n : Nat) (x y : MapV R) := ∀ i<n, same (x i) (y i)
def live (n : Nat) (x : MapV R) := ∀ i<n, x i≠(0,0)
def index (n : Nat) (g : Graph) (L : List (MapV R)) :=
  (∀ x ∈ L, live n x ∧ satisfies g x) ∧
  ∀ y, live n y ∧ satisfies g y → total L (fun x => hit (decide (alike n x y)))=1
end Embeddings
end
section
namespace Assignments
abbrev Clause := Nat × Nat × Nat
abbrev Tests := List Clause
noncomputable def ind (b : Prop) : Int := if b then 1 else 0
end Assignments
end
section
open Assignments
namespace Computation
def decode (l : List Nat) : Tests := l.map fun k => (k/100,k/10%10,k%10)
end Computation
end
section
open Cuts Embeddings Assignments
namespace FullMaps
variable {R : Type} [CommRing R]
def matchTests (g : Tests) (x : MapV R) :=
  ∀ d ∈ g, if d.1=1 then sign (cross (x d.2.1) (x d.2.2))
    else if d.1=0 then cross (x d.2.1) (x d.2.2)=0 else same (x d.2.1) (x d.2.2)
def bounded (n : Nat) (g : Tests) := g.all fun d => decide (d.2.1<n ∧ d.2.2<n)
end FullMaps
end
section
open Sieve Cuts Embeddings Assignments FullMaps
namespace DistinctIndex
variable {R : Type} [CommRing R]
def uniqueImages (n : Nat) (x : MapV R) :=
  ∀ i<n, ∀ j<n, same (x i) (x j) → i=j
def valid (n : Nat) (g : Tests) (x : MapV R) := matchTests g x ∧ uniqueImages n x
noncomputable def number (n : Nat) (L : List (MapV R)) (g : Tests) :=
  total L fun x => ind (valid n g x)
noncomputable def value (T : Type) [CommRing T] (n : Nat) (g : Tests) : Int :=
  if e : ∃ L : List (MapV T), Embeddings.index n [] L then number n (Classical.choose e) g else 0
end DistinctIndex
end
section
open Cuts Embeddings Assignments Sieve FullMaps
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
def catalogue (n : Nat) (g : Tests) (a b : Nat) (D : List (MapV R)) :=
  (∀ x ∈ D, live n x ∧ meets n g a b (initial R) x) ∧
  ∀ y, live n y → meets n g a b (initial R) y →
    total D (fun x => hit (decide (alike n x y)))=1
end Pin
end
section
open Computation DistinctIndex
namespace SevenTable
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
end SevenTable
end
section
open Cuts Embeddings
namespace Neighbours
variable {R : Type} [CommRing R]
def free (a b : V R) (t : R) : V R := (b.1+t*a.1,b.2+t*a.2)
def meet (iv : R → R) (a b : V R) (t : R) : V R :=
  ((a.1+t*b.1)*iv (cross a b),(a.2+t*b.2)*iv (cross a b))
end Neighbours
end
section
open Assignments
namespace Recipe
variable {R : Type} [CommRing R]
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
def params (l : List R) (iv : R → R) :=
  (2:R)≠0 ∧ (∀ u, u≠0 → u*iv u=1) ∧ l.Nodup ∧ (∀ u, u ∈ l)
end Recipe
end
section
open Cuts Embeddings
namespace Arrange
variable {R : Type} [CommRing R]
def writeAt (x : MapV R) (i : Nat) (z : V R) : MapV R := fun j => if i=j then z else x j
def beginAt (R : Type) [CommRing R] (a : Nat) : MapV R :=
  fun i => if i=a then bot (Pin.initial R) else top (Pin.initial R)
end Arrange
end
section
open Cuts Sieve Assignments Recipe Arrange Embeddings Neighbours
namespace Strings
variable {R : Type} [CommRing R]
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
end Strings
end
section
open Strings Computation Assignments FullMaps Recipe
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
end Schedules
end
section
open Cuts Embeddings
namespace Signs
variable {R : Type} [CommRing R]
def separated (l : List Nat) (x : MapV R) :=
  ∀ i ∈ l, ∀ j ∈ l, same (x i) (x j) → i=j
end Signs
end
section
namespace Polys
variable {R : Type} [CommRing R]
abbrev P := List Int
def attach (a : Int) (u : P) : P :=
  if a=0 ∧ u=[] then [] else a::u
def plus : P → P → P
  | [],v => v
  | u,[] => u
  | a::u,b::v => attach (a+b) (plus u v)
def times (a : Int) : P → P
  | [] => []
  | b::v => attach (a*b) (times a v)
def prod : P → P → P
  | [],_ => []
  | a::u,v => plus (times a v) (attach 0 (prod u v))
def diff (u v : P) := plus u (times (-1) v)
def atX (x : R) : P → R
  | [] => 0
  | a::u => @Int.cast R Ring.intCast a + x * atX x u
end Polys
end
section
open Polys
namespace Triples
abbrev T := P × P × P
abbrev Grid := Nat → T
def X (u : T) := u.1
def Y (u : T) := u.2.1
def D (u : T) := u.2.2
def det (u v : T) := diff (prod (X u) (Y v)) (prod (Y u) (X v))
def line (a b : T) (t d : P) : T :=
  (plus (prod (X a) (D b)) (prod (prod t (X b)) (D a)),
   plus (prod (Y a) (D b)) (prod (prod t (Y b)) (D a)),d)
def singleStep (a b : T) := line b a [0,1] (prod (D b) (D a))
def coeff (k h : Nat) : P := if k=0 then [] else if h=0 then [1] else [-1]
def pairStep (a b : T) (k h : Nat) := line a b (coeff k h) (det a b)
def initial (a : Nat) : Grid :=
  fun i => if i=a then ([1],[],[1]) else ([],[1],[1])
def write (u : Grid) (i : Nat) (w : T) : Grid := fun j => if i=j then w else u j
end Triples
end
section
open Polys Triples
namespace Bans
abbrev Groups := List (List P)
abbrev System := List P × Groups
def bothSigns (w v : T) : Groups :=
  [[plus (prod (X w) (D v)) (prod (X v) (D w)),
    plus (prod (Y w) (D v)) (prod (Y v) (D w))],
   [diff (prod (X w) (D v)) (prod (X v) (D w)),
    diff (prod (Y w) (D v)) (prod (Y v) (D w))]]
def block (w : T) (l : List Nat) (u : Grid) : Groups :=
  [D w] :: l.flatMap (fun j => bothSigns w (u j))
def prepend (w : T) (l : List Nat) (u : Grid) (s : System) : System :=
  (s.1,block w l u ++ s.2)
end Bans
end
section
open Polys Triples Bans Assignments Schedules Recipe
namespace Residual
def square (v : P) := prod v v
def equation (u : Grid) (e : Clause) :=
  let a := u e.2.1
  let b := u e.2.2
  diff (square (det a b)) (if e.1=1 then square (prod (D a) (D b)) else [])
def finish (g : Tests) (u : Grid) : Bans.System :=
  ((g.reverse.map (equation u)).filter (fun q => !q.isEmpty),[])
def suited (d : Spec) :=
  d.2.1.all (fun e => decide (e.1≤1)) &&
  (List.range d.1).all (fun i => (List.range d.1).any fun j => link d.2.1 1 i j)
end Residual
end
section
open Polys Triples Bans Assignments Schedules Recipe Strings Residual
namespace Clear
def failed : Bans.System := ([],[[]])
def next (u : Grid) (k a b h : Nat) :=
  if k=2 then singleStep (u a) (u b) else pairStep (u a) (u b) k h
def expand (g : Tests) (l : List Nat) : List Op → Grid → List Nat → Bans.System
  | [],u,[] => finish g u
  | (i,k,a,b)::q,u,h::t =>
    let w := next u k a b h
    prepend w l u (expand g (l++[i]) q (write u i w) t)
  | _,_,_ => failed
def system (d : Spec) (bits : List Nat) :=
  expand d.2.1 [d.2.2.1,d.2.2.2.1] (guide d) (Triples.initial d.2.2.1) bits
end Clear
end
section
namespace Atlas
abbrev Entry := List Nat × Bans.System
def rowA : List Entry := [
  ([0,1],([[3]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[2],[]],[[],[-2]]])),
  ([1,0],([[3]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[2],[]],[[],[2]]]))]
def rowB : List Entry := [
  ([0,0,0,0],([[1,2,0,2,-1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[2],[0,1]],[[],[0,1]],[[1],[1,1]],[[1],[-1,1]],[[2],[1,1]],[[],[-1,1]],[[-1,1]],[[1,1],[1,1]],[[3,-1],[1,1]],[[2],[0,2]],[[2],[2]],[[1,1],[0,2]],[[3,-1],[2]],[[1,1],[1,0,1]],[[3,-1],[1,2,-1]],[[0,1]],[[1,1],[]],[[1,-1],[]],[[1],[0,1]],[[1],[0,-1]],[[1,1],[0,1]],[[1,-1],[0,-1]],[[1,1],[0,0,1]],[[1,-1],[0,0,-1]],[[-1,3],[0,1,1]],[[-1,-1],[0,-1,-1]]])),
  ([1,0,0,0],([[1,-2,0,-2,-1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[2],[0,1]],[[],[0,1]],[[1],[1,1]],[[1],[-1,1]],[[2],[-1,1]],[[],[1,1]],[[1,1]],[[3,1],[-1,1]],[[1,-1],[-1,1]],[[2],[0,2]],[[2],[-2]],[[3,1],[-2]],[[1,-1],[0,2]],[[3,1],[-1,2,1]],[[1,-1],[-1,0,-1]],[[0,1]],[[1,1],[]],[[1,-1],[]],[[1],[0,1]],[[1],[0,-1]],[[1,1],[0,-1]],[[1,-1],[0,1]],[[1,1],[0,0,1]],[[1,-1],[0,0,-1]],[[1,3],[0,-1,1]],[[1,-1],[0,1,-1]]]))]
def rowC : List Entry := [
  ([0,0,1,0],([[5]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[1]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[3],[5]],[[1],[1]],[[2]],[[1],[]],[[-3],[]],[[-1],[2]],[[-1],[-2]],[[1],[2]],[[-3],[-2]],[[3],[4]],[[-1],[-4]],[[-5],[-6]],[[3],[6]]])),
  ([1,1,0,0],([[5]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[-1],[3]],[[-3],[3]],[[-2],[4]],[[-2],[2]],[[-1],[2]],[[-3],[4]],[[1],[-1]],[[3],[-5]],[[2]],[[1],[]],[[-3],[]],[[-1],[2]],[[-1],[-2]],[[1],[-2]],[[-3],[2]],[[-1],[4]],[[3],[-4]],[[-5],[6]],[[3],[-6]]]))]
def rowD : List Entry := [
  ([0,0,0,0],([[4,0,-1,2,-1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,-1]],[[0,2],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[0,0,-2],[2,-4]],[[0,-2],[-2]]])),
  ([1,0,0,1],([[4,0,-1,-2,-1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,1]],[[0,2],[2,-1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[0,0,2],[2,4]],[[0,-2],[-2]]]))]
def rowE : List Entry := [
  ([0,0,0,0],([[15]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[3],[1]],[[1],[1]],[[2],[2]],[[2],[]],[[3],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[-1],[1]],[[3],[3]],[[-1]],[[2],[2]],[[4],[2]],[[3],[1]],[[3],[3]],[[2],[1]],[[4],[3]],[[1],[1]],[[5],[3]],[[-4],[-4]],[[-2],[]]])),
  ([1,0,1,1],([[15]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[1],[-1]],[[3],[-1]],[[2],[-2]],[[2],[]],[[1],[]],[[3],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[-1],[-1]],[[3],[-3]],[[1]],[[-2],[2]],[[-4],[2]],[[-3],[3]],[[-3],[1]],[[-2],[1]],[[-4],[3]],[[5],[-3]],[[1],[-1]],[[2],[]],[[4],[-4]]]))]
def rowF : List Entry := [
  ([0,0,0,0,0],([[-1,0,11,-24,21,-8,1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[-1,-1]],[[],[3,-1]],[[2,2],[3,-1]],[[1,1],[2,-2]],[[1,1],[4]],[[],[2,-2]],[[2,2],[4]],[[1,0,-1],[2,-2]],[[1,2,1],[4]],[[0,-2,-2],[1,-6,1]],[[2,2],[5,-2,1]],[[-1,1]],[[0,3,-1],[3,-1]],[[2,1,-1],[3,-1]],[[1,2,-1],[2]],[[1,2,-1],[4,-2]],[[0,3,-1],[2]],[[2,1,-1],[4,-2]],[[1,1],[2]],[[1,3,-2],[4,-2]],[[0,1,-2,1],[1,-2,1]],[[2,1,-4,1],[5,-6,1]],[[-2,-3,0,1],[-6,2]],[[0,-3,-2,1],[0,-6,2]]])),
  ([0,0,0,0,1],([[3,-12,19,-16,9,-4,1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[-1,-1]],[[],[3,-1]],[[2,2],[3,-1]],[[1,1],[2,-2]],[[1,1],[4]],[[],[2,-2]],[[2,2],[4]],[[1,0,-1],[2,-2]],[[1,2,1],[4]],[[0,-2,-2],[1,-6,1]],[[2,2],[5,-2,1]],[[-1,1]],[[-2,1,-1],[-1,-1]],[[0,-1,-1],[-1,-1]],[[-1,0,-1],[-2]],[[-1,0,-1],[0,-2]],[[-2,1,-1],[-2]],[[0,-1,-1],[0,-2]],[[-1,-1],[-2]],[[-1,1,-2],[0,-2]],[[-2,1,0,1],[-3,2,1]],[[0,1,-2,1],[1,-2,1]],[[0,1,2,1],[-2,6]],[[2,1,0,1],[4,-2,2]]])),
  ([1,0,1,1,0],([[3,12,19,16,9,4,1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[-1,1]],[[-2,2],[3,1]],[[],[3,1]],[[-1,1],[2,2]],[[-1,1],[4]],[[-2,2],[4]],[[],[2,2]],[[-1,0,1],[2,2]],[[-1,2,-1],[4]],[[-2,2],[5,2,1]],[[0,-2,2],[1,6,1]],[[-1,-1]],[[0,-1,1],[-1,1]],[[2,1,1],[-1,1]],[[1,0,1],[-2]],[[1,0,1],[0,2]],[[0,-1,1],[0,2]],[[2,1,1],[-2]],[[1,-1],[-2]],[[1,1,2],[0,2]],[[0,1,2,1],[1,2,1]],[[2,1,0,1],[-3,-2,1]],[[0,1,-2,1],[-2,-6]],[[-2,1,0,1],[4,2,2]]])),
  ([1,0,1,1,1],([[-1,0,11,24,21,8,1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[-1,1]],[[-2,2],[3,1]],[[],[3,1]],[[-1,1],[2,2]],[[-1,1],[4]],[[-2,2],[4]],[[],[2,2]],[[-1,0,1],[2,2]],[[-1,2,-1],[4]],[[-2,2],[5,2,1]],[[0,-2,2],[1,6,1]],[[-1,-1]],[[-2,1,1],[3,1]],[[0,3,1],[3,1]],[[-1,2,1],[2]],[[-1,2,1],[4,2]],[[-2,1,1],[4,2]],[[0,3,1],[2]],[[-1,1],[2]],[[-1,3,2],[4,2]],[[-2,1,4,1],[5,6,1]],[[0,1,2,1],[1,2,1]],[[2,-3,0,1],[-6,-2]],[[0,-3,2,1],[0,6,2]]]))]
def rowG : List Entry := [
  ([0,0,0,0,1],([[3,-8,-8,32,-16]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1],[1]],[[-1,-1],[-3]],[[1,-2]],[[2,-3],[1]],[[0,1],[1]],[[1,-1],[2,-2]],[[1,-1],[0,2]],[[2,-3],[2,-2]],[[0,1],[0,2]],[[0,-1],[1,-4]],[[-2,3],[-3,4]],[[1,0,-2],[2,-2]],[[1,-2,2],[0,2]],[[1,-2]],[[2,-1],[3]],[[0,3],[3]],[[1,1],[4,-2]],[[1,1],[2,2]],[[2,-1],[4,-2]],[[0,3],[2,2]],[[0,-3],[-1,-4]],[[-2,1],[-5,4]],[[1,2,-2],[4,-2]],[[1,0,2],[2,2]],[[2,-4],[4,-8]],[[0,2,-4],[2,-4]]])),
  ([0,0,0,1,0],([[3,-8,-8,32,-16]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1],[1]],[[-1,-1],[-3]],[[1,-2]],[[2,-1],[3]],[[0,3],[3]],[[1,1],[4,-2]],[[1,1],[2,2]],[[2,-1],[4,-2]],[[0,3],[2,2]],[[0,-3],[-1,-4]],[[-2,1],[-5,4]],[[1,2,-2],[4,-2]],[[1,0,2],[2,2]],[[1,-2]],[[2,-3],[1]],[[0,1],[1]],[[1,-1],[2,-2]],[[1,-1],[0,2]],[[2,-3],[2,-2]],[[0,1],[0,2]],[[0,-1],[1,-4]],[[-2,3],[-3,4]],[[1,0,-2],[2,-2]],[[1,-2,2],[0,2]],[[2,-4],[4,-8]],[[0,-2,4],[-2,4]]])),
  ([1,1,0,0,1],([[3,8,-8,-32,-16]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[-1,-1],[1]],[[1,-1],[-3]],[[-1,-2]],[[-2,-3],[1]],[[0,1],[1]],[[-1,-1],[0,-2]],[[-1,-1],[2,2]],[[-2,-3],[2,2]],[[0,1],[0,-2]],[[2,3],[-3,-4]],[[0,-1],[1,4]],[[-1,-2,-2],[0,-2]],[[-1,0,2],[2,2]],[[-1,-2]],[[-2,-1],[3]],[[0,3],[3]],[[-1,1],[2,-2]],[[-1,1],[4,2]],[[-2,-1],[4,2]],[[0,3],[2,-2]],[[2,1],[-5,-4]],[[0,-3],[-1,4]],[[-1,0,-2],[2,-2]],[[-1,2,2],[4,2]],[[2,4],[-4,-8]],[[0,-2,-4],[-2,-4]]])),
  ([1,1,0,1,0],([[3,8,-8,-32,-16]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[-1,-1],[1]],[[1,-1],[-3]],[[-1,-2]],[[-2,-1],[3]],[[0,3],[3]],[[-1,1],[2,-2]],[[-1,1],[4,2]],[[-2,-1],[4,2]],[[0,3],[2,-2]],[[2,1],[-5,-4]],[[0,-3],[-1,4]],[[-1,0,-2],[2,-2]],[[-1,2,2],[4,2]],[[-1,-2]],[[-2,-3],[1]],[[0,1],[1]],[[-1,-1],[0,-2]],[[-1,-1],[2,2]],[[-2,-3],[2,2]],[[0,1],[0,-2]],[[2,3],[-3,-4]],[[0,-1],[1,4]],[[-1,-2,-2],[0,-2]],[[-1,0,2],[2,2]],[[2,4],[-4,-8]],[[0,2,4],[2,4]]]))]
def rowH : List Entry := [
  ([0,0,1,0,1],([[-9]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[-1]],[[-2],[-3]],[[],[-3]],[[-1],[-4]],[[-1],[-2]],[[-2],[-4]],[[],[-2]],[[],[1]],[[2],[5]],[[-3]],[[-5],[-3]],[[1],[-3]],[[-2],[-6]],[[-2],[]],[[-5],[-6]],[[1],[]],[[-1],[-3]],[[5],[9]],[[5],[12]],[[-1],[-6]],[[1]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[3],[5]],[[1],[1]],[[1],[]],[[3],[6]],[[4],[6]],[[8],[12]]])),
  ([1,1,1,0,0],([[-9]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[2],[-3]],[[],[-3]],[[1],[-2]],[[1],[-4]],[[2],[-4]],[[],[-2]],[[-2],[5]],[[],[1]],[[-3]],[[-1],[-3]],[[5],[-3]],[[2],[-6]],[[2],[]],[[-1],[]],[[5],[-6]],[[1],[-3]],[[-5],[9]],[[-1],[6]],[[5],[-12]],[[1]],[[-1],[3]],[[-3],[3]],[[-2],[4]],[[-2],[2]],[[-1],[2]],[[-3],[4]],[[1],[-1]],[[3],[-5]],[[-1],[]],[[-3],[6]],[[8],[-12]],[[4],[-6]]]))]
def rowI : List Entry := [
  ([0,0,0,1,0],([[0,0,0,8,-8,4]],[[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[0,1]],[[0,2,-1],[2,-1]],[[0,0,-1],[2,-1]],[[0,1,-1],[2]],[[0,1,-1],[2,-2]],[[0,1],[2]],[[0,1,-2],[2,-2]],[[0,0,0,1],[0,0,1]],[[0,0,-2,1],[0,-4,1]],[[2,-1]],[[2,-1,1],[-2,1]],[[-2,1,1],[-2,1]],[[0,0,1],[]],[[0,0,1],[-4,2]],[[0,2],[]],[[0,-2,2],[-4,2]],[[0,2,-1,-1],[4,0,-1]],[[0,-2,1,-1],[-4,4,-1]],[[0,2,-3,2],[4,-6,2]],[[0,-2,3],[-4,2]],[[0,-1,1]],[[],[2]],[[0,2,-2],[2]],[[0,1,-1],[2,-1,1]],[[0,1,-1],[2,1,-1]],[[0,1,-2,1],[2,-1,1]],[[0,1,0,-1],[2,1,-1]],[[0,0,-2,2],[0,-4,2]],[[],[0,0,-2]],[[0,0,0,1,-1],[0,0,3,-1]],[[0,0,2,-3,1],[0,4,-3,1]],[[0,2,-3,0,1],[4,0,-3,1]],[[0,2,-3,2,-1],[4,-4,3,-1]]])),
  ([0,0,1,0,0],([[0,0,0,-8,-8,-4]],[[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[0,1]],[[0,0,-1],[-2,-1]],[[0,-2,-1],[-2,-1]],[[0,-1,-1],[-2]],[[0,-1,-1],[-2,-2]],[[0,-1],[-2]],[[0,-1,-2],[-2,-2]],[[0,0,2,1],[0,4,1]],[[0,0,0,1],[0,0,1]],[[-2,-1]],[[-2,-1,-1],[-2,-1]],[[2,1,-1],[-2,-1]],[[0,0,-1],[-4,-2]],[[0,0,-1],[]],[[0,-2,-2],[-4,-2]],[[0,2],[]],[[0,-2,-1,1],[-4,0,1]],[[0,2,1,1],[4,4,1]],[[0,2,3],[4,2]],[[0,-2,-3,-2],[-4,-6,-2]],[[0,1,1]],[[],[-2]],[[0,-2,-2],[-2]],[[0,-1,-1],[-2,1,1]],[[0,-1,-1],[-2,-1,-1]],[[0,-1,0,1],[-2,1,1]],[[0,-1,-2,-1],[-2,-1,-1]],[[0,0,2,2],[0,4,2]],[[],[0,0,-2]],[[0,0,-2,-3,-1],[0,-4,-3,-1]],[[0,0,0,1,1],[0,0,3,1]],[[0,2,3,0,-1],[4,0,-3,-1]],[[0,2,3,2,1],[4,4,3,1]]]))]
def rowJ : List Entry := [
  ([0,0,0,0,0],([[4,0,-1,2,-1],[4,-4,4]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,-1]],[[0,2],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[0,0,-2],[2,-4]],[[0,-2],[-2]],[[0,1]],[[0,2,-1],[2,-1]],[[0,0,-1],[2,-1]],[[0,1,-1],[2]],[[0,1,-1],[2,-2]],[[0,2,-1],[2]],[[0,0,-1],[2,-2]],[[0,1],[2]],[[0,1,-2],[2,-2]],[[0,0,0,1],[0,0,1]],[[0,0,-2,1],[0,-4,1]],[[0,2,-1,1],[2,-1,1]],[[0,0,-3,1],[2,-5,1]]])),
  ([0,0,0,0,1],([[4,0,-1,2,-1],[4,4,-4]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,-1]],[[0,2],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[0,0,-2],[2,-4]],[[0,-2],[-2]],[[0,1]],[[0,0,-1],[-2,-1]],[[0,-2,-1],[-2,-1]],[[0,-1,-1],[-2]],[[0,-1,-1],[-2,-2]],[[0,0,-1],[-2]],[[0,-2,-1],[-2,-2]],[[0,-1],[-2]],[[0,-1,-2],[-2,-2]],[[0,0,2,1],[0,4,1]],[[0,0,0,1],[0,0,1]],[[0,0,1,1],[-2,3,1]],[[0,-2,-1,1],[-2,-1,1]]])),
  ([1,0,0,1,0],([[4,0,-1,-2,-1],[4,-4,-4]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,1]],[[0,2],[2,-1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[0,0,2],[2,4]],[[0,-2],[-2]],[[0,1]],[[0,2,-1],[2,-1]],[[0,0,-1],[2,-1]],[[0,1,-1],[2]],[[0,1,-1],[2,-2]],[[0,2,-1],[2,-2]],[[0,0,-1],[2]],[[0,1],[2]],[[0,1,-2],[2,-2]],[[0,0,0,1],[0,0,1]],[[0,0,-2,1],[0,-4,1]],[[0,2,-1,-1],[2,-1,-1]],[[0,0,1,-1],[2,3,-1]]])),
  ([1,0,0,1,1],([[4,0,-1,-2,-1],[4,4,4]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,1]],[[0,2],[2,-1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[0,0,2],[2,4]],[[0,-2],[-2]],[[0,1]],[[0,0,-1],[-2,-1]],[[0,-2,-1],[-2,-1]],[[0,-1,-1],[-2]],[[0,-1,-1],[-2,-2]],[[0,0,-1],[-2,-2]],[[0,-2,-1],[-2]],[[0,-1],[-2]],[[0,-1,-2],[-2,-2]],[[0,0,2,1],[0,4,1]],[[0,0,0,1],[0,0,1]],[[0,0,-3,-1],[-2,-5,-1]],[[0,-2,-1,-1],[-2,-1,-1]]]))]
def rowK : List Entry := [
  ([0,0,1,0,0],([[7]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[1]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[3],[5]],[[1],[1]],[[-3]],[[-4],[-3]],[[2],[-3]],[[-1],[-6]],[[-1],[]],[[-4],[-6]],[[2],[]],[[-2],[-3]],[[4],[9]],[[5],[6]],[[-7],[-12]],[[1]],[[4],[5]],[[2],[5]],[[3],[6]],[[3],[4]],[[4],[6]],[[2],[4]],[[-2],[-3]],[[-4],[-7]],[[1],[2]],[[5],[8]],[[-10],[-18]],[[-8],[-12]]])),
  ([1,1,0,0,1],([[7]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[-1],[3]],[[-3],[3]],[[-2],[4]],[[-2],[2]],[[-1],[2]],[[-3],[4]],[[1],[-1]],[[3],[-5]],[[3]],[[2],[3]],[[-4],[3]],[[-1],[6]],[[-1],[]],[[2],[]],[[-4],[6]],[[-2],[3]],[[4],[-9]],[[-7],[12]],[[5],[-6]],[[1]],[[-2],[5]],[[-4],[5]],[[-3],[6]],[[-3],[4]],[[-2],[4]],[[-4],[6]],[[2],[-3]],[[4],[-7]],[[-5],[8]],[[-1],[2]],[[-10],[18]],[[-8],[12]]]))]
def rowL : List Entry := [
  ([0,0,0,0,1],([[24]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[3],[1]],[[1],[1]],[[2],[2]],[[2],[]],[[3],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[-1],[1]],[[3],[3]],[[-1]],[[2],[2]],[[4],[2]],[[3],[1]],[[3],[3]],[[2],[1]],[[4],[3]],[[1],[1]],[[5],[3]],[[-4],[-4]],[[-2],[]],[[1]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[],[-2]],[[-4],[-4]],[[3],[5]],[[1],[1]],[[5],[5]],[[-1],[1]]])),
  ([1,0,1,1,0],([[24]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[1],[-1]],[[3],[-1]],[[2],[-2]],[[2],[]],[[1],[]],[[3],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[-1],[-1]],[[3],[-3]],[[1]],[[-2],[2]],[[-4],[2]],[[-3],[3]],[[-3],[1]],[[-2],[1]],[[-4],[3]],[[5],[-3]],[[1],[-1]],[[2],[]],[[4],[-4]],[[1]],[[-1],[3]],[[-3],[3]],[[-2],[4]],[[-2],[2]],[[-1],[2]],[[-3],[4]],[[4],[-4]],[[],[-2]],[[1],[-1]],[[3],[-5]],[[-5],[5]],[[1],[1]]]))]
def book : List (List Entry) := [rowA,rowB,rowC,rowD,rowE,rowF,rowG,rowH,rowI,rowJ,rowK,rowL]
end Atlas
end
section
open Polys
namespace Screens
def nonzeroPoly (f : P) := f.any (fun c => c != 0)
def possible (s : Bans.System) := s.2.all (fun row => row.any nonzeroPoly)
end Screens
end
section
namespace Rows
structure Cores where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int
  i : Int
  j : Int
  k : Int
  l : Int
def rows (p : Int) (z : Cores) : List (Int × Int) :=
  [(20*p-50+5*z.a, 30*p-140+25*z.a),
   (38*p^2-255*p+602+(12*p-95)*z.a+3*z.d-6*z.e,
    161*p^2-1740*p+4940+(126*p-961)*z.a+27*z.d-66*z.e),
   (56*p^3-658*p^2+3808*p-8526+(14*p^2-294*p+1603)*z.a
     -14*z.b+56*z.c-49*z.d+91*z.e-28*z.f-7*z.g+14*z.h-14*z.i+14*z.j+49*z.k+7*z.l,
    406*p^3-7924*p^2+57414*p-144536+(294*p^2-6020*p+31738)*z.a
     -238*z.b+1120*z.c-903*z.d+1967*z.e-532*z.f-147*z.g+294*z.h-252*z.i
     +294*z.j+1029*z.k+140*z.l)]
end Rows
end
section
namespace Tally
variable {R : Type}
noncomputable def size (l : List R) (P : R → Prop) : Int :=
  (l.filter (fun x => decide (P x))).length
end Tally
end
section
open Sieve Assignments Polys Bans Atlas Strings Schedules
namespace Gate
variable {R : Type} [CommRing R]
def nonzero (x : R) (l : List P) := ∃ f ∈ l, atX x f≠0
def permits (x : R) (g : Groups) := ∀ row ∈ g, nonzero x row
def vanishing (x : R) (l : List P) := ∀ f ∈ l, atX x f=0
def test (x : R) (s : Bans.System) := vanishing x s.1 ∧ permits x s.2
noncomputable def contribution (l : List R) (b : Bool) (s : Bans.System) :=
  if b then Tally.size l (fun x => test x s) else Assignments.ind (test (0:R) s)
noncomputable def evaluate (l : List R) (b : Bool) (q : List Entry) :=
  total q (fun r => contribution l b r.2)
def varying (d : Spec) := decide (slots (guide d)≠0)
end Gate
end
section
open Atlas
namespace Ledger
noncomputable def values {K : Type} [CommRing K] (l : List K) : Rows.Cores :=
  ⟨Gate.evaluate l false rowA,
   Gate.evaluate l true rowB,
   Gate.evaluate l false rowC,
   Gate.evaluate l true rowD,
   Gate.evaluate l false rowE,
   Gate.evaluate l true rowF,
   Gate.evaluate l true rowG,
   Gate.evaluate l false rowH,
   Gate.evaluate l true rowI,
   Gate.evaluate l true rowJ,
   Gate.evaluate l false rowK,
   Gate.evaluate l false rowL⟩
end Ledger
end
section
namespace ProductCuts
scoped instance productRing {A B : Type} [CommRing A] [CommRing B] : CommRing (A × B) where
  add a b := (a.1+b.1,a.2+b.2)
  mul a b := (a.1*b.1,a.2*b.2)
  natCast := ⟨fun n => (@NatCast.natCast _ Semiring.natCast n,@NatCast.natCast _ Semiring.natCast n)⟩
  ofNat n := ⟨(OfNat.ofNat n,OfNat.ofNat n)⟩
  nsmul := ⟨fun n a => (n • a.1,n • a.2)⟩
  npow := ⟨fun a n => (a.1^n,a.2^n)⟩
  neg a := (-a.1,-a.2)
  sub a b := (a.1-b.1,a.2-b.2)
  intCast := ⟨fun z => (@IntCast.intCast _ Ring.intCast z,@IntCast.intCast _ Ring.intCast z)⟩
  zsmul := ⟨fun i a => (i • a.1,i • a.2)⟩
  add_zero a := Prod.ext (Semiring.add_zero (α:=A) a.1) (Semiring.add_zero (α:=B) a.2)
  add_comm a b := Prod.ext (Semiring.add_comm (α:=A) a.1 b.1) (Semiring.add_comm (α:=B) a.2 b.2)
  add_assoc a b c := Prod.ext (Semiring.add_assoc (α:=A) a.1 b.1 c.1) (Semiring.add_assoc (α:=B) a.2 b.2 c.2)
  mul_assoc a b c := Prod.ext (Semiring.mul_assoc (α:=A) a.1 b.1 c.1) (Semiring.mul_assoc (α:=B) a.2 b.2 c.2)
  mul_one a := Prod.ext (Semiring.mul_one (α:=A) a.1) (Semiring.mul_one (α:=B) a.2)
  left_distrib a b c := Prod.ext (Semiring.left_distrib (α:=A) a.1 b.1 c.1) (Semiring.left_distrib (α:=B) a.2 b.2 c.2)
  zero_mul a := Prod.ext (Semiring.zero_mul (α:=A) a.1) (Semiring.zero_mul (α:=B) a.2)
  one_mul a := Prod.ext (Semiring.one_mul a.1) (Semiring.one_mul a.2)
  mul_zero a := Prod.ext (Semiring.mul_zero a.1) (Semiring.mul_zero a.2)
  right_distrib a b c := Prod.ext (Semiring.right_distrib a.1 b.1 c.1) (Semiring.right_distrib a.2 b.2 c.2)
  pow_zero a := Prod.ext (Semiring.pow_zero (α:=A) a.1) (Semiring.pow_zero (α:=B) a.2)
  pow_succ a n := Prod.ext (Semiring.pow_succ (α:=A) a.1 n) (Semiring.pow_succ (α:=B) a.2 n)
  ofNat_succ n := Prod.ext (Semiring.ofNat_succ (α:=A) n) (Semiring.ofNat_succ (α:=B) n)
  ofNat_eq_natCast n := Prod.ext (Semiring.ofNat_eq_natCast (α:=A) n) (Semiring.ofNat_eq_natCast (α:=B) n)
  nsmul_eq_natCast_mul n a := Prod.ext (Semiring.nsmul_eq_natCast_mul (α:=A) n a.1) (Semiring.nsmul_eq_natCast_mul (α:=B) n a.2)
  neg_add_cancel a := Prod.ext (Ring.neg_add_cancel (α:=A) a.1) (Ring.neg_add_cancel (α:=B) a.2)
  sub_eq_add_neg a b := Prod.ext (Ring.sub_eq_add_neg (α:=A) a.1 b.1) (Ring.sub_eq_add_neg (α:=B) a.2 b.2)
  neg_zsmul i a := Prod.ext (Ring.neg_zsmul (α:=A) i a.1) (Ring.neg_zsmul (α:=B) i a.2)
  zsmul_natCast_eq_nsmul n a := Prod.ext (Ring.zsmul_natCast_eq_nsmul (α:=A) n a.1) (Ring.zsmul_natCast_eq_nsmul (α:=B) n a.2)
  intCast_ofNat n := Prod.ext (Ring.intCast_ofNat (α:=A) n) (Ring.intCast_ofNat (α:=B) n)
  intCast_neg i := Prod.ext (Ring.intCast_neg (α:=A) i) (Ring.intCast_neg (α:=B) i)
  mul_comm a b := Prod.ext (CommSemiring.mul_comm (α:=A) a.1 b.1) (CommSemiring.mul_comm (α:=B) a.2 b.2)
end ProductCuts
end
section
open Cuts ProductCuts
namespace FieldWords
variable {R : Type} [CommRing R]
def words (l : List R) : Nat → List (List R)
  | 0 => [[]]
  | n+1 => (Strata.cart l (words l n)).map (fun a => a.1::a.2)
def alphabet (l : List R) := Strata.cart (List.finRange 2) l
noncomputable def sol (l : List R) (n : Nat) :=
  (words l n).filter (fun w => decide (solution w))
noncomputable def rr (w : List R) : Bool := decide (reducible w)
noncomputable def oc (w : List (Fin 2 × R)) : Bool :=
  Strata.rr w.unzip.1 && rr w.unzip.2 && !rr w
end FieldWords
end
namespace Farey
end Farey
namespace GraphMass
end GraphMass
namespace Bases
end Bases
namespace Delete
end Delete
namespace Integrate
end Integrate
namespace SevenData
end SevenData
namespace FourCheck
end FourCheck
namespace Batches
end Batches
namespace FieldWeights
end FieldWeights
section
-- FieldPin
open Lean.Grind Cuts Strata Sieve Labelled Farey Assignments Integrate Delete GraphMass
open Embeddings Computation DistinctIndex FullMaps Bases Pin
open scoped Classical
namespace FieldPin
variable {R : Type} [Field R]
theorem all_maps (l : List R) (full : ∀ x, x ∈ l) (n : Nat) : ∃ L : List (MapV R), Embeddings.index n [] L := by sorry
theorem count_catalogue (l : List R) (full : ∀ x, x ∈ l) {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b) (D : List (MapV R)) (d : catalogue n g a b D) : fixed R n g a b=(D.length:Int) := by sorry
theorem normalized (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b) : 2*value R n g=(l.length:Int)*((l.length:Int)^2-1)*fixed R n g a b := by sorry
end FieldPin
end
section
-- FieldHept
open Lean.Grind Cuts Sieve Labelled Farey Assignments Integrate Delete GraphMass
open Embeddings Computation DistinctIndex FullMaps Pin SevenData FourCheck Batches
open FieldWords ProductCuts FieldWeights
namespace FieldHept
noncomputable def A (R : Type) [Field R] := fixed R 4 (decode [101,102,103,112,113,123]) 0 1
noncomputable def B (R : Type) [Field R] := fixed R 6 (decode [1,102,103,114,115,123,124,135,145]) 0 2
noncomputable def C (R : Type) [Field R] := fixed R 6 (decode [1,102,104,113,115,124,125,134,135,145]) 0 2
noncomputable def D (R : Type) [Field R] := fixed R 6 (decode [101,102,103,112,114,125,134,135,145]) 0 1
noncomputable def E (R : Type) [Field R] := fixed R 6 (decode [101,102,105,113,115,124,125,134,135,145]) 0 1
noncomputable def F (R : Type) [Field R] := fixed R 7 (decode [101,102,103,112,114,126,135,136,145,146,156]) 0 1
noncomputable def G (R : Type) [Field R] := fixed R 7 (decode [101,102,103,112,116,126,134,135,145,146,156]) 0 1
noncomputable def H (R : Type) [Field R] := fixed R 7 (decode [101,102,103,114,115,124,126,135,136,145,146,156]) 1 4
noncomputable def I (R : Type) [Field R] := fixed R 7 (decode [101,102,103,114,115,124,126,135,136,146,156]) 0 1
noncomputable def J (R : Type) [Field R] := fixed R 7 (decode [101,102,104,112,115,126,134,135,136,145,146,156]) 0 1
noncomputable def K (R : Type) [Field R] := fixed R 7 (decode [101,102,104,113,115,124,126,135,136,145,146,156]) 0 2
noncomputable def L (R : Type) [Field R] := fixed R 7 (decode [101,102,106,113,116,124,126,135,136,145,146,156]) 0 1
variable {R : Type} [Field R]
noncomputable def seven (R : Type) [Field R] (q : Int) (o : Bool) :=
  SevenTable.mainTerm o q +
  (if o then 294*q^2-6020*q+31738 else 14*q^2-294*q+1603) * A R +
  (if o then -238 else -14) * B R +
  (if o then 1120 else 56) * C R +
  (if o then -903 else -49) * D R +
  (if o then 1967 else 91) * E R +
  (if o then -532 else -28) * F R +
  (if o then -147 else -7) * G R +
  (if o then 294 else 14) * H R +
  (if o then -252 else -14) * I R +
  (if o then 294 else 14) * J R +
  (if o then 1029 else 49) * K R +
  (if o then 140 else 7) * L R
theorem rebase (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) (o : Bool) : (l.length:Int)*((l.length:Int)^2-1)*SevenTable.mainTerm o l.length + 2*SevenTable.residual R o l.length = (l.length:Int)*((l.length:Int)^2-1)*seven R l.length o := by sorry
theorem from_words (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (p : Nat) [IsCharP R p] (big : 7≤p) : (((sol l 7).filter rr).length:Int)=seven R l.length false ∧ (((sol (alphabet l) 7).filter oc).length:Int)=seven R l.length true := by sorry
end FieldHept
end
section
-- FieldSchedule
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Computation
open Schedules (Spec guide proper sheet)
open scoped Classical
namespace FieldSchedule
variable {R : Type} [Field R]
noncomputable def check (d : Spec) (x : MapV R) :=
  hit (decide (live d.1 x ∧ Pin.meets d.1 d.2.1 d.2.2.1 d.2.2.2.1 (Pin.initial R) x))
noncomputable def weight (l : List R) (d : Spec) (bits : List Nat) :=
  total (inputs l (guide d)) fun z =>
    run (fun x => x⁻¹) (check d) z (guide d) (beginAt R d.2.2.1) bits
theorem parameters (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : params l (fun x => x⁻¹) := by sorry
theorem certify (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) (d : Spec) (h : proper d) : Pin.fixed R d.1 d.2.1 d.2.2.1 d.2.2.2.1 = total (codes (guide d)) (weight l d) := by sorry
end FieldSchedule
end
section
-- FieldTriples
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Polys
open Triples (T Grid X Y D det line singleStep coeff pairStep initial write)
namespace FieldTriples
variable {R : Type} [Field R]
def represents (z : R) (u : T) (a : V R) :=
  atX z (D u)≠0 ∧ atX z (X u)=a.1*atX z (D u) ∧ atX z (Y u)=a.2*atX z (D u)
def matchesAt (z : R) (u : Grid) (x : MapV R) :=
  ∀ i, represents z (u i) (x i)
theorem origin (a : Nat) (z : R) : matchesAt z (initial a) (beginAt R a) := by sorry
theorem overwrite {z : R} {u : Grid} {x : MapV R} (m : matchesAt z u x) (i : Nat) {w : T} {v : V R} (e : represents z w v) : matchesAt z (write u i w) (writeAt x i v) := by sorry
theorem nozero (x y : R) : x*y=0 ↔ x=0 ∨ y=0 := by sorry
variable {z : R} {u v : T} {a b : V R}
theorem area (r : represents z u a) (s : represents z v b) : atX z (det u v)=cross a b * (atX z (D u)*atX z (D v)) := by sorry
theorem nonzero (r : represents z u a) (s : represents z v b) : atX z (det u v)=0 ↔ cross a b=0 := by sorry
theorem freeStep (r : represents z u a) (s : represents z v b) : represents z (singleStep u v) (free a b z) := by sorry
theorem twoStep (r : represents z u a) (s : represents z v b) (k h : Nat) (e : cross a b≠0) : represents z (pairStep u v k h) (meet (fun x => x⁻¹) a b (atX z (coeff k h))) := by sorry
theorem choice (k h : Nat) (x : R) : atX x (coeff k h) = if k=0 then (0:R) else if h=0 then 1 else -1 := by sorry
end FieldTriples
end
section
-- FieldBans
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Polys
open Triples (T Grid X Y D det line singleStep coeff pairStep initial write)
open FieldTriples
open Bans (Groups System bothSigns block prepend)
namespace FieldBans
variable {R : Type} [Field R]
def avoids (z : R) (b : Groups) :=
  ∀ row ∈ b, ∃ f ∈ row, atX z f ≠ 0
def accepts (z : R) (s : System) :=
  (∀ e ∈ s.1, atX z e=0) ∧ avoids z s.2
variable {z : R} {w v : T} {a b : V R}
theorem pairs (r : represents z w a) (s : represents z v b) : avoids z (bothSigns w v) ↔ ¬ same a b := by sorry
theorem prefixRows (w : T) (l : List Nat) (u : Grid) (s : System) : accepts z (prepend w l u s) ↔ atX z (D w)≠0 ∧ (∀ j ∈ l, avoids z (bothSigns w (u j))) ∧ accepts z s := by sorry
theorem apart (l : List Nat) (i : Nat) (fresh : i ∉ l) (x : MapV R) (a : V R) : separated (l++[i]) (writeAt x i a) ↔ separated l x ∧ (∀ j ∈ l, ¬same a (x j)) := by sorry
theorem appendStep {u : Grid} {x : MapV R} (m : matchesAt z u x) (r : represents z w a) (l : List Nat) (i : Nat) (fresh : i ∉ l) (s : System) : (separated l x ∧ accepts z (prepend w l u s)) ↔ separated (l++[i]) (writeAt x i a) ∧ accepts z s := by sorry
end FieldBans
end
section
-- FieldResidual
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Polys
open Triples (T Grid X Y D det line singleStep coeff pairStep initial write)
open FieldTriples
open Bans (Groups System bothSigns block prepend)
open FieldBans
open Residual (square equation finish suited)
namespace FieldResidual
variable {R : Type} [Field R]
theorem squares (x y : R) (h : y≠0) : (x*y)*(x*y)-y*y=0 ↔ sign x := by sorry
theorem vanishes (e : Clause) (k : e.1≤1) {x : MapV R} {u : Grid} {z : R} (r : matchesAt z u x) : atX z (equation u e)=0 ↔ if e.1=1 then sign (cross (x e.2.1) (x e.2.2)) else if e.1=0 then cross (x e.2.1) (x e.2.2)=0 else same (x e.2.1) (x e.2.2) := by sorry
theorem allEdges {d : Spec} (h : suited d) {x : MapV R} {u : Grid} {z : R} (r : matchesAt z u x) : accepts z (finish d.2.1 u) ↔ matchTests d.2.1 x := by sorry
theorem alive {d : Spec} (h : suited d) (x : MapV R) (r : matchTests d.2.1 x) : live d.1 x := by sorry
theorem terminal {d : Spec} (h : suited d) (l : List Nat) (within : ∀ i ∈ l, i<d.1) (cover : ∀ i<d.1, i ∈ l) {x : MapV R} {u : Grid} {z : R} (r : matchesAt z u x) (a : Pin.starts (Pin.initial R) d.2.2.1 d.2.2.2.1 x) : FieldSchedule.check d x=ind (separated l x ∧ accepts z (finish d.2.1 u)) := by sorry
end FieldResidual
end
section
-- FieldClear
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Polys
open Triples (T Grid X Y D det line singleStep coeff pairStep initial write)
open FieldTriples
open Bans (Groups System bothSigns block prepend)
open FieldBans
open Residual (square equation finish suited)
open FieldResidual
open Clear (failed next expand system)
namespace FieldClear
variable {R : Type} [Field R]
theorem stalled (z : R) (l : List Nat) (x : MapV R) : ind (separated l x ∧ accepts z failed)=0 := by sorry
theorem lost {z : R} (l : List Nat) (x : MapV R) (u : Grid) (w : T) (s : Bans.System) (e : atX z (D w)=0) : ind (separated l x ∧ accepts z (prepend w l u s))=0 := by sorry
theorem more (d : Spec) (l : List Nat) (i : Nat) (fresh : i ∉ l) (ma : d.2.2.1 ∈ l) (mb : d.2.2.2.1 ∈ l) (x : MapV R) (c : Pin.starts (Pin.initial R) d.2.2.1 d.2.2.2.1 x) (v : V R) : Pin.starts (Pin.initial R) d.2.2.1 d.2.2.2.1 (writeAt x i v) := by sorry
theorem translate (d : Spec) (e : suited d) (z : R) (tail l : List Nat) (ok : checked d.1 d.2.1 l tail) (within : ∀ j ∈ l, j<d.1) (ma : d.2.2.1 ∈ l) (mb : d.2.2.2.1 ∈ l) (u : Grid) (x : MapV R) (m : matchesAt z u x) (c : Pin.starts (Pin.initial R) d.2.2.1 d.2.2.2.1 x) (bits : List Nat) : Strings.run (fun x => x⁻¹) (FieldSchedule.check d) z (plan d.2.1 l tail) x bits = ind (separated l x ∧ accepts z (expand d.2.1 l (plan d.2.1 l tail) u bits)) := by sorry
theorem distinctBase (a b : Nat) (e : a≠b) : separated [a,b] (beginAt R a) := by sorry
theorem pointwise (d : Spec) (hd : d ∈ sheet) (bits : List Nat) (z : R) : Strings.run (fun x => x⁻¹) (FieldSchedule.check d) z (guide d) (beginAt R d.2.2.1) bits = ind (accepts z (system d bits)) := by sorry
end FieldClear
end
section
-- FieldBranch
open Lean.Grind Sieve Labelled Polys Atlas Schedules Strings Screens
open FieldBans FieldSchedule FieldClear
open Gate (contribution varying evaluate)
namespace FieldBranch
variable {R : Type} [Field R]
noncomputable def roots (l : List R) (d : Spec) (s : Bans.System) :=
  total (inputs l (guide d)) (fun z => Assignments.ind (accepts z s))
theorem weight_eq (l : List R) (d : Spec) (hd : d ∈ sheet) (bits : List Nat) : FieldSchedule.weight l d bits = roots l d (Clear.system d bits) := by sorry
theorem necessary (z : R) (s : Bans.System) (h : accepts z s) : possible s=true := by sorry
theorem rejected (l : List R) (d : Spec) (hd : d ∈ sheet) (bits : List Nat) (h : ¬ possible (Clear.system d bits)) : FieldSchedule.weight l d bits=0 := by sorry
theorem root (l : List R) (d : Spec) (s : Bans.System) : roots l d s=contribution l (varying d) s := by sorry
theorem single (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0) (d : Spec) (l : List Entry) (m : (d,l) ∈ sheet.zip book) : Pin.fixed R d.1 d.2.1 d.2.2.1 d.2.2.2.1 = Gate.evaluate L (varying d) l := by sorry
end FieldBranch
end
section
-- FieldTwelve
open Lean.Grind Sieve Labelled Polys Atlas Schedules Strings Clear Gate FieldHept
namespace FieldTwelve
variable {R : Type} [Field R]
noncomputable def graphs (R : Type) [Field R] : Rows.Cores :=
  ⟨A R,B R,C R,D R,E R,F R,G R,H R,I R,J R,K R,L R⟩
def last (p : Int) (c : Rows.Cores) := (Rows.rows p c)[2]?.getD (0,0)
theorem fixedA (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : A R=Gate.evaluate l false rowA := by sorry
theorem fixedB (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : B R=Gate.evaluate l true rowB := by sorry
theorem fixedC (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : C R=Gate.evaluate l false rowC := by sorry
theorem fixedD (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : D R=Gate.evaluate l true rowD := by sorry
theorem fixedE (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : E R=Gate.evaluate l false rowE := by sorry
theorem fixedF (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : F R=Gate.evaluate l true rowF := by sorry
theorem fixedG (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : G R=Gate.evaluate l true rowG := by sorry
theorem fixedH (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : H R=Gate.evaluate l false rowH := by sorry
theorem fixedI (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : I R=Gate.evaluate l true rowI := by sorry
theorem fixedJ (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : J R=Gate.evaluate l true rowJ := by sorry
theorem fixedK (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : K R=Gate.evaluate l false rowK := by sorry
theorem fixedL (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : L R=Gate.evaluate l false rowL := by sorry
theorem twelve (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) : graphs R=Ledger.values l := by sorry
theorem row (R : Type) [Field R] (p : Int) : (seven R p false,seven R p true) = last p (graphs R) := by sorry
end FieldTwelve
end
section
-- FieldSeven
open Lean.Grind FieldWords FieldTwelve ProductCuts
open scoped Classical
namespace FieldSeven
variable {R : Type} [Field R]
noncomputable def red (R : Type) [Field R] (q p : Nat) : Int :=
  56*(q:Int)^3-658*(q:Int)^2+3808*q-8876
    -56*Roots.chi (-1:R)-28*Roots.chi (2:R)-98*Roots.chi (-7:R)
    -56*(Roots.chi (5:R)+Roots.chi (-3:R))+98*(if p=7 then 1 else 0)
noncomputable def obstructed (R : Type) [Field R] (q p : Nat) : Int :=
  406*(q:Int)^3-7924*(q:Int)^2+57414*q-151102
    -980*Roots.chi (-1:R)-476*Roots.chi (2:R)-1806*Roots.chi (-7:R)
    -1064*(Roots.chi (5:R)+Roots.chi (-3:R))+2058*(if p=7 then 1 else 0)
theorem original (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (p : Nat) [IsCharP R p] (big : 7≤p) : (((sol l 7).filter rr).length:Int)=red R l.length p ∧ (((sol (alphabet l) 7).filter oc).length:Int)=obstructed R l.length p := by sorry
end FieldSeven
end
section
-- FieldTests
open Lean.Grind Polys Atlas Gate
open scoped Classical
namespace FieldTests
variable {R : Type} [Field R]
theorem quadratic (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) (a b c : R) (nz : a≠0) : ((l.filter (fun x => decide (a*x*x+b*x+c=0))).length:Int) = 1+Roots.chi (b*b-4*a*c) := by sorry
theorem constant (p : Nat) [NeZero p] [IsCharP R p] (f : P) : atX (0:R) f=0 ↔ atX (0:Fin p) f=0 := by sorry
theorem fixed (p : Nat) [NeZero p] [IsCharP R p] (s : Bans.System) : Gate.test (0:R) s ↔ Gate.test (0:Fin p) s := by sorry
theorem strings : rowK.map Prod.fst=[[0,0,1,0,0],[1,1,0,0,1]] := by sorry
theorem two_pass (x y : Bans.System) (d : Prop) [Decidable d] (h : Assignments.ind (Gate.test (0:R) x)+Assignments.ind (Gate.test (0:R) y) = 2*(if d then 1 else 0)) : (Gate.test (0:R) x ↔ d) ∧ (Gate.test (0:R) y ↔ d) := by sorry
theorem fixedK (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (p : Nat) [NeZero p] [IsCharP R p] (big : 7≤p) : ∀ r ∈ rowK, (Gate.test (0:R) r.2 ↔ Gate.test (0:Fin p) r.2) ∧ (Gate.test (0:R) r.2 ↔ p=7) := by sorry
end FieldTests
end
section
-- Corollary
open Lean.Grind FieldWords ProductCuts
open scoped Classical
namespace Corollary
variable {R : Type} [Field R]
theorem original (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (p : Nat) [IsCharP R p] (big : 7≤p) : (((sol l 5).filter rr).length:Int)=20*(l.length:Int)-50 ∧ (((sol (alphabet l) 5).filter oc).length:Int)=30*(l.length:Int)-140 ∧ (((sol l 6).filter rr).length:Int) = 38*(l.length:Int)^2-255*l.length+608+6*Roots.chi (-7:R) ∧ (((sol (alphabet l) 6).filter oc).length:Int) = 161*(l.length:Int)^2-1740*l.length+4994+54*Roots.chi (-7:R) ∧ (((sol l 7).filter rr).length:Int) = 56*(l.length:Int)^3-658*(l.length:Int)^2+3808*l.length-8876 -56*Roots.chi (-1:R)-28*Roots.chi (2:R)-98*Roots.chi (-7:R) -56*(Roots.chi (5:R)+Roots.chi (-3:R))+98*(if p=7 then 1 else 0) ∧ (((sol (alphabet l) 7).filter oc).length:Int) = 406*(l.length:Int)^3-7924*(l.length:Int)^2+57414*l.length-151102 -980*Roots.chi (-1:R)-476*Roots.chi (2:R)-1806*Roots.chi (-7:R) -1064*(Roots.chi (5:R)+Roots.chi (-3:R))+2058*(if p=7 then 1 else 0) := by sorry
end Corollary
end
