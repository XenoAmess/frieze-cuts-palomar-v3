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
open scoped Fin.IntCast
def red (m : Nat) [NeZero m] (w : List Int) := w.map (fun x => (IntCast.intCast x : Fin m))
end Cuts
end
section
namespace Cuts
variable {R : Type} [CommRing R]
def cross (x y : R × R) := x.1*y.2-x.2*y.1
def top (P : Mat R) := (P.a,P.b)
def bot (P : Mat R) := (P.c,P.d)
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
open Sieve
namespace Mixing
variable {X : Type}
def walks (N : X → List X) (e : X → X → Bool) (y : X) : Nat → X → Int
  | 0 => fun x => hit (e x y)
  | k+1 => fun x => total (N x) (walks N e y k)
end Mixing
end
section
open Cuts
namespace Strata
open scoped Fin.IntCast
variable {X Y : Type}
variable {p : Nat} [NeZero p]
def cart (l : List X) (r : List Y) :=
  l.flatMap (fun a => r.map (fun b => (a,b)))
def words (m : Nat) : Nat → List (List (Fin m))
  | 0 => [[]]
  | n+1 => (cart (List.finRange m) (words m n)).map (fun a => a.1::a.2)
noncomputable def solutions (m n : Nat) [NeZero m] :=
  (words m n).filter (fun w => decide (solution w))
def integral (w : List (Fin p)) : List Int := w.map (fun a => (a.val : Int))
def splitWord (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  (red 2 (integral w),red p (integral w))
noncomputable def rr (w : List (Fin p)) := decide (reducible w)
noncomputable def oc (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  rr (splitWord p w).1 && rr (splitWord p w).2 && !rr w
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
end FullMaps
end
section
open Cuts Embeddings Assignments FullMaps
namespace DistinctIndex
variable {R : Type} [CommRing R]
def uniqueImages (n : Nat) (x : MapV R) :=
  ∀ i<n, ∀ j<n, same (x i) (x j) → i=j
def valid (n : Nat) (g : Tests) (x : MapV R) := matchTests g x ∧ uniqueImages n x
end DistinctIndex
end
section
open Cuts Embeddings Assignments Sieve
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
end Pin
end
section
namespace SevenTable
def mainTerm (o : Bool) (p : Int) :=
  if o then 406*p^3-7924*p^2+57414*p-144536 else 56*p^3-658*p^2+3808*p-8526
end SevenTable
end
section
open Pin Computation
namespace SixTable
noncomputable def A (p : Nat) [NeZero p] := fixed (Fin p) 4 (decode [101,102,103,112,113,123]) 0 1
noncomputable def D (p : Nat) [NeZero p] := fixed (Fin p) 6 (decode [101,102,103,112,114,125,134,135,145]) 0 1
noncomputable def E (p : Nat) [NeZero p] := fixed (Fin p) 6 (decode [101,102,105,113,115,124,125,134,135,145]) 0 1
end SixTable
end
section
open Pin Computation
namespace BothTables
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
end BothTables
end
section
open Assignments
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
end Recipe
end
section
open Assignments Recipe
namespace Strings
variable {R : Type} [CommRing R]
abbrev Op := Nat × Rule
def plan (g : Tests) (l : List Nat) : List Nat → List Op
  | [] => []
  | i::t => (i,nextRule g l i)::plan g (l++[i]) t
def slots : List Op → Nat
  | [] => 0
  | (_,k,_,_)::t => (if k=2 then 1 else 0)+slots t
def inputs (pool : List R) (ops : List Op) := if slots ops=0 then [0] else pool
end Strings
end
section
open Strings Computation Assignments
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
end Schedules
end
section
namespace Polys
variable {R : Type} [CommRing R]
abbrev P := List Int
def attach (a : Int) (u : P) : P :=
  if a=0 ∧ u=[] then [] else a::u
def times (a : Int) : P → P
  | [] => []
  | b::v => attach (a*b) (times a v)
def atX (x : R) : P → R
  | [] => 0
  | a::u => @Int.cast R Ring.intCast a + x * atX x u
end Polys
end
section
open Polys
namespace Bans
variable {p : Nat} [NeZero p]
abbrev Groups := List (List P)
abbrev System := List P × Groups
def avoids (z : Fin p) (b : Groups) :=
  ∀ row ∈ b, ∃ f ∈ row, atX z f ≠ 0
def accepts (z : Fin p) (s : System) :=
  (∀ e ∈ s.1, atX z e=0) ∧ avoids z s.2
end Bans
end
section
open Sieve Assignments Schedules Bans Strings
namespace Clear
noncomputable def roots (p : Nat) [NeZero p] (d : Spec) (s : Bans.System) :=
  total (inputs (List.finRange p) (guide d)) (fun z => ind (accepts z s))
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
-- Gate
open Lean.Grind Sieve Labelled Polys Bans Atlas Schedules Strings Clear
open scoped Classical
namespace Gate
variable {R : Type} [CommRing R]
def nonzero (x : R) (l : List P) := ∃ f ∈ l, atX x f≠0
def permits (x : R) (g : Groups) := ∀ row ∈ g, nonzero x row
def vanishing (x : R) (l : List P) := ∀ f ∈ l, atX x f=0
def test (x : R) (s : Bans.System) := vanishing x s.1 ∧ permits x s.2
theorem dedup (x : R) (l : List P) (g : Groups) : test x (l,g) ↔ test x (l,g.eraseDups) := by sorry
theorem one (x : R) (a : P) : nonzero x [a] ↔ atX x a≠0 := by sorry
theorem two (x : R) (a b : P) : nonzero x [a,b] ↔ atX x a≠0 ∨ atX x b≠0 := by sorry
theorem row (x : R) (g : Groups) (l : List P) : permits x (l::g) ↔ nonzero x l ∧ permits x g := by sorry
theorem endRows (x : R) : permits x [] ↔ True := by sorry
theorem eqn (x : R) (l : List P) (f : P) : vanishing x (f::l) ↔ atX x f=0 ∧ vanishing x l := by sorry
theorem endEq (x : R) : vanishing x [] ↔ True := by sorry
noncomputable def contribution (l : List R) (b : Bool) (s : Bans.System) :=
  if b then Tally.size l (fun x => test x s) else Assignments.ind (test (0:R) s)
noncomputable def evaluate (l : List R) (b : Bool) (q : List Entry) :=
  total q (fun r => contribution l b r.2)
omit [CommRing R] in
theorem tally (l : List R) (f : R → Prop) : total l (fun x => Assignments.ind (f x))=Tally.size l f := by sorry
theorem allRoots (l : List R) (s : Bans.System) : total l (fun x => Assignments.ind (test x s))=contribution l true s := by sorry
theorem constantRoot (l : List R) (s : Bans.System) : total [0] (fun x : R => Assignments.ind (test x s))=contribution l false s := by sorry
def varying (d : Spec) := decide (slots (guide d)≠0)
variable {p : Nat} [NeZero p]
theorem root (d : Spec) (s : Bans.System) : roots p d s=contribution (List.finRange p) (varying d) s := by sorry
theorem sum (d : Spec) (l : List Entry) : total l (fun r => roots p d r.2)=evaluate (List.finRange p) (varying d) l := by sorry
end Gate
end
section
-- Expanded
open Lean.Grind Polys Gate Atlas
namespace Expanded
variable {R : Type} [CommRing R]
theorem term0 (x : R) : atX x [3] = (3 : R) := by sorry
theorem term1 (x : R) : atX x [1] = (1 : R) := by sorry
theorem term2 (x : R) : atX x [2] = (2 : R) := by sorry
theorem term3 (x : R) : atX x [] = (0 : R) := by sorry
theorem term4 (x : R) : atX x [-1] = (-1 : R) := by sorry
theorem term5 (x : R) : atX x [-2] = (-2 : R) := by sorry
theorem term6 (x : R) : atX x [1,2,0,2,-1] = (-x^4 + 2*x^3 + 2*x + 1 : R) := by sorry
theorem term7 (x : R) : atX x [0,1] = (x : R) := by sorry
theorem term8 (x : R) : atX x [1,1] = (x + 1 : R) := by sorry
theorem term9 (x : R) : atX x [-1,1] = (x - 1 : R) := by sorry
theorem term10 (x : R) : atX x [3,-1] = (3 - x : R) := by sorry
theorem term11 (x : R) : atX x [0,2] = (2*x : R) := by sorry
theorem term12 (x : R) : atX x [1,0,1] = (x^2 + 1 : R) := by sorry
theorem term13 (x : R) : atX x [1,2,-1] = (-x^2 + 2*x + 1 : R) := by sorry
theorem term14 (x : R) : atX x [1,-1] = (1 - x : R) := by sorry
theorem term15 (x : R) : atX x [0,-1] = (-x : R) := by sorry
theorem term16 (x : R) : atX x [0,0,1] = (x^2 : R) := by sorry
theorem term17 (x : R) : atX x [0,0,-1] = (-x^2 : R) := by sorry
theorem term18 (x : R) : atX x [-1,3] = (3*x - 1 : R) := by sorry
theorem term19 (x : R) : atX x [0,1,1] = (x^2 + x : R) := by sorry
theorem term20 (x : R) : atX x [-1,-1] = (-x - 1 : R) := by sorry
theorem term21 (x : R) : atX x [0,-1,-1] = (-x^2 - x : R) := by sorry
theorem term22 (x : R) : atX x [1,-2,0,-2,-1] = (-x^4 - 2*x^3 - 2*x + 1 : R) := by sorry
theorem term23 (x : R) : atX x [3,1] = (x + 3 : R) := by sorry
theorem term24 (x : R) : atX x [-1,2,1] = (x^2 + 2*x - 1 : R) := by sorry
theorem term25 (x : R) : atX x [-1,0,-1] = (-x^2 - 1 : R) := by sorry
theorem term26 (x : R) : atX x [1,3] = (3*x + 1 : R) := by sorry
theorem term27 (x : R) : atX x [0,-1,1] = (x^2 - x : R) := by sorry
theorem term28 (x : R) : atX x [0,1,-1] = (-x^2 + x : R) := by sorry
theorem term29 (x : R) : atX x [5] = (5 : R) := by sorry
theorem term30 (x : R) : atX x [-3] = (-3 : R) := by sorry
theorem term31 (x : R) : atX x [-4] = (-4 : R) := by sorry
theorem term32 (x : R) : atX x [4] = (4 : R) := by sorry
theorem term33 (x : R) : atX x [-5] = (-5 : R) := by sorry
theorem term34 (x : R) : atX x [-6] = (-6 : R) := by sorry
theorem term35 (x : R) : atX x [6] = (6 : R) := by sorry
theorem term36 (x : R) : atX x [4,0,-1,2,-1] = (-x^4 + 2*x^3 - x^2 + 4 : R) := by sorry
theorem term37 (x : R) : atX x [2,-1] = (2 - x : R) := by sorry
theorem term38 (x : R) : atX x [2,1] = (x + 2 : R) := by sorry
theorem term39 (x : R) : atX x [0,0,-2] = (-2*x^2 : R) := by sorry
theorem term40 (x : R) : atX x [2,-4] = (2 - 4*x : R) := by sorry
theorem term41 (x : R) : atX x [0,-2] = (-2*x : R) := by sorry
theorem term42 (x : R) : atX x [4,0,-1,-2,-1] = (-x^4 - 2*x^3 - x^2 + 4 : R) := by sorry
theorem term43 (x : R) : atX x [-3,-1] = (-x - 3 : R) := by sorry
theorem term44 (x : R) : atX x [1,-2,-1] = (-x^2 - 2*x + 1 : R) := by sorry
theorem term45 (x : R) : atX x [0,0,2] = (2*x^2 : R) := by sorry
theorem term46 (x : R) : atX x [2,4] = (4*x + 2 : R) := by sorry
theorem term47 (x : R) : atX x [15] = (15 : R) := by sorry
theorem term48 (x : R) : atX x [-1,0,11,-24,21,-8,1] = (x^6 - 8*x^5 + 21*x^4 - 24*x^3 + 11*x^2 - 1 : R) := by sorry
theorem term49 (x : R) : atX x [2,2] = (2*x + 2 : R) := by sorry
theorem term50 (x : R) : atX x [2,-2] = (2 - 2*x : R) := by sorry
theorem term51 (x : R) : atX x [1,0,-1] = (1 - x^2 : R) := by sorry
theorem term52 (x : R) : atX x [1,2,1] = (x^2 + 2*x + 1 : R) := by sorry
theorem term53 (x : R) : atX x [0,-2,-2] = (-2*x^2 - 2*x : R) := by sorry
theorem term54 (x : R) : atX x [1,-6,1] = (x^2 - 6*x + 1 : R) := by sorry
theorem term55 (x : R) : atX x [5,-2,1] = (x^2 - 2*x + 5 : R) := by sorry
theorem term56 (x : R) : atX x [0,3,-1] = (-x^2 + 3*x : R) := by sorry
theorem term57 (x : R) : atX x [2,1,-1] = (-x^2 + x + 2 : R) := by sorry
theorem term58 (x : R) : atX x [4,-2] = (4 - 2*x : R) := by sorry
theorem term59 (x : R) : atX x [1,3,-2] = (-2*x^2 + 3*x + 1 : R) := by sorry
theorem term60 (x : R) : atX x [0,1,-2,1] = (x^3 - 2*x^2 + x : R) := by sorry
theorem term61 (x : R) : atX x [1,-2,1] = (x^2 - 2*x + 1 : R) := by sorry
theorem term62 (x : R) : atX x [2,1,-4,1] = (x^3 - 4*x^2 + x + 2 : R) := by sorry
theorem term63 (x : R) : atX x [5,-6,1] = (x^2 - 6*x + 5 : R) := by sorry
theorem term64 (x : R) : atX x [-2,-3,0,1] = (x^3 - 3*x - 2 : R) := by sorry
theorem term65 (x : R) : atX x [-6,2] = (2*x - 6 : R) := by sorry
theorem term66 (x : R) : atX x [0,-3,-2,1] = (x^3 - 2*x^2 - 3*x : R) := by sorry
theorem term67 (x : R) : atX x [0,-6,2] = (2*x^2 - 6*x : R) := by sorry
theorem term68 (x : R) : atX x [3,-12,19,-16,9,-4,1] = (x^6 - 4*x^5 + 9*x^4 - 16*x^3 + 19*x^2 - 12*x + 3 : R) := by sorry
theorem term69 (x : R) : atX x [-2,1,-1] = (-x^2 + x - 2 : R) := by sorry
theorem term70 (x : R) : atX x [-1,1,-2] = (-2*x^2 + x - 1 : R) := by sorry
theorem term71 (x : R) : atX x [-2,1,0,1] = (x^3 + x - 2 : R) := by sorry
theorem term72 (x : R) : atX x [-3,2,1] = (x^2 + 2*x - 3 : R) := by sorry
theorem term73 (x : R) : atX x [0,1,2,1] = (x^3 + 2*x^2 + x : R) := by sorry
theorem term74 (x : R) : atX x [-2,6] = (6*x - 2 : R) := by sorry
theorem term75 (x : R) : atX x [2,1,0,1] = (x^3 + x + 2 : R) := by sorry
theorem term76 (x : R) : atX x [4,-2,2] = (2*x^2 - 2*x + 4 : R) := by sorry
theorem term77 (x : R) : atX x [3,12,19,16,9,4,1] = (x^6 + 4*x^5 + 9*x^4 + 16*x^3 + 19*x^2 + 12*x + 3 : R) := by sorry
theorem term78 (x : R) : atX x [-2,2] = (2*x - 2 : R) := by sorry
theorem term79 (x : R) : atX x [-1,0,1] = (x^2 - 1 : R) := by sorry
theorem term80 (x : R) : atX x [-1,2,-1] = (-x^2 + 2*x - 1 : R) := by sorry
theorem term81 (x : R) : atX x [5,2,1] = (x^2 + 2*x + 5 : R) := by sorry
theorem term82 (x : R) : atX x [0,-2,2] = (2*x^2 - 2*x : R) := by sorry
theorem term83 (x : R) : atX x [1,6,1] = (x^2 + 6*x + 1 : R) := by sorry
theorem term84 (x : R) : atX x [2,1,1] = (x^2 + x + 2 : R) := by sorry
theorem term85 (x : R) : atX x [1,1,2] = (2*x^2 + x + 1 : R) := by sorry
theorem term86 (x : R) : atX x [-3,-2,1] = (x^2 - 2*x - 3 : R) := by sorry
theorem term87 (x : R) : atX x [-2,-6] = (-6*x - 2 : R) := by sorry
theorem term88 (x : R) : atX x [4,2,2] = (2*x^2 + 2*x + 4 : R) := by sorry
theorem term89 (x : R) : atX x [-1,0,11,24,21,8,1] = (x^6 + 8*x^5 + 21*x^4 + 24*x^3 + 11*x^2 - 1 : R) := by sorry
theorem term90 (x : R) : atX x [-2,1,1] = (x^2 + x - 2 : R) := by sorry
theorem term91 (x : R) : atX x [0,3,1] = (x^2 + 3*x : R) := by sorry
theorem term92 (x : R) : atX x [4,2] = (2*x + 4 : R) := by sorry
theorem term93 (x : R) : atX x [-1,3,2] = (2*x^2 + 3*x - 1 : R) := by sorry
theorem term94 (x : R) : atX x [-2,1,4,1] = (x^3 + 4*x^2 + x - 2 : R) := by sorry
theorem term95 (x : R) : atX x [5,6,1] = (x^2 + 6*x + 5 : R) := by sorry
theorem term96 (x : R) : atX x [2,-3,0,1] = (x^3 - 3*x + 2 : R) := by sorry
theorem term97 (x : R) : atX x [-6,-2] = (-2*x - 6 : R) := by sorry
theorem term98 (x : R) : atX x [0,-3,2,1] = (x^3 + 2*x^2 - 3*x : R) := by sorry
theorem term99 (x : R) : atX x [0,6,2] = (2*x^2 + 6*x : R) := by sorry
theorem term100 (x : R) : atX x [3,-8,-8,32,-16] = (-16*x^4 + 32*x^3 - 8*x^2 - 8*x + 3 : R) := by sorry
theorem term101 (x : R) : atX x [1,-2] = (1 - 2*x : R) := by sorry
theorem term102 (x : R) : atX x [2,-3] = (2 - 3*x : R) := by sorry
theorem term103 (x : R) : atX x [1,-4] = (1 - 4*x : R) := by sorry
theorem term104 (x : R) : atX x [-2,3] = (3*x - 2 : R) := by sorry
theorem term105 (x : R) : atX x [-3,4] = (4*x - 3 : R) := by sorry
theorem term106 (x : R) : atX x [1,0,-2] = (1 - 2*x^2 : R) := by sorry
theorem term107 (x : R) : atX x [1,-2,2] = (2*x^2 - 2*x + 1 : R) := by sorry
theorem term108 (x : R) : atX x [0,3] = (3*x : R) := by sorry
theorem term109 (x : R) : atX x [0,-3] = (-3*x : R) := by sorry
theorem term110 (x : R) : atX x [-1,-4] = (-4*x - 1 : R) := by sorry
theorem term111 (x : R) : atX x [-2,1] = (x - 2 : R) := by sorry
theorem term112 (x : R) : atX x [-5,4] = (4*x - 5 : R) := by sorry
theorem term113 (x : R) : atX x [1,2,-2] = (-2*x^2 + 2*x + 1 : R) := by sorry
theorem term114 (x : R) : atX x [1,0,2] = (2*x^2 + 1 : R) := by sorry
theorem term115 (x : R) : atX x [4,-8] = (4 - 8*x : R) := by sorry
theorem term116 (x : R) : atX x [0,2,-4] = (-4*x^2 + 2*x : R) := by sorry
theorem term117 (x : R) : atX x [0,-2,4] = (4*x^2 - 2*x : R) := by sorry
theorem term118 (x : R) : atX x [-2,4] = (4*x - 2 : R) := by sorry
theorem term119 (x : R) : atX x [3,8,-8,-32,-16] = (-16*x^4 - 32*x^3 - 8*x^2 + 8*x + 3 : R) := by sorry
theorem term120 (x : R) : atX x [-1,-2] = (-2*x - 1 : R) := by sorry
theorem term121 (x : R) : atX x [-2,-3] = (-3*x - 2 : R) := by sorry
theorem term122 (x : R) : atX x [2,3] = (3*x + 2 : R) := by sorry
theorem term123 (x : R) : atX x [-3,-4] = (-4*x - 3 : R) := by sorry
theorem term124 (x : R) : atX x [1,4] = (4*x + 1 : R) := by sorry
theorem term125 (x : R) : atX x [-1,-2,-2] = (-2*x^2 - 2*x - 1 : R) := by sorry
theorem term126 (x : R) : atX x [-1,0,2] = (2*x^2 - 1 : R) := by sorry
theorem term127 (x : R) : atX x [-2,-1] = (-x - 2 : R) := by sorry
theorem term128 (x : R) : atX x [-5,-4] = (-4*x - 5 : R) := by sorry
theorem term129 (x : R) : atX x [-1,4] = (4*x - 1 : R) := by sorry
theorem term130 (x : R) : atX x [-1,0,-2] = (-2*x^2 - 1 : R) := by sorry
theorem term131 (x : R) : atX x [-1,2,2] = (2*x^2 + 2*x - 1 : R) := by sorry
theorem term132 (x : R) : atX x [-4,-8] = (-8*x - 4 : R) := by sorry
theorem term133 (x : R) : atX x [0,-2,-4] = (-4*x^2 - 2*x : R) := by sorry
theorem term134 (x : R) : atX x [-2,-4] = (-4*x - 2 : R) := by sorry
theorem term135 (x : R) : atX x [0,2,4] = (4*x^2 + 2*x : R) := by sorry
theorem term136 (x : R) : atX x [-9] = (-9 : R) := by sorry
theorem term137 (x : R) : atX x [9] = (9 : R) := by sorry
theorem term138 (x : R) : atX x [12] = (12 : R) := by sorry
theorem term139 (x : R) : atX x [8] = (8 : R) := by sorry
theorem term140 (x : R) : atX x [-12] = (-12 : R) := by sorry
theorem term141 (x : R) : atX x [0,0,0,8,-8,4] = (4*x^5 - 8*x^4 + 8*x^3 : R) := by sorry
theorem term142 (x : R) : atX x [0,2,-1] = (-x^2 + 2*x : R) := by sorry
theorem term143 (x : R) : atX x [0,1,-2] = (-2*x^2 + x : R) := by sorry
theorem term144 (x : R) : atX x [0,0,0,1] = (x^3 : R) := by sorry
theorem term145 (x : R) : atX x [0,0,-2,1] = (x^3 - 2*x^2 : R) := by sorry
theorem term146 (x : R) : atX x [0,-4,1] = (x^2 - 4*x : R) := by sorry
theorem term147 (x : R) : atX x [2,-1,1] = (x^2 - x + 2 : R) := by sorry
theorem term148 (x : R) : atX x [-4,2] = (2*x - 4 : R) := by sorry
theorem term149 (x : R) : atX x [0,2,-1,-1] = (-x^3 - x^2 + 2*x : R) := by sorry
theorem term150 (x : R) : atX x [4,0,-1] = (4 - x^2 : R) := by sorry
theorem term151 (x : R) : atX x [0,-2,1,-1] = (-x^3 + x^2 - 2*x : R) := by sorry
theorem term152 (x : R) : atX x [-4,4,-1] = (-x^2 + 4*x - 4 : R) := by sorry
theorem term153 (x : R) : atX x [0,2,-3,2] = (2*x^3 - 3*x^2 + 2*x : R) := by sorry
theorem term154 (x : R) : atX x [4,-6,2] = (2*x^2 - 6*x + 4 : R) := by sorry
theorem term155 (x : R) : atX x [0,-2,3] = (3*x^2 - 2*x : R) := by sorry
theorem term156 (x : R) : atX x [0,2,-2] = (-2*x^2 + 2*x : R) := by sorry
theorem term157 (x : R) : atX x [0,1,0,-1] = (-x^3 + x : R) := by sorry
theorem term158 (x : R) : atX x [0,0,-2,2] = (2*x^3 - 2*x^2 : R) := by sorry
theorem term159 (x : R) : atX x [0,-4,2] = (2*x^2 - 4*x : R) := by sorry
theorem term160 (x : R) : atX x [0,0,0,1,-1] = (-x^4 + x^3 : R) := by sorry
theorem term161 (x : R) : atX x [0,0,3,-1] = (-x^3 + 3*x^2 : R) := by sorry
theorem term162 (x : R) : atX x [0,0,2,-3,1] = (x^4 - 3*x^3 + 2*x^2 : R) := by sorry
theorem term163 (x : R) : atX x [0,4,-3,1] = (x^3 - 3*x^2 + 4*x : R) := by sorry
theorem term164 (x : R) : atX x [0,2,-3,0,1] = (x^4 - 3*x^2 + 2*x : R) := by sorry
theorem term165 (x : R) : atX x [4,0,-3,1] = (x^3 - 3*x^2 + 4 : R) := by sorry
theorem term166 (x : R) : atX x [0,2,-3,2,-1] = (-x^4 + 2*x^3 - 3*x^2 + 2*x : R) := by sorry
theorem term167 (x : R) : atX x [4,-4,3,-1] = (-x^3 + 3*x^2 - 4*x + 4 : R) := by sorry
theorem term168 (x : R) : atX x [0,0,0,-8,-8,-4] = (-4*x^5 - 8*x^4 - 8*x^3 : R) := by sorry
theorem term169 (x : R) : atX x [0,-2,-1] = (-x^2 - 2*x : R) := by sorry
theorem term170 (x : R) : atX x [-2,-2] = (-2*x - 2 : R) := by sorry
theorem term171 (x : R) : atX x [0,-1,-2] = (-2*x^2 - x : R) := by sorry
theorem term172 (x : R) : atX x [0,0,2,1] = (x^3 + 2*x^2 : R) := by sorry
theorem term173 (x : R) : atX x [0,4,1] = (x^2 + 4*x : R) := by sorry
theorem term174 (x : R) : atX x [-2,-1,-1] = (-x^2 - x - 2 : R) := by sorry
theorem term175 (x : R) : atX x [-4,-2] = (-2*x - 4 : R) := by sorry
theorem term176 (x : R) : atX x [0,-2,-1,1] = (x^3 - x^2 - 2*x : R) := by sorry
theorem term177 (x : R) : atX x [-4,0,1] = (x^2 - 4 : R) := by sorry
theorem term178 (x : R) : atX x [0,2,1,1] = (x^3 + x^2 + 2*x : R) := by sorry
theorem term179 (x : R) : atX x [4,4,1] = (x^2 + 4*x + 4 : R) := by sorry
theorem term180 (x : R) : atX x [0,2,3] = (3*x^2 + 2*x : R) := by sorry
theorem term181 (x : R) : atX x [0,-2,-3,-2] = (-2*x^3 - 3*x^2 - 2*x : R) := by sorry
theorem term182 (x : R) : atX x [-4,-6,-2] = (-2*x^2 - 6*x - 4 : R) := by sorry
theorem term183 (x : R) : atX x [0,-1,0,1] = (x^3 - x : R) := by sorry
theorem term184 (x : R) : atX x [0,-1,-2,-1] = (-x^3 - 2*x^2 - x : R) := by sorry
theorem term185 (x : R) : atX x [0,0,2,2] = (2*x^3 + 2*x^2 : R) := by sorry
theorem term186 (x : R) : atX x [0,4,2] = (2*x^2 + 4*x : R) := by sorry
theorem term187 (x : R) : atX x [0,0,-2,-3,-1] = (-x^4 - 3*x^3 - 2*x^2 : R) := by sorry
theorem term188 (x : R) : atX x [0,-4,-3,-1] = (-x^3 - 3*x^2 - 4*x : R) := by sorry
theorem term189 (x : R) : atX x [0,0,0,1,1] = (x^4 + x^3 : R) := by sorry
theorem term190 (x : R) : atX x [0,0,3,1] = (x^3 + 3*x^2 : R) := by sorry
theorem term191 (x : R) : atX x [0,2,3,0,-1] = (-x^4 + 3*x^2 + 2*x : R) := by sorry
theorem term192 (x : R) : atX x [4,0,-3,-1] = (-x^3 - 3*x^2 + 4 : R) := by sorry
theorem term193 (x : R) : atX x [0,2,3,2,1] = (x^4 + 2*x^3 + 3*x^2 + 2*x : R) := by sorry
theorem term194 (x : R) : atX x [4,4,3,1] = (x^3 + 3*x^2 + 4*x + 4 : R) := by sorry
theorem term195 (x : R) : atX x [4,-4,4] = (4*x^2 - 4*x + 4 : R) := by sorry
theorem term196 (x : R) : atX x [0,2,-1,1] = (x^3 - x^2 + 2*x : R) := by sorry
theorem term197 (x : R) : atX x [0,0,-3,1] = (x^3 - 3*x^2 : R) := by sorry
theorem term198 (x : R) : atX x [2,-5,1] = (x^2 - 5*x + 2 : R) := by sorry
theorem term199 (x : R) : atX x [4,4,-4] = (-4*x^2 + 4*x + 4 : R) := by sorry
theorem term200 (x : R) : atX x [0,0,1,1] = (x^3 + x^2 : R) := by sorry
theorem term201 (x : R) : atX x [-2,3,1] = (x^2 + 3*x - 2 : R) := by sorry
theorem term202 (x : R) : atX x [-2,-1,1] = (x^2 - x - 2 : R) := by sorry
theorem term203 (x : R) : atX x [4,-4,-4] = (-4*x^2 - 4*x + 4 : R) := by sorry
theorem term204 (x : R) : atX x [2,-1,-1] = (-x^2 - x + 2 : R) := by sorry
theorem term205 (x : R) : atX x [0,0,1,-1] = (-x^3 + x^2 : R) := by sorry
theorem term206 (x : R) : atX x [2,3,-1] = (-x^2 + 3*x + 2 : R) := by sorry
theorem term207 (x : R) : atX x [4,4,4] = (4*x^2 + 4*x + 4 : R) := by sorry
theorem term208 (x : R) : atX x [0,0,-3,-1] = (-x^3 - 3*x^2 : R) := by sorry
theorem term209 (x : R) : atX x [-2,-5,-1] = (-x^2 - 5*x - 2 : R) := by sorry
theorem term210 (x : R) : atX x [0,-2,-1,-1] = (-x^3 - x^2 - 2*x : R) := by sorry
theorem term211 (x : R) : atX x [7] = (7 : R) := by sorry
theorem term212 (x : R) : atX x [-7] = (-7 : R) := by sorry
theorem term213 (x : R) : atX x [-10] = (-10 : R) := by sorry
theorem term214 (x : R) : atX x [-18] = (-18 : R) := by sorry
theorem term215 (x : R) : atX x [-8] = (-8 : R) := by sorry
theorem term216 (x : R) : atX x [18] = (18 : R) := by sorry
theorem term217 (x : R) : atX x [24] = (24 : R) := by sorry
end Expanded
end
section
-- Ledger
open Lean.Grind Sieve Polys Gate Atlas Expanded
open scoped Classical
namespace Ledger
variable {R : Type} [Field R]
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
theorem closed (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) (three : (3:R)≠0) (five : (5:R)≠0) : values l=⟨0,4+2*Roots.chi (-1:R)+2*Roots.chi (2:R),0,2+2*Roots.chi (-7:R),0, 4+2*Roots.chi (5:R)+2*Roots.chi (-3:R),8,0,2+2*Roots.chi (-1:R),0, 2*(if (7:R)=0 then 1 else 0),0⟩ := by sorry
end Ledger
end
section
-- AtSmall
open Lean.Grind Sieve Labelled Polys Bans Atlas Schedules Strings Clear Gate Ledger
namespace AtSmall
variable {p : Nat} [NeZero p]
def passes (x : Fin p) (s : Bans.System) :=
  s.1.all (fun q => decide (atX x q=0)) &&
    s.2.all (fun g => g.any (fun q => decide (atX x q≠0)))
def term (l : List (Fin p)) (b : Bool) (s : Bans.System) :=
  if b then ((l.filter (fun x => passes x s)).length:Int)
  else hit (passes (0:Fin p) s)
def count (l : List (Fin p)) (b : Bool) (q : List Entry) :=
  total q (fun r => term l b r.2)
def direct (p : Nat) [NeZero p] : Rows.Cores :=
  let f := count (List.finRange p)
  ⟨f false rowA,f true rowB,f false rowC,f true rowD,f false rowE,f true rowF,
    f true rowG,f false rowH,f true rowI,f true rowJ,f false rowK,f false rowL⟩
theorem iffTest (x : Fin p) (s : Bans.System) : passes x s=true ↔ Gate.test x s := by sorry
theorem agree (l : List (Fin p)) (b : Bool) (s : Bans.System) : Gate.contribution l b s=term l b s := by sorry
theorem exactCount (l : List (Fin p)) (b : Bool) (q : List Entry) : Gate.evaluate l b q=count l b q := by sorry
theorem correct (p : Nat) [NeZero p] : Ledger.values (List.finRange p)=direct p := by sorry
theorem three : Rows.rows 3 (direct 3)=[(20,0),(61,3),(182,0)] := by sorry
theorem five : Rows.rows 5 (direct 5)=[(50,10),(265,133),(1302,406)] := by sorry
end AtSmall
end
section
-- JoinSeven
open Lean.Grind Sieve Labelled Polys Bans Atlas Schedules Strings Clear Gate Ledger Strata Residues BothTables
namespace JoinSeven
noncomputable def graphs (p : Nat) [NeZero p] : Rows.Cores :=
  ⟨SixTable.A p,B p,C p,SixTable.D p,SixTable.E p,F p,G p,H p,I p,J p,K p,L p⟩
def last (p : Int) (c : Rows.Cores) := (Rows.rows p c)[2]?.getD (0,0)
variable {p : Nat} [NeZero p]
theorem single (hp : prime p) (odd : p%2=1) (d : Spec) (l : List Entry) (m : (d,l) ∈ sheet.zip book) : Pin.fixed (Fin p) d.1 d.2.1 d.2.2.1 d.2.2.2.1 = Gate.evaluate (List.finRange p) (varying d) l := by sorry
theorem fixedA (hp : prime p) (odd : p%2=1) : SixTable.A p=Gate.evaluate (List.finRange p) false rowA := by sorry
theorem fixedB (hp : prime p) (odd : p%2=1) : B p=Gate.evaluate (List.finRange p) true rowB := by sorry
theorem fixedC (hp : prime p) (odd : p%2=1) : C p=Gate.evaluate (List.finRange p) false rowC := by sorry
theorem fixedD (hp : prime p) (odd : p%2=1) : SixTable.D p=Gate.evaluate (List.finRange p) true rowD := by sorry
theorem fixedE (hp : prime p) (odd : p%2=1) : SixTable.E p=Gate.evaluate (List.finRange p) false rowE := by sorry
theorem fixedF (hp : prime p) (odd : p%2=1) : F p=Gate.evaluate (List.finRange p) true rowF := by sorry
theorem fixedG (hp : prime p) (odd : p%2=1) : G p=Gate.evaluate (List.finRange p) true rowG := by sorry
theorem fixedH (hp : prime p) (odd : p%2=1) : H p=Gate.evaluate (List.finRange p) false rowH := by sorry
theorem fixedI (hp : prime p) (odd : p%2=1) : I p=Gate.evaluate (List.finRange p) true rowI := by sorry
theorem fixedJ (hp : prime p) (odd : p%2=1) : J p=Gate.evaluate (List.finRange p) true rowJ := by sorry
theorem fixedK (hp : prime p) (odd : p%2=1) : K p=Gate.evaluate (List.finRange p) false rowK := by sorry
theorem fixedL (hp : prime p) (odd : p%2=1) : L p=Gate.evaluate (List.finRange p) false rowL := by sorry
theorem twelve (hp : prime p) (odd : p%2=1) : graphs p=Ledger.values (List.finRange p) := by sorry
theorem row (p : Nat) [NeZero p] : (seven p false,seven p true) = last p (graphs p) := by sorry
noncomputable def words (p : Nat) [NeZero p] : Int × Int :=
  (((solutions p 7).filter rr).length,((solutions (2*p) 7).filter (oc p)).length)
theorem all (hp : prime p) (odd : p%2=1) : words p=last p (Ledger.values (List.finRange p)) := by sorry
theorem three : words 3=(182,0) := by sorry
theorem five : words 5=(1302,406) := by sorry
end JoinSeven
end
section
-- SevenWords
open Lean.Grind Strata Residues JoinSeven
open scoped Classical
namespace SevenWords
variable {p : Nat} [NeZero p]
noncomputable def chi (x : Fin p) : Int :=
  if x=0 then 0 else if ∃ y : Fin p, y*y=x then 1 else -1
theorem delta (big : 7≤p) : (7:Fin p)=0 ↔ p=7 := by sorry
noncomputable def red (p : Nat) [NeZero p] : Int :=
  56*(p:Int)^3-658*(p:Int)^2+3808*p-8876
    -56*chi (-1:Fin p)-28*chi (2:Fin p)-98*chi (-7:Fin p)
    -56*(chi (5:Fin p)+chi (-3:Fin p))+98*(if p=7 then 1 else 0)
noncomputable def obstructed (p : Nat) [NeZero p] : Int :=
  406*(p:Int)^3-7924*(p:Int)^2+57414*p-151102
    -980*chi (-1:Fin p)-476*chi (2:Fin p)-1806*chi (-7:Fin p)
    -1064*(chi (5:Fin p)+chi (-3:Fin p))+2058*(if p=7 then 1 else 0)
theorem closed (hp : prime p) (odd : p%2=1) (big : 7≤p) : JoinSeven.words p=(red p,obstructed p) := by sorry
theorem original (hp : prime p) (odd : p%2=1) : (((solutions p 7).filter rr).length:Int) = (if p=3 then 182 else if p=5 then 1302 else red p) ∧ (((solutions (2*p) 7).filter (oc p)).length:Int) = (if p=3 then 0 else if p=5 then 406 else obstructed p) := by sorry
end SevenWords
end
