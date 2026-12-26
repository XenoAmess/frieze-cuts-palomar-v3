module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
section
open scoped Classical
namespace Cuts
variable {R : Type} [Lean.Grind.CommRing R]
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
open scoped Fin.IntCast
def red (m : Nat) [@NeZero Nat (Zero.ofOfNat0 (α:=Nat)) m] (w : List Int) := w.map (fun x => (IntCast.intCast x : Fin m))
end Cuts
end
section
open scoped Classical
namespace Sieve
variable {α D : Type}
def total (l : List α) (f : α → Int) := @List.sum Int Int.instAdd (Zero.ofOfNat0 (α:=Int)) (l.map f)
def hit (b : Bool) : Int := if b then 1 else 0
def obstruct (d : List D) (a b : D → Bool) :=
  hit (d.any b && !(d.any fun x => a x && b x))
end Sieve
end
section
open scoped Classical
open Sieve
namespace Mixing
variable {X : Type}
def walks (N : X → List X) (e : X → X → Bool) (y : X) : Nat → X → Int
  | 0 => fun x => hit (e x y)
  | k+1 => fun x => total (N x) (walks N e y k)
end Mixing
end
section
open scoped Classical
open Cuts
namespace Strata
variable {X Y : Type} {p : Nat} [@NeZero Nat (Zero.ofOfNat0 (α:=Nat)) p]
def cart (l : List X) (r : List Y) :=
  l.flatMap (fun a => r.map (fun b => (a,b)))
def words (m : Nat) : Nat → List (List (Fin m))
  | 0 => [[]]
  | n+1 => (cart (List.finRange m) (words m n)).map (fun a => a.1::a.2)
noncomputable def solutions (m n : Nat) [@NeZero Nat (Zero.ofOfNat0 (α:=Nat)) m] :=
  (words m n).filter (fun w => decide (solution w))
def integral (w : List (Fin p)) : List Int := w.map (fun a => (a.val : Int))
def splitWord (p : Nat) [@NeZero Nat (Zero.ofOfNat0 (α:=Nat)) p] (w : List (Fin (2*p))) :=
  (red 2 (integral w),red p (integral w))
noncomputable def rr (w : List (Fin p)) := decide (reducible w)
noncomputable def oc (p : Nat) [@NeZero Nat (Zero.ofOfNat0 (α:=Nat)) p] (w : List (Fin (2*p))) :=
  rr (splitWord p w).1 && rr (splitWord p w).2 && !rr w
end Strata
end
section
open scoped Classical
namespace Frieze
def diagonal (n i j : Nat) : Prop :=
  i + 1 < j ∧ j < n ∧ j + 1 < n + i
end Frieze
end
section
open scoped Classical
namespace Diagonals
def gaps : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => gaps n ++ (List.range (n-1)).map (fun i => (i,n))
def testList (n : Nat) :=
  gaps (n-1) ++ (List.range (n-3)).map (fun i => (i+1,n-1))
end Diagonals
end
section
open scoped Classical
open Cuts
namespace Arcs
variable {R : Type} [Lean.Grind.CommRing R]
def middle (w : List R) (d : Nat × Nat) := (w.drop (d.1+1)).take (d.2-d.1-1)
noncomputable def flag (w : List R) (d : Nat × Nat) := decide (sign (K (middle w d)))
end Arcs
end
section
open scoped Classical
open Cuts Sieve
namespace Totals
variable {R : Type} [Lean.Grind.Field R]
def alphabet (l : List R) : Nat → List (List R)
  | 0 => [[]]
  | n+1 => l.flatMap (fun x => (alphabet l n).map (x :: ·))
noncomputable def count (l : List R) (n : Nat) :=
  total (alphabet l n) (fun w => hit (decide (solution w)))
end Totals
end
section
open scoped Classical
open Cuts Totals
namespace Sample
variable {R : Type} [Lean.Grind.Field R] (l : List R)
noncomputable def population (n : Nat) := (alphabet l n).filter (fun w => decide (solution w))
noncomputable def number (n : Nat) (f : List R → Bool) : Int := ((population l n).filter f).length
end Sample
end
section
open scoped Classical
namespace Span
abbrev D := Nat × Nat
def proper (n : Nat) (e : D) := Frieze.diagonal n e.1 e.2
def family (n : Nat) (S : List D) := S.Nodup ∧ ∀ e ∈ S, proper n e
def d (n i : Nat) : D := if i+3<n then (i,i+3) else (i+3-n,i)
def prev (n i : Nat) := if i=0 then n-1 else i-1
def pick (n : Nat) (S : List D) (i : Nat) := S.contains (d n i)
def entering (n : Nat) (S : List D) (i : Nat) := pick n S i && !pick n S (prev n i)
def r (n : Nat) (S : List D) := ((List.range n).filter (entering n S)).length
def L (n : Nat) (S : List D) := 2*S.length+r n S
end Span
end
section
open scoped Classical
open Span
namespace Windows
def points (n : Nat) (S : List D) :=
  (List.range n).filter (fun i => S.any (fun e => decide (i=e.1 ∨ i=e.2)))
def m (n : Nat) (S : List D) := (points n S).length
end Windows
end
section
open scoped Classical
open Span
namespace Exclude
variable {R : Type} [Lean.Grind.Field R]
noncomputable def avoid (S : List D) (w : List R) := !S.any (Arcs.flag w)
end Exclude
end
section
open scoped Classical
namespace Residues
def prime (p : Nat) := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d=1 ∨ d=p
end Residues
end
section
open scoped Classical
open Strata
namespace BitMass
abbrev W := List (Fin 2)
noncomputable def b (n : Nat) : Int := (solutions 2 n).length
end BitMass
end
section
open scoped Classical
namespace BitPairs
abbrev D := Nat × Nat
def gapsOf (n : Nat) := List.range' 2 (n-3)
end BitPairs
end
section
open scoped Classical
namespace BitRuns
def dia (n i : Nat) := if i+3<n then (i,i+3) else (i+3-n,i)
end BitRuns
end
section
open scoped Classical
open Sieve BitPairs BitMass
namespace BitAverage
noncomputable def convolution (n : Nat) := total (gapsOf n) (fun d => b d*b (n-d))
end BitAverage
end
section
open scoped Classical
open BitMass BitPairs Diagonals BitRuns
namespace BitCost
noncomputable def chosen (n : Nat) (w : W) := (testList n).filter (Arcs.flag w)
def prev (n i : Nat) := if i=0 then n-1 else i-1
def pick (n : Nat) (S : List D) (i : Nat) := S.contains (dia n i)
def entering (n : Nat) (S : List D) (i : Nat) := pick n S i && !pick n S (prev n i)
def r (n : Nat) (S : List D) := ((List.range n).filter (entering n S)).length
noncomputable def cost (n : Nat) (w : W) := 2*(chosen n w).length+r n (chosen n w)
end BitCost
end
section
open scoped Classical
namespace FiniteAvg
variable {X : Type}
noncomputable def avg (J : List X) (f : X → ℝ) := (J.map f).sum/(J.length:ℝ)
end FiniteAvg
end
section
open scoped Classical
open BitMass BitAverage BitCost
namespace MeanValue
noncomputable def α (n : ℕ) := (n:ℝ)*(n-3)
noncomputable def a (n : ℕ) := (n:ℝ)/(b n:ℝ)*(2*(convolution n:ℝ)-(b (n-3):ℝ))
noncomputable def L (n : ℕ) (w : W) := (cost n w:ℝ)
end MeanValue
end
section
open Lean.Grind Sieve Strata BitMass BitCost Diagonals
open scoped Classical
namespace RawMass
variable (p : Nat) [NeZero p] (n : Nat)
noncomputable def T : Int := (solutions p n).length
noncomputable def R : Int := ((solutions p n).filter rr).length
noncomputable def O : Int := ((solutions (2*p) n).filter (oc p)).length
noncomputable def F (S : List Span.D) : Int :=
  ((solutions p n).filter (fun w => !S.any (Arcs.flag w))).length
def usable (K : Type) [Lean.Grind.Field K] := (2:K)≠0
end RawMass
end
section
open scoped Classical
namespace Cuts
variable {R : Type} [Lean.Grind.CommRing R]
def cross (x y : R × R) := x.1*y.2-x.2*y.1
def top (P : Mat R) := (P.a,P.b)
def bot (P : Mat R) := (P.c,P.d)
def flip (z : R × R) := (-z.1,-z.2)
def same (v w : R × R) := v = w ∨ v = flip w
def appendV (P : Mat R) (z : R × R) : Mat R := ⟨z.1,z.2,P.a,P.b⟩
def nextFrame (P : Mat R) (x : R) := mul (step x) P
def walks (P : Mat R) : List (R × R) → Prop
  | [] => True
  | z :: zs => sign (cross (top P) z) ∧ walks (appendV P z) zs
def lastFrame (P : Mat R) : List (R × R) → Mat R
  | [] => P
  | z :: zs => lastFrame (appendV P z) zs
end Cuts
end
section
open scoped Classical
open Cuts
namespace Farey
variable {R : Type} [Lean.Grind.Field R]
structure Frame (R : Type) [Lean.Grind.Field R] where
  x : R × R
  u : R × R
  det : cross x u = 1
noncomputable def edge (v w : Frame R) := decide (sign (cross v.x w.x))
noncomputable instance : BEq (Frame R) := ⟨fun v w => decide (same v.x w.x)⟩
theorem stepDet (v : Frame R) (t : R) : cross (v.u.1+t*v.x.1,v.u.2+t*v.x.2) (Cuts.flip v.x) = 1 := by sorry
def stepV (v : Frame R) (t : R) : Frame R :=
  ⟨(v.u.1+t*v.x.1,v.u.2+t*v.x.2), Cuts.flip v.x, stepDet v t⟩
end Farey
end
section
open scoped Classical
open Cuts Sieve Farey
namespace Delete
variable {R : Type} [Lean.Grind.Field R]
def transversal (X : List (Frame R)) :=
  ∀ v : Frame R, total X (fun w => hit (v == w)) = 1
end Delete
end
section
open scoped Classical
open Farey
namespace Splice
variable {R : Type} [Lean.Grind.Field R]
def run (x : Frame R) : List R → Frame R
  | [] => x
  | t::ts => run (stepV x t) ts
end Splice
end
section
open scoped Classical
open Farey Splice
namespace Around
variable {R : Type} [Lean.Grind.Field R]
def visit (x : Frame R) (w : List R) (i : Nat) := run x ((w++w).take i)
end Around
end
section
open scoped Classical
open Cuts
namespace Anchors
variable {R : Type} [Lean.Grind.CommRing R]
def shift (w : List R) := w.drop 1 ++ w.take 1
def path (P : Mat R) : List R → List (R × R)
  | [] => []
  | x::t => top (nextFrame P x)::path (nextFrame P x) t
def route (P : Mat R) (w : List R) := path P (shift w)
end Anchors
end
section
open scoped Classical
open Cuts
namespace Binary
abbrev B := Mat (Fin 2)
def I : B := scalar 1
end Binary
end
section
open scoped Classical
open Cuts BitMass
open Binary (B I)
namespace BitColour
abbrev C := Fin 2 × Fin 2
def red : C := (0,1)
def blue : C := (1,0)
def green : C := (1,1)
def col (w : W) (i : Nat) := bot (lastFrame I ((Anchors.route I w).take i))
end BitColour
end
section
open scoped Classical
open Diagonals BitMass
namespace BitSquare
noncomputable def subcuts (k : Nat) (w : W) := (testList k).filter (Arcs.flag w)
end BitSquare
end
section
open scoped Classical
namespace Cuts
variable {R : Type} [Lean.Grind.CommRing R]
def agrees (P Q : Mat R) := same (top P) (top Q) ∧ same (bot P) (bot Q)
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
open scoped Classical
open Sieve
namespace Mixing
variable {X : Type}
structure Laws [BEq X] (N : X → List X) (e d : X → X → Bool) (p : Int) : Prop where
  degree : ∀ x, ((N x).length : Int) = p
  common : ∀ x y, walks N e y 1 x =
    p * hit (x == y) + 2*(1-hit (d x y))
  lines : ∀ x y, total (N x) (fun z => hit (d z y)) = 1-hit (d x y)
  single : ∀ x y, total (N x) (fun z => hit (z == y)) = hit (e x y)
end Mixing
end
section
open scoped Classical
open Cuts Farey
namespace Totals
variable {R : Type} [Lean.Grind.Field R]
def mat (v : Frame R) : Mat R := ⟨v.x.1,v.x.2,-v.u.1,-v.u.2⟩
end Totals
end
section
open scoped Classical
open Cuts Farey
namespace Segment
variable {R : Type} [Lean.Grind.Field R]
noncomputable def gate (ret : Bool) (x z : Frame R) :=
  if ret then z==x else edge x z
end Segment
end
section
open scoped Classical
open Farey Around Segment
namespace Orbit
variable {R : Type} [Lean.Grind.Field R]
def vertex (x : Frame R) (w : List R) (i : Nat) := visit x w (i%w.length)
noncomputable def link (x : Frame R) (r : Bool) (u v : Nat) (w : List R) :=
  gate r (vertex x w u) (vertex x w v)
end Orbit
end
section
open scoped Classical
open Farey Around
namespace Sample
variable {R : Type} [Lean.Grind.Field R]
noncomputable def E (x : Frame R) (i a : Nat) (w : List R) : Bool :=
  edge (visit x w i) (visit x w (i+a))
noncomputable def Y (x : Frame R) (i : Nat) (w : List R) : Bool :=
  visit x w (i+2)==visit x w i
end Sample
end
section
open scoped Classical
open BitAverage BitMass
namespace BitCost
noncomputable def lead (n : Nat) := 2*(n:Int)*(2*convolution n-b (n-3))
end BitCost
end
section
-- CheckInputs
namespace CheckInputs
def binaryRows : List (Nat × Int × Int × Int) := [
    (7, 21, 385, 406),
    (8, 43, 1104, 1232),
    (9, 85, 2997, 3186),
    (10, 171, 7800, 8340),
    (11, 341, 19657, 20702),
    (12, 683, 48360, 50808),
    (13, 1365, 116597, 121706),
    (14, 2731, 276640, 287868),
    (15, 5461, 647385, 671190),
    (16, 10923, 1497632, 1548704),
    (17, 21845, 3430005, 3538210)]
def oddRows : List (Nat × Nat × Int × List Int × Int) := [
    (3, 7, 182, [122, 140, 140, 122], 60),
    (3, 8, 547, [364, 427, 400, 427, 364], 183),
    (3, 9, 1640, [1094, 1274, 1220, 1220, 1274, 1094], 546),
    (3, 10, 4921, [3280, 3829, 3640, 3721, 3640, 3829, 3280], 1641),
    (3, 11, 14762, [9842, 11480, 10940, 11102, 11102, 10940, 11480, 9842], 4920),
    (3, 12, 44287, [29524, 34447, 32800, 33367, 33124, 33367, 32800, 34447, 29524], 14763),
    (5, 7, 1302, [546, 676, 676, 546], 260),
    (5, 8, 6573, [2604, 3549, 2704, 3549, 2604], 1365),
    (5, 9, 32552, [13146, 16926, 14196, 14196, 16926, 13146], 6510),
    (5, 10, 163073, [65104, 85449, 67704, 74529, 67704, 85449, 65104], 32865),
    (7, 7, 4902, [1466, 1900, 1900, 1466], 700),
    (7, 8, 34543, [9804, 13927, 10000, 13927, 9804], 5131),
    (7, 9, 240200, [69086, 93138, 73300, 73300, 93138, 69086], 34314),
    (11, 7, 29526, [5562, 7564, 7564, 5562], 2684),
    (11, 8, 325851, [59052, 86211, 59536, 86211, 59052], 30591),
    (13, 7, 57462, [9122, 12580, 12580, 9122], 4420)]
end CheckInputs
end
section
-- ListedColours
open Cuts Sieve Strata BitMass BitColour BitCost Diagonals
open Binary (I B)
open scoped Classical
namespace ListedColours
def proper : C → List C → Prop
  | _, [] => True
  | c, d::ds => c≠(0,0) ∧ d≠(0,0) ∧ c≠d ∧ proper d ds
def anchored (n : Nat) (z : List C) :=
  z.length=n ∧ proper blue z ∧ bot (lastFrame I z)=BitColour.red ∧ top (lastFrame I z)=blue
noncomputable def enumeration (n : Nat) := (solutions 2 n).map (Anchors.route I)
def mask (n : Nat) (z : List C) :=
  (testList n).filter (fun d =>
    decide (bot (lastFrame I (z.take d.1)) ≠ bot (lastFrame I (z.take d.2))))
def weight (n : Nat) (z : List C) : Int := ((2*(mask n z).length+r n (mask n z):Nat):Int)
theorem edges (P : B) (z : List C) : walks P z ↔ proper (top P) z := by sorry
theorem signed (c d : C) : same c d ↔ c=d := by sorry
theorem unique (z t : List C) : Cuts.equiv z t ↔ z=t := by sorry
theorem all (n : Nat) : (enumeration n).Nodup ∧
    ∀ z, z∈enumeration n ↔ anchored n z := by sorry
theorem weights (n : Nat) :
    total (enumeration n) (weight n)=total (solutions 2 n) (fun w => (cost n w:Int)) := by sorry
end ListedColours
end
section
-- BinaryRows
open Sieve Strata BitMass BitPairs BitAverage BitCost ListedColours CheckInputs
namespace BinaryRows
def term (k : Nat) : Int := ((2:Int)^k+2*(-1)^k)/6
def productSum (n : Nat) := total (gapsOf n) (fun d => term d*term (n-d))
def verify (x : Nat × Int × Int × Int) : Bool :=
  let (n,c,w,L) := x
  let t := (n:Int)*(2*productSum n-term (n-3))
  decide (7≤n ∧ term n=c ∧ c*((n:Int)*((n-3:Nat):Int))-t=w ∧ 2*t=L)
theorem count (k : Nat) (hk : 1≤k) : b k=term k := by sorry
theorem sums (n : Nat) : convolution n=productSum n := by sorry
theorem values : binaryRows.map Prod.fst=List.range' 7 11 ∧ binaryRows.all verify=true := by sorry
theorem real_lead (n : Nat) (hn : 7≤n) :
    2*(b n:ℝ)*MeanValue.a n=(lead n:ℝ) := by sorry
theorem original (n : Nat) (c w L : Int) (m : (n,c,w,L)∈binaryRows) :
    (enumeration n).Nodup ∧ (∀ z, z∈enumeration n ↔ anchored n z) ∧
    ((enumeration n).length:Int)=c ∧ total (enumeration n) (weight n)=w ∧
    lead n=L ∧ 2*(b n:ℝ)*MeanValue.a n=(L:ℝ) := by sorry
theorem octagon : 2*(b 8:ℝ)*MeanValue.a 8=1232 := by sorry
end BinaryRows
end
section
-- WalkTotals
open Cuts Sieve Farey Mixing
open scoped Classical
namespace WalkTotals
def state (p : Int) : Nat → Int × Int × Int × Int
  | 0 => (0,1,0,0)
  | k+1 =>
    let (a,b,c,r) := state p k
    (b*p,a,-(2*b+c),2*b+c+r*p)
def evalT (p n : Nat) : Int :=
  let (_,b,_,r) := state p (n-2)
  b+r
theorem evaluate {X : Type} [BEq X] {N : X → List X} {e d : X → X → Bool} {p : Int}
    (h : Laws N e d p) (k : Nat) :
    let (a,b,c,r) := state p k
    ∀ x y, Mixing.walks N e y k x = a*hit (x==y)+b*hit (e x y)+c*hit (d x y)+r := by sorry
theorem count {K : Type} [Lean.Grind.Field K] (l : List K) (nd : l.Nodup)
    (full : ∀ t, t∈l) (odd : (2:K)≠0) (n : Nat) (hn : 2≤n) :
    Totals.count l n=evalT l.length n := by sorry
end WalkTotals
end
section
-- OddRows
open CheckInputs WalkTotals Farey Sample Strata
open scoped Classical
namespace OddRows
def expected := [(3,12),(5,10),(7,9),(11,8),(13,7)].flatMap
  (fun b : Nat × Nat => (List.range' 7 (b.2-6)).map (fun n => (b.1,n)))
def primeTest (p : Nat) := (List.range (p+1)).all (fun d => decide (d∣p → d=1 ∨ d=p))
def cuts (p n : Nat) :=
  (List.range' 2 (n-3)).map (fun d => evalT p (d+1)*evalT p (n-d+1))
def verify (x : Nat × Nat × Int × List Int × Int) : Bool :=
  let (p,n,t,v,r) := x
  decide (3≤p ∧ p%2=1 ∧ primeTest p=true ∧ 7≤n ∧ evalT p n=t ∧
    cuts p n=v ∧ (p:Int)*evalT p (n-2)=r)
theorem values : oddRows.map (fun a => (a.1,a.2.1))=expected ∧ oddRows.length=16 ∧
    oddRows.all verify=true := by sorry
theorem prime (p : Nat) (h : 3≤p) (t : primeTest p=true) : Residues.prime p := by sorry
theorem position (p n d : Nat) (hd : 2≤d) (h : d≤n-2) :
    (cuts p n)[d-2]?=some (evalT p (d+1)*evalT p (n-d+1)) := by sorry
theorem original (p n : Nat) (t : Int) (v : List Int) (r : Int) (m : (p,n,t,v,r)∈oddRows) :
    Residues.prime p ∧ p%2=1 ∧ 7≤n ∧ v.length=n-3 ∧
    ∃ _nz : NeZero p, ∃ _inst : Lean.Grind.Field (Fin p),
      RawMass.usable (Fin p) ∧ RawMass.T p n=t ∧
      population (List.finRange p) n=solutions p n ∧ (population (List.finRange p) n).Nodup ∧
      ∀ x : Frame (Fin p), ∀ i, i<n →
        (number (List.finRange p) n (Y x i)=r ∧ r=(p:Int)*RawMass.T p (n-2)) ∧
        (∀ j, Frieze.diagonal n i j → number (List.finRange p) n (E x i (j-i))=
          number (List.finRange p) n (fun w => Arcs.flag w (i,j))) ∧
        ∀ d, 2≤d → d≤n-2 →
          v[d-2]?=some (number (List.finRange p) n (E x i d)) ∧
          number (List.finRange p) n (E x i d)=RawMass.T p (d+1)*RawMass.T p (n-d+1) := by sorry
end OddRows
end
section
-- SectionSix
open Sieve Strata Farey Sample CheckInputs ListedColours
open scoped Classical
namespace SectionSix
theorem walk_list {K : Type} [Lean.Grind.Field K] (l : List K)
    (nd : l.Nodup) (full : ∀ t, t∈l) (x : Frame K) (n : Nat) :
    (∀ w∈population l n, ∃ z, Cuts.follows (Totals.mat x) w z ∧ Cuts.closed (Totals.mat x) z ∧
      z.length=n ∧ ∀ t, Cuts.follows (Totals.mat x) w t ↔ Cuts.equiv z t) ∧
    (∀ z, Cuts.closed (Totals.mat x) z → z.length=n →
      ∃ w∈population l n, Cuts.follows (Totals.mat x) w z ∧
        (∀ v, Cuts.follows (Totals.mat x) v z → w=v) ∧
        ∀ i (h : i<z.length), Cuts.same (Around.visit x w (i+1)).x z[i]) ∧
    (∀ i, i<n → 7≤n →
      number l n (Y x i)=number l n (Orbit.link x true i (i+2))) := by sorry
theorem original :
    binaryRows.map Prod.fst=List.range' 7 11 ∧
    (∀ n c w L, (n,c,w,L)∈binaryRows →
      (enumeration n).Nodup ∧ (∀ z, z∈enumeration n ↔ anchored n z) ∧
      ((enumeration n).length:Int)=c ∧ total (enumeration n) (weight n)=w ∧
      BitCost.lead n=L ∧ 2*(BitMass.b n:ℝ)*MeanValue.a n=(L:ℝ)) ∧
    2*(BitMass.b 8:ℝ)*MeanValue.a 8=1232 ∧
    oddRows.map (fun a => (a.1,a.2.1))=OddRows.expected ∧ oddRows.length=16 ∧
    ∀ p n t v r, (p,n,t,v,r)∈oddRows →
      Residues.prime p ∧ p%2=1 ∧ 7≤n ∧ v.length=n-3 ∧
      ∃ _nz : NeZero p, ∃ _inst : Lean.Grind.Field (Fin p),
        RawMass.usable (Fin p) ∧ RawMass.T p n=t ∧
        population (List.finRange p) n=solutions p n ∧ (population (List.finRange p) n).Nodup ∧
        ∀ x : Frame (Fin p), ∀ i, i<n →
          (number (List.finRange p) n (Orbit.link x true i (i+2))=r ∧ r=(p:Int)*RawMass.T p (n-2)) ∧
          ∀ j, Frieze.diagonal n i j →
            let u := number (List.finRange p) n (fun w => Arcs.flag w (i,j))
            v[j-i-2]?=some u ∧ u=RawMass.T p (j-i+1)*RawMass.T p (n-(j-i)+1) := by sorry
end SectionSix
end
