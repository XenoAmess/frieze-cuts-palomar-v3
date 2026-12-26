module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section
section
open Lean.Grind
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
end Cuts
end
section
open Lean.Grind
open scoped Classical
namespace Sieve
variable {α β D : Type}
def total (l : List α) (f : α → Int) := @List.sum Int Int.instAdd (Zero.ofOfNat0 (α:=Int)) (l.map f)
def hit (b : Bool) : Int := if b then 1 else 0
end Sieve
end
section
open Lean.Grind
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
open Lean.Grind
open scoped Classical
namespace Frieze
def diagonal (n i j : Nat) : Prop :=
  i + 1 < j ∧ j < n ∧ j + 1 < n + i
end Frieze
end
section
open Lean.Grind
open scoped Classical
open Cuts
open scoped Fin.IntCast
namespace Cuts
def red (m : Nat) [NeZero m] (w : List Int) := w.map (fun x => (IntCast.intCast x : Fin m))
end Cuts
namespace Strata
variable {X Y : Type}
def cart (l : List X) (r : List Y) :=
  l.flatMap (fun a => r.map (fun b => (a,b)))
def words (m : Nat) : Nat → List (List (Fin m))
  | 0 => [[]]
  | n+1 => (cart (List.finRange m) (words m n)).map (fun a => a.1::a.2)
noncomputable def solutions (m n : Nat) [@NeZero Nat (Zero.ofOfNat0 (α:=Nat)) m] :=
  (words m n).filter (fun w => decide (solution w))
variable {p : Nat} [NeZero p]
def integral (w : List (Fin p)) : List Int := w.map (fun a => (a.val : Int))
def splitWord (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  (red 2 (integral w),red p (integral w))
end Strata
end
section
open Lean.Grind
open scoped Classical
open Cuts Strata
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
open Lean.Grind
open scoped Classical
open Strata Frieze Sieve
namespace Diagonals
def gaps : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => gaps n ++ (List.range (n-1)).map (fun i => (i,n))
def testList (n : Nat) :=
  gaps (n-1) ++ (List.range (n-3)).map (fun i => (i+1,n-1))
end Diagonals
end
section
open Lean.Grind
open scoped Classical
open Cuts Frieze Diagonals Sieve
namespace Arcs
variable {R : Type} [Lean.Grind.CommRing R]
def middle (w : List R) (d : Nat × Nat) := (w.drop (d.1+1)).take (d.2-d.1-1)
noncomputable def flag (w : List R) (d : Nat × Nat) := decide (sign (K (middle w d)))
end Arcs
end
section
open Lean.Grind
open scoped Classical
open Cuts Sieve
namespace Totals
variable {R : Type} [Lean.Grind.Field R]
def alphabet (l : List R) : Nat → List (List R)
  | 0 => [[]]
  | n+1 => l.flatMap (fun x => (alphabet l n).map (x :: ·))
end Totals
end
section
open Cuts Sieve Strata
open scoped Classical
namespace BitMass
abbrev W := List (Fin 2)
noncomputable def b (n : Nat) : Int := (solutions 2 n).length
def rot (w : W) (i : Nat) := w.drop i ++ w.take i
end BitMass
end
section
open Cuts Sieve Strata BitMass
open Binary (B I J L Q paths)
open scoped Classical
namespace BitStates
local instance : DecidableEq B := fun x y => by
  cases x; cases y
  exact decidable_of_iff _ (Mat.mk.injEq ..).to_iff.symm
def states : List B := [I,J,Binary.K,L,Q,Binary.W]
noncomputable def tag (P : B) (w : W) := hit (decide (M w=P))
end BitStates
end
section
open Cuts Sieve Strata BitMass
open Binary (B I J L Q paths)
open scoped Classical
open BitStates
namespace BitGaps
def equal (d : Nat) (w : W) := decide ((M (w.take d)).c=0)
end BitGaps
end
section
open Cuts Sieve Strata BitMass
open Binary (B I J L Q paths)
open scoped Classical
open BitStates
open BitGaps
namespace BitMove
end BitMove
end
section
open Cuts Sieve Strata BitMass
open Binary (B I J L Q paths)
open scoped Classical
open BitStates
open BitGaps
open BitMove
namespace BitRuns
def key (entry : Bool) : W := if entry then [1,1,0] else [0,1,1]
def event (entry a c : Bool) := if entry then !a && c else a && !c
def turn (entry : Bool) (w : W) := event entry (!equal 3 w) (!equal 3 (rot w 1))
def dia (n i : Nat) := if i+3<n then (i,i+3) else (i+3-n,i)
def after (n i : Nat) := if i+1<n then i+1 else 0
end BitRuns
end
section
open Cuts Sieve Strata BitMass Diagonals
open scoped Classical
namespace BitPairs
abbrev D := Nat × Nat
def gapsOf (n : Nat) := List.range' 2 (n-3)
def orientedPairs (n : Nat) := cart [true,false] (testList n)
def orientedGaps (n : Nat) := cart (gapsOf n) (List.range n)
def index (n : Nat) (z : Bool × D) : D :=
  if z.1 then (z.2.2-z.2.1,z.2.1) else (n-(z.2.2-z.2.1),z.2.2)
def recover (n : Nat) (z : D) :=
  if z.2+z.1<n then (true,z.2,z.2+z.1) else (false,z.2+z.1-n,z.2)
end BitPairs
end
section
open Cuts Sieve Strata BitMass Diagonals
open scoped Classical
open BitPairs
namespace BitAverage
noncomputable def convolution (n : Nat) := total (gapsOf n) (fun d => b d*b (n-d))
noncomputable def missing (n : Nat) (w : W) :=
  ((testList n).filter (fun z => !Arcs.flag w z)).length
end BitAverage
end
section
open Cuts Sieve Strata BitMass Diagonals
open scoped Classical
open BitPairs
open BitAverage BitRuns
namespace BitCost
noncomputable def chosen (n : Nat) (w : W) := (testList n).filter (Arcs.flag w)
def prev (n i : Nat) := if i=0 then n-1 else i-1
def pick (n : Nat) (S : List D) (i : Nat) := S.contains (dia n i)
def entering (n : Nat) (S : List D) (i : Nat) := pick n S i && !pick n S (prev n i)
def r (n : Nat) (S : List D) := ((List.range n).filter (entering n S)).length
noncomputable def cost (n : Nat) (w : W) := 2*(chosen n w).length+r n (chosen n w)
noncomputable def lead (n : Nat) := 2*(n:Int)*(2*convolution n-b (n-3))
end BitCost
end
section
open Lean.Grind Cuts
namespace Cuts
variable {R : Type} [Lean.Grind.CommRing R]
def cross (x y : R × R) := x.1*y.2-x.2*y.1
def top (P : Mat R) := (P.a,P.b)
def bot (P : Mat R) := (P.c,P.d)
def oriented (P : Mat R) := cross (bot P) (top P) = 1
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
open Lean.Grind Cuts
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
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
namespace BitColour
abbrev C := Fin 2 × Fin 2
def red : C := (0,1)
def blue : C := (1,0)
def green : C := (1,1)
def col (w : W) (i : Nat) := bot (lastFrame I ((Anchors.route I w).take i))
end BitColour
end
section
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
namespace SquarePairs
def border (k : Nat) := (List.range (k-1)).map (fun i => (i,i+1)) ++ [(0,k-1)]
def upper (k : Nat) := testList k ++ border k
def square (k : Nat) := cart (List.range k) (List.range k)
def self (k : Nat) := (List.range k).map (fun i => (i,i))
end SquarePairs
end
section
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
namespace Frequencies
def mark (w : W) (x : C) (i : Nat) := hit (decide (col w i=x))
def N (w : W) (k : Nat) (x : C) := total (List.range k) (mark w x)
def sq (w : W) (k : Nat) :=
  N w k red*N w k red + N w k blue*N w k blue + N w k green*N w k green
def alike (w : W) (e : D) := hit (decide (col w e.1=col w e.2))
def unlike (w : W) (e : D) := hit (decide (col w e.1≠col w e.2))
end Frequencies
end
section
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
namespace BitSquare
noncomputable def subcuts (k : Nat) (w : W) := (testList k).filter (Arcs.flag w)
end BitSquare
end
section
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
open BitSquare
namespace BitSpread
def Z3 (w : W) (k : Nat) := 3*sq w k-(k:Int)*k
noncomputable def loss (n : Nat) (w : W) := 2*(n:Int)*n-3*(cost n w:Int)
end BitSpread
end
section
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
open BitSquare
open BitSpread BitAverage
namespace BitError
end BitError
end
section
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
open BitSquare
open BitSpread BitAverage
open BitError
namespace BitMoments
end BitMoments
end
section
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
open BitSquare
open BitSpread BitAverage
open BitError
namespace ThreePaths
def paths (y : C) : Nat → C → Int
  | 0 => fun x => hit (decide (x=y))
  | d+1 => fun x => total [BitColour.red,blue,green] (fun z =>
      hit (decide (x≠z))*paths y d z)
end ThreePaths
end
section
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
open BitSquare
open BitSpread BitAverage
open BitError
namespace ThreeRuns
def five (w : W) := col w 0=BitColour.red ∧ col w 1=blue ∧ col w 2=BitColour.red ∧
  col w 3=green ∧ col w 4=blue
end ThreeRuns
end
section
-- FiniteAvg
namespace FiniteAvg
variable {X : Type}
noncomputable def avg (J : List X) (f : X → ℝ) := (J.map f).sum/(J.length:ℝ)
theorem add (J : List X) (f g : X → ℝ) :
    avg J (fun x => f x+g x)=avg J f+avg J g := by sorry
theorem scale (J : List X) (a : ℝ) (f : X → ℝ) :
    avg J (fun x => a*f x)=a*avg J f := by sorry
theorem sub (J : List X) (f g : X → ℝ) :
    avg J (fun x => f x-g x)=avg J f-avg J g := by sorry
theorem constant (J : List X) (h : 0<J.length) (a : ℝ) : avg J (fun _ => a)=a := by sorry
theorem mono (J : List X) (f g : X → ℝ) (h : ∀ x∈J, f x≤g x) : avg J f≤avg J g := by sorry
theorem congr (J : List X) (f g : X → ℝ) (h : ∀ x∈J, f x=g x) : avg J f=avg J g := by sorry
noncomputable def variance (J : List X) (f : X → ℝ) := avg J (fun x => (f x-avg J f)^2)
theorem center (J : List X) (h : 0<J.length) (f : X → ℝ) (c : ℝ) :
    variance J f ≤ avg J (fun x => (f x-c)^2) := by sorry
end FiniteAvg
end
section
-- TaylorAvg
open FiniteAvg
namespace TaylorAvg
noncomputable def curve (p x : ℝ) := Real.exp (-x/p)
theorem slope (p x : ℝ) : HasDerivAt (curve p) (-curve p x/p) x := by sorry
theorem curvature (p x : ℝ) (hp : 0<p) (hx : 0≤x) :
    deriv (deriv (curve p)) x=curve p x/p^2 ∧ deriv (deriv (curve p)) x≤1/p^2 := by sorry
theorem tangent (p x y : ℝ) :
    0≤curve p x-curve p y-(-curve p y/p)*(x-y) := by sorry
theorem upper (p x y : ℝ) (hp : 0<p) (hx : 0≤x) (hy : 0≤y) :
    curve p x-curve p y-(-curve p y/p)*(x-y) ≤ (1/p^2)*(x-y)^2 := by sorry
theorem average {X : Type} (J : List X) (hj : 0<J.length) (f : X → ℝ)
    (hf : ∀ i∈J,0≤f i) (p : ℝ) (hp : 0<p) :
    |avg J (fun i => curve p (f i))-curve p (avg J f)|≤variance J f/p^2 := by sorry
end TaylorAvg
end
section
-- MeanValue
open BitMass BitCost BitAverage BitSpread Strata Sieve FiniteAvg TaylorAvg
open scoped Classical
namespace MeanValue
noncomputable def α (n : ℕ) := (n:ℝ)*(n-3)
noncomputable def a (n : ℕ) := (n:ℝ)/(b n:ℝ)*(2*(convolution n:ℝ)-(b (n-3):ℝ))
noncomputable def L (n : ℕ) (w : W) := (cost n w:ℝ)
noncomputable def Z (n : ℕ) (w : W) := (Z3 w n:ℝ)/3
theorem positive (n : ℕ) (hn : 7≤n) :
    0<(solutions 2 n).length ∧ 0<(b n:ℝ) := by sorry
theorem cast (n : ℕ) (f : W → ℤ) :
    avg (solutions 2 n) (fun w => (f w:ℝ)) = (total (solutions 2 n) f:ℝ)/(b n:ℝ) := by sorry
theorem exact_mean (n : ℕ) (hn : 7≤n) :
    avg (solutions 2 n) (L n)=α n-a n := by sorry
theorem loss_value (n : ℕ) (w : W) :
    (loss n w:ℝ) = 2*(n:ℝ)^2-3*L n w := by sorry
theorem loss_mean (n : ℕ) (hn : 7≤n) :
    avg (solutions 2 n) (fun w => (loss n w:ℝ))≤14*(n:ℝ) := by sorry
theorem mean_error (n : ℕ) (hn : 7≤n) :
    0≤2*(n:ℝ)^2/3-(α n-a n) ∧ 2*(n:ℝ)^2/3-(α n-a n)≤14*(n:ℝ)/3 := by sorry
theorem colour (n : ℕ) (w : W) (hn : 7≤n) (h : w ∈ solutions 2 n) :
    let x := (Frequencies.N w n BitColour.red:ℝ)
    let y := (Frequencies.N w n BitColour.blue:ℝ)
    let z := (Frequencies.N w n BitColour.green:ℝ)
    Z n w=(x-n/3)^2+(y-n/3)^2+(z-n/3)^2 ∧
    0≤Z n w ∧ Z n w≤(n:ℝ)^2 ∧
    2*((chosen n w).length:ℝ)=2*(n:ℝ)^2/3-2*n-Z n w := by sorry
end MeanValue
end
section
-- AverageLaw
open BitMass BitCost BitAverage BitSpread Strata Sieve FiniteAvg TaylorAvg
open scoped Classical
open MeanValue
namespace AverageLaw
theorem centered (n : ℕ) (hn : 7≤n) :
    FiniteAvg.variance (solutions 2 n) (L n)≤28*(n:ℝ)^3/9 := by sorry
theorem imbalance (n : ℕ) (hn : 7≤n) :
    avg (solutions 2 n) (Z n) ≤ 14*(n:ℝ)/3 ∧
    avg (solutions 2 n) (fun w => (Z n w)^2) ≤ 28*(n:ℝ)^3/9 := by sorry
theorem original (n : ℕ) (hn : 7≤n) (p : ℝ) (hp : 0<p) :
    avg (solutions 2 n) (L n)=α n-a n ∧
    |avg (solutions 2 n) (L n)-2*(n:ℝ)^2/3|≤14*(n:ℝ)/3 ∧
    FiniteAvg.variance (solutions 2 n) (L n)≤28*(n:ℝ)^3/9 ∧
    |avg (solutions 2 n) (fun w => Real.exp (-(L n w)/p)) - Real.exp (-(α n-a n)/p)| ≤
      28*(n:ℝ)^3/(9*p^2) := by sorry
theorem formulas (n : ℕ) (hn : 7≤n) :
    avg (solutions 2 n) (fun w => (missing n w:ℝ))=(n:ℝ)/(b n:ℝ)*(convolution n:ℝ) ∧
    avg (solutions 2 n) (fun w => (r n (chosen n w):ℝ))=(n:ℝ)*(b (n-3):ℝ)/(b n:ℝ) ∧
    avg (solutions 2 n) (fun w => (Z n w)^2) ≤ (n:ℝ)^2*avg (solutions 2 n) (Z n) ∧
    ∀ w : W, r n (chosen n w)≤n := by sorry
theorem separation (d e i : ℕ) (hd : 1≤d) (he : 1≤e) (hn : 7≤d+e) (hi : i<d+e) :
    let prob := avg (solutions 2 (d+e)) (fun w => (hit (BitGaps.equal d (rot w (i+1))):ℝ))
    prob=2*(b d:ℝ)*(b e:ℝ)/(b (d+e):ℝ) ∧
    |prob-1/3| ≤ 8/3*((2:ℝ)⁻¹^d+(2:ℝ)⁻¹^e) := by sorry
theorem seven : 2*(b 7:ℝ)*a 7 = 406 := by sorry
end AverageLaw
end
