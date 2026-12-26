module
public import Std
@[expose] public section
section
open Lean.Grind
open scoped Classical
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
end Cuts
end
section
open Lean.Grind
open scoped Classical
namespace Sieve
variable {α β D : Type}
def total (l : List α) (f : α → Int) := (l.map f).sum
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
noncomputable def solutions (m n : Nat) [NeZero m] :=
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
variable {R : Type} [CommRing R]
def middle (w : List R) (d : Nat × Nat) := (w.drop (d.1+1)).take (d.2-d.1-1)
noncomputable def flag (w : List R) (d : Nat × Nat) := decide (sign (K (middle w d)))
end Arcs
end
section
open Lean.Grind
open scoped Classical
open Cuts Sieve
namespace Totals
variable {R : Type} [Field R]
def alphabet (l : List R) : Nat → List (List R)
  | 0 => [[]]
  | n+1 => l.flatMap (fun x => (alphabet l n).map (x :: ·))
end Totals
end
section
-- BitMass
open Cuts Sieve Strata
open scoped Classical
namespace BitMass
abbrev W := List (Fin 2)
noncomputable def b (n : Nat) : Int := (solutions 2 n).length
theorem value (n : Nat) (hn : 1≤n) : 6*b n=2^n+2*(-1)^n := by sorry
theorem all_words (n : Nat) : words 2 n = Totals.alphabet [0,1] n := by sorry
theorem expand (n : Nat) (f : W → Int) :
    total (words 2 (n+1)) f =
      total (words 2 n) (fun w => f (0::w)) + total (words 2 n) (fun w => f (1::w)) := by sorry
theorem split_sum (i j : Nat) (f : W → Int) :
    total (words 2 (i+j)) f =
    total (words 2 i) (fun a => total (words 2 j) (fun c => f (a++c))) := by sorry
theorem filter_mass {X : Type} (J : List X) (h : X → Bool) (f : X → Int) :
    total (J.filter h) f = total J (fun x => f x*hit (h x)) := by sorry
theorem mass (n : Nat) (f : W → Int) :
    total (solutions 2 n) f =
    total (words 2 n) (fun w => f w*hit (decide (solution w))) := by sorry
def rot (w : W) (i : Nat) := w.drop i ++ w.take i
theorem rotate (n i : Nat) (hi : i≤n) (f : W → Int) :
    total (solutions 2 n) (fun w => f (rot w i))=total (solutions 2 n) f := by sorry
theorem sum_add {X : Type} (l : List X) (f g : X → Int) :
    total l (fun x => f x+g x) = total l f + total l g := by sorry
end BitMass
end
section
-- BitStates
open Cuts Sieve Strata BitMass
open Binary (B I J L Q paths)
open scoped Classical
namespace BitStates
local instance : DecidableEq B := fun x y => by
  cases x; cases y
  exact decidable_of_iff _ (Mat.mk.injEq ..).to_iff.symm
def states : List B := [I,J,Binary.K,L,Q,Binary.W]
theorem complete (w : W) : M w ∈ states := by sorry
theorem sol (w : W) : solution w ↔ M w=I := by sorry
theorem classify (w : W) : (M w).c=0 ↔ M w=I ∨ M w=Q := by sorry
theorem inverse (u v : W) (h : solution (u++v)) : (M u).c=(M v).c := by sorry
noncomputable def tag (P : B) (w : W) := hit (decide (M w=P))
theorem card (n : Nat) (P : B) (h : P=I ∨ P=Q) : total (words 2 n) (tag P)=paths n P := by sorry
theorem equal_counts (n : Nat) (hn : 1≤n) :
    paths n I=b n ∧ paths n Q=b n ∧ paths n L=b n := by sorry
end BitStates
end
section
-- BitGaps
open Cuts Sieve Strata BitMass
open Binary (B I J L Q paths)
open scoped Classical
open BitStates
namespace BitGaps
def equal (d : Nat) (w : W) := decide ((M (w.take d)).c=0)
theorem split (u : W) (n : Nat) :
    total (words 2 n) (fun v => hit (decide ((M u).c=0))*hit (decide (solution (u++v)))) =
      tag I u*paths n I + tag Q u*paths n Q := by sorry
theorem start (d e : Nat) (hd : 1≤d) (he : 1≤e) :
    total (solutions 2 (d+e)) (fun w => hit (equal d w))=2*b d*b e := by sorry
theorem original (d e i : Nat) (hd : 1≤d) (he : 1≤e) (hi : i<d+e) :
    total (solutions 2 (d+e)) (fun w => hit (equal d (rot w (i+1))))=2*b d*b e := by sorry
end BitGaps
end
section
-- BitMove
open Cuts Sieve Strata BitMass
open Binary (B I J L Q paths)
open scoped Classical
open BitStates
open BitGaps
namespace BitMove
theorem length (w : W) (i : Nat) : (rot w i).length=w.length := by sorry
theorem add (w : W) (i j : Nat) (h : i+j≤w.length) :
    rot (rot w i) j = rot w (i+j) := by sorry
theorem end_turn (w : W) : rot w w.length=w := by sorry
theorem preserve (w : W) (i : Nat) (s : solution w) : solution (rot w i) := by sorry
theorem reverse (w : W) (i j : Nat) (hi : i<j) (hj : j<w.length) (s : solution w) :
    equal (j-i) (rot w (i+1)) = equal (w.length-(j-i)) (rot w (j+1)) := by sorry
theorem prefix_c (w : W) (d : Nat) (h : d<w.length) :
    (M (w.take (d+1))).c=Cuts.K (w.take d) := by sorry
theorem straight (w : W) (i j : Nat) (hi : i<j) (hj : j<w.length) :
    Arcs.flag w (i,j) = !equal (j-i) (rot w (i+1)) := by sorry
theorem span (w : W) (n i : Nat) (h : w∈solutions 2 n) (hn : 7≤n) (hi : i<n) :
    Arcs.flag w (if i+3<n then (i,i+3) else (i+3-n,i)) = !equal 3 (rot w (i+1)) := by sorry
theorem diagonal (n i j : Nat) (hi : i<j) (hj : j<n) :
    total (solutions 2 n) (fun w => hit (!Arcs.flag w (i,j)))=2*b (j-i)*b (n-(j-i)) := by sorry
end BitMove
end
section
-- BitRuns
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
theorem local_pattern (entry : Bool) (u v : W) (hu : u.length=3) (hv : 1≤v.length) :
    turn entry (u++v) = (u == key entry) := by sorry
theorem fixed (n : Nat) (entry : Bool) (hn : 1≤n) :
    total (solutions 2 (3+n)) (fun w => hit (turn entry w))=b n := by sorry
theorem reading (n i : Nat) (hi : i<n) (w : W) (hw : w.length=n) :
    rot (rot w (i+1)) 1=rot w (after n i+1) := by sorry
theorem original (n i : Nat) (hn : 7≤n) (hi : i<n) (entry : Bool) :
    total (solutions 2 n) (fun w => hit (event entry (Arcs.flag w (dia n i))
      (Arcs.flag w (dia n (after n i)))))=b (n-3) := by sorry
end BitRuns
end
section
-- BitPairs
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
theorem distances (n d : Nat) : d∈gapsOf n ↔ 2≤d ∧ d+2≤n := by sorry
theorem forward (n : Nat) (z : Bool × D) (h : z∈orientedPairs n) :
    index n z ∈ orientedGaps n ∧ recover n (index n z)=z := by sorry
theorem back (n d i : Nat) (h : (d,i)∈orientedGaps n) :
    recover n (d,i) ∈ orientedPairs n ∧ index n (recover n (d,i))=(d,i) := by sorry
theorem perm (n : Nat) :
    ((orientedPairs n).map (index n)).Perm (orientedGaps n) := by sorry
theorem size (n : Nat) : 2*(testList n).length=n*(n-3) := by sorry
theorem perm_total {X : Type} {l m : List X} (p : l.Perm m) (f : X → Int) :
    total l f=total m f := by sorry
theorem rect {X Y : Type} (l : List X) (m : List Y) (f : X × Y → Int) :
    total (cart l m) f = total l (fun x => total m (fun y => f (x,y))) := by sorry
theorem constant {X : Type} (l : List X) (c : Int) :
    total l (fun _ => c) = (l.length:Int)*c := by sorry
end BitPairs
end
section
-- BitAverage
open Cuts Sieve Strata BitMass Diagonals
open scoped Classical
open BitPairs
namespace BitAverage
noncomputable def convolution (n : Nat) := total (gapsOf n) (fun d => b d*b (n-d))
noncomputable def missing (n : Nat) (w : W) :=
  ((testList n).filter (fun z => !Arcs.flag w z)).length
theorem weighted (n : Nat) (f : Nat → Int) :
    total (testList n) (fun z => f (z.2-z.1) + f (n-(z.2-z.1))) =
      (n:Int)*total (gapsOf n) f := by sorry
theorem average (n : Nat) :
    total (solutions 2 n) (fun w => (missing n w:Int)) = (n:Int)*convolution n := by sorry
theorem skips (n : Nat) (w : W) :
    ((testList n).filter (Arcs.flag w)).length + missing n w = (testList n).length := by sorry
end BitAverage
end
section
-- BitCost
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
theorem read (n i : Nat) (hn : 7≤n) (hi : i<n) (w : W) :
    pick n (chosen n w) i=Arcs.flag w (dia n i) := by sorry
theorem entry (n i : Nat) (hn : 7≤n) (hi : i<n) :
    total (solutions 2 n) (fun w => hit (entering n (chosen n w) i)) = b (n-3) := by sorry
theorem correction (n : Nat) (hn : 7≤n) :
    total (solutions 2 n) (fun w => (r n (chosen n w):Int)) = (n:Int)*b (n-3) := by sorry
theorem pointwise (n : Nat) (w : W) :
    (cost n w:Int)+2*(missing n w:Int)=
      (n:Int)*((n-3:Nat):Int)+(r n (chosen n w):Int) := by sorry
noncomputable def lead (n : Nat) := 2*(n:Int)*(2*convolution n-b (n-3))
theorem original (n : Nat) (hn : 7≤n) :
    total (solutions 2 n) (fun w => (cost n w:Int)) =
      b n*((n:Int)*((n-3:Nat):Int))-(n:Int)*(2*convolution n-b (n-3)) := by sorry
theorem seven : convolution 7=16 ∧ b 4=3 ∧ lead 7=406 := by sorry
end BitCost
end
