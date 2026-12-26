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
variable {R : Type} [CommRing R]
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
variable {R : Type} [CommRing R]
def shift (w : List R) := w.drop 1 ++ w.take 1
def path (P : Mat R) : List R → List (R × R)
  | [] => []
  | x::t => top (nextFrame P x)::path (nextFrame P x) t
def route (P : Mat R) (w : List R) := path P (shift w)
end Anchors
end
section
-- BitColour
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
namespace BitColour
abbrev C := Fin 2 × Fin 2
def red : C := (0,1)
def blue : C := (1,0)
def green : C := (1,1)
def col (w : W) (i : Nat) := bot (lastFrame I ((Anchors.route I w).take i))
theorem base : oriented I := by sorry
theorem adj (P : B) (z : List C) (o : sign (cross (bot P) (top P))) (a : walks P z)
    (i : Nat) :
    sign (cross (bot (lastFrame P (z.take i))) (top (lastFrame P (z.take i)))) := by sorry
theorem step (P : B) (z : List C) (i : Nat) (hi : i < z.length) :
    bot (lastFrame P (z.take (i+1))) = top (lastFrame P (z.take i)) := by sorry
theorem first (w : W) (h : solution w) (hp : 1≤w.length) :
    col w 0=red ∧ col w 1=blue ∧ col w w.length=red := by sorry
theorem valid (w : W) (h : solution w) (i : Nat) : col w i≠(0,0) := by sorry
theorem next (w : W) (h : solution w) (i : Nat) (hi : i<w.length) :
    col w i ≠ col w (i+1) := by sorry
theorem read (w : W) (h : solution w) (i j : Nat) (p : Frieze.diagonal w.length i j) :
    Arcs.flag w (i,j) = true ↔ col w i ≠ col w j := by sorry
end BitColour
end
section
-- SquarePairs
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
namespace SquarePairs
def border (k : Nat) := (List.range (k-1)).map (fun i => (i,i+1)) ++ [(0,k-1)]
def upper (k : Nat) := testList k ++ border k
def square (k : Nat) := cart (List.range k) (List.range k)
def self (k : Nat) := (List.range k).map (fun i => (i,i))
theorem edge (k i j : Nat) :
    (i,j) ∈ border k ↔ (i+1=j ∧ j<k) ∨ (i=0 ∧ j=k-1) := by sorry
theorem upper_mem (k i j : Nat) (hk : 3≤k) :
    (i,j) ∈ upper k ↔ i<j ∧ j<k := by sorry
theorem upper_nd (k : Nat) (hk : 3≤k) : (upper k).Nodup := by sorry
theorem rev_mem (k i j : Nat) (hk : 3≤k) :
    (i,j) ∈ (upper k).map Prod.swap ↔ j<i ∧ i<k := by sorry
theorem self_mem (k i j : Nat) : (i,j) ∈ self k ↔ i=j ∧ i<k := by sorry
theorem permute (k : Nat) (hk : 3≤k) :
    (square k).Perm (upper k ++ (upper k).map Prod.swap ++ self k) := by sorry
end SquarePairs
end
section
-- Frequencies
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
theorem unit (w : W) (h : solution w) (i : Nat) :
    mark w red i+mark w blue i+mark w green i=1 := by sorry
theorem sum (w : W) (h : solution w) (k : Nat) :
    N w k red + N w k blue + N w k green = (k:Int) := by sorry
theorem coincidence (w : W) (h : solution w) (i j : Nat) :
    alike w (i,j)=mark w red i*mark w red j+mark w blue i*mark w blue j+
      mark w green i*mark w green j := by sorry
theorem prod (k : Nat) (f : Nat → Int) :
    total (square k) (fun z => f z.1*f z.2) =
    total (List.range k) f*total (List.range k) f := by sorry
theorem diag (w : W) (h : solution w) (k : Nat) :
    total (square k) (alike w)=sq w k := by sorry
theorem all_pairs (w : W) (h : solution w) (k : Nat) :
    sq w k+total (square k) (unlike w) = (k:Int)*k := by sorry
theorem step_count (w : W) (k : Nat) (x : C) :
    N w (k+1) x = N w k x+mark w x k := by sorry
theorem bounds (w : W) (h : solution w) (x : C) (k : Nat) (hk : k≤w.length) :
    0≤N w k x ∧ 2*N w k x≤(k:Int)+1 := by sorry
end Frequencies
end
section
-- BitSquare
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
namespace BitSquare
noncomputable def subcuts (k : Nat) (w : W) := (testList k).filter (Arcs.flag w)
theorem diag_mono (k n i j : Nat) (h : k≤n) (m : (i,j)∈testList k) :
    Frieze.diagonal n i j := by sorry
theorem contained (w : W) (k n : Nat) (hk : k≤n) :
    (subcuts k w).Nodup ∧ subcuts k w ⊆ chosen n w := by sorry
theorem join {X : Type} (l m : List X) (f : X → Int) :
    total (l++m) f=total l f+total m f := by sorry
theorem ordered (k : Nat) (hk : 3≤k) (w : W) :
    total (square k) (unlike w)=2*total (upper k) (unlike w) := by sorry
theorem corners (w : W) (h : solution w) (k : Nat) (le : k≤w.length) :
    total (border k) (unlike w) =
      ((k-1:Nat):Int)+unlike w (0,k-1) := by sorry
theorem identity (w : W) (h : solution w) (k : Nat) (hk : 3≤k) (le : k≤w.length) :
    sq w k+2*((subcuts k w).length+((k-1:Nat):Int)+unlike w (0,k-1)) = (k:Int)*k := by sorry
theorem full (w : W) (n : Nat) (hw : w ∈ solutions 2 n) (hn : 3≤n) :
    sq w n + 2*(chosen n w).length + 2*(n:Int) = (n:Int)*n := by sorry
end BitSquare
end
section
-- BitSpread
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
theorem variance (w : W) (h : solution w) (k : Nat) :
    let x := N w k BitColour.red
    let y := N w k blue
    let z := N w k green
    Z3 w k=(x-y)^2+(y-z)^2+(z-x)^2 ∧
      3*Z3 w k=(3*x-k)^2+(3*y-k)^2+(3*z-k)^2 := by sorry
theorem upper (w : W) (h : solution w) (k : Nat) (le : k≤w.length) :
    2*sq w k≤(k:Int)*(k+1) := by sorry
theorem tail (n k : Nat) (w : W) (hw : w∈solutions 2 n) (hk : 3≤k) (le : k≤n) :
    (subcuts k w).Nodup ∧ subcuts k w ⊆ chosen n w ∧
    (k:Int)*k-5*(k:Int) ≤ 4*((subcuts k w).length:Int) := by sorry
theorem control (n : Nat) (w : W) (hw : w∈solutions 2 n) (hn : 3≤n) :
    0≤Z3 w n ∧ Z3 w n≤loss n w ∧ loss n w≤2*((n:Int)*n) ∧
    3*(2*((chosen n w).length:Int))=2*((n:Int)*n)-6*(n:Int)-Z3 w n := by sorry
end BitSpread
end
section
-- BitError
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
open BitSquare
open BitSpread BitAverage
namespace BitError
theorem parity (k : Nat) : (-1:Int)^k=1 ∨ (-1:Int)^k= -1 := by sorry
theorem positive (k : Nat) (hk : 3≤k) : 0<b k ∧ (2:Int)^k≤8*b k := by sorry
theorem point (d e : Nat) (hd : 1≤d) (he : 1≤e) :
    let y := 6*(b d*b e)-b (d+e);
    -(2^d+2^e)≤y ∧ y≤2^d+2^e := by sorry
theorem mono {X : Type} (l : List X) (f g : X → Int) (a : ∀ x∈l, f x≤g x) :
    total l f≤total l g := by sorry
theorem geom (t : Nat) :
    total (List.range' 2 t) (fun i => (2:Int)^i) = 2^(2+t)-4 := by sorry
theorem reverse (n : Nat) :
    ((gapsOf n).map (fun i => n-i)).Perm (gapsOf n) := by sorry
theorem budget (n : Nat) (hn : 3≤n) :
    6*convolution n≤((n:Int)-3)*b n+8*b n := by sorry
end BitError
end
section
-- BitMoments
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
theorem first_moment (n : Nat) (hn : 7≤n) :
    total (solutions 2 n) (loss n)≤14*(n:Int)*b n := by sorry
theorem squares (n : Nat) (hn : 7≤n) (f : W → Int)
    (h : ∀ w ∈ solutions 2 n, 0≤f w ∧ f w≤loss n w) :
    total (solutions 2 n) (fun w => f w^2) ≤ 28*(n:Int)^3*b n := by sorry
theorem original (n : Nat) (hn : 7≤n) :
    0<b n ∧
    total (solutions 2 n) (fun w => Z3 w n) ≤ 14*(n:Int)*b n ∧
    total (solutions 2 n) (fun w => Z3 w n^2) ≤ 28*(n:Int)^3*b n ∧
    total (solutions 2 n) (loss n)≤14*(n:Int)*b n ∧
    total (solutions 2 n) (fun w => loss n w^2)≤28*(n:Int)^3*b n := by sorry
end BitMoments
end
section
-- ThreePaths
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
theorem colours (x : C) (h : x≠(0,0)) : x=BitColour.red ∨ x=blue ∨ x=green := by sorry
theorem transition (x y : C) (hx : x≠(0,0)) (hy : y≠(0,0)) (r s : Int) :
    total [BitColour.red,blue,green] (fun z => hit (decide (x≠z))*
      (if z=y then r else s)) = if x=y then 2*s else r+s := by sorry
theorem one (x y : C) (hx : x≠(0,0)) (hy : y≠(0,0)) :
    paths y 1 x=if x=y then 2*b 1 else b 2 := by sorry
theorem formula (y : C) (hy : y≠(0,0)) (d : Nat) (hd : 1≤d) (x : C) (hx : x≠(0,0)) :
    paths y d x = if x=y then 2*b d else b (d+1) := by sorry
theorem gap (n i j : Nat) (hi : i<j) (hj : j<n) (x : C) (hx : x≠(0,0)) :
    6*total (solutions 2 n) (fun w => hit (decide (col w i=col w j))) =
      3*paths x (j-i) x*paths x (n-(j-i)) x := by sorry
end ThreePaths
end
section
-- ThreeRuns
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
theorem forced (n : Nat) (w : W) (hw : w∈solutions 2 n) (hn : 7≤n) :
    BitRuns.event false (Arcs.flag w (0,3)) (Arcs.flag w (1,4))=true ↔ five w := by sorry
theorem exits (n : Nat) (hn : 7≤n) :
    total (solutions 2 n) (fun w => hit (decide (five w))) =
    ThreePaths.paths BitColour.red (n-4) blue ∧
    ThreePaths.paths BitColour.red (n-4) blue=b (n-3) := by sorry
theorem relabel (f : C → C) (inj : ∀ x y, f x=f y → x=y) (n : Nat) (w : W) (hw : w∈solutions 2 n) :
    ((testList n).filter (fun e => decide (f (col w e.1) ≠ f (col w e.2))))=chosen n w := by sorry
end ThreeRuns
end
