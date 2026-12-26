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
open Strata RawMass BitMass BitCost Diagonals FiniteAvg
open scoped Classical
namespace PrimeMass
variable (p : ℕ) [NeZero p] (n : ℕ)
noncomputable def P := (O p n:ℝ)/((b n:ℝ)*(T p n:ℝ))
noncomputable def Q := (R p n:ℝ)/(T p n:ℝ)
noncomputable def rate (S : List Span.D) := (F p n S:ℝ)/(T p n:ℝ)
end PrimeMass
end
section
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
namespace UniformLaw
variable (p : ℕ) [NeZero p] (n : ℕ)
end UniformLaw
end
section
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
namespace LinearLaw
end LinearLaw
end
section
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
namespace FixedLaw
end FixedLaw
end
section
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Filter Topology
namespace ScaledLaw
end ScaledLaw
end
section
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Filter Topology
namespace SparseLaw
variable (p n : ℕ → ℕ) [∀ i, NeZero (p i)]
end SparseLaw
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
-- ShortSpan
open Lean.Grind Sieve Strata BitMass Diagonals RawMass Sample
open scoped Classical
namespace ShortSpan
theorem union {X : Type} (s : List X) (f g : X → Bool) :
    ((s.filter (fun x => f x || g x)).length:Int) ≤
      ((s.filter f).length:Int)+((s.filter g).length:Int) := by sorry
theorem all_cuts {K : Type} [Lean.Grind.Field K] (l : List K) (nd : l.Nodup) (full : ∀ t, t∈l)
    (odd : (2:K)≠0) (hp : 3≤(l.length:Int)) (n : Nat) (S : List Span.D)
    (hs : ∀ d∈S, Span.proper n d) :
    (l.length:Int)*number l n (fun w => S.any (Arcs.flag w)) ≤
      S.length*(32*Totals.count l n) := by sorry
theorem split {K : Type} [Lean.Grind.Field K] (l : List K) (n : Nat) :
    number l n (fun w => (testList n).any (Arcs.flag w)) +
    number l n (Exclude.avoid (testList n))=((Sample.population l n).length:Int) := by sorry
theorem original (p : Nat) [NeZero p] (n : Nat) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 5≤n) :
    (p:Int)*R p n≤(testList n).length*(32*T p n) ∧ O p n≤b n*R p n := by sorry
end ShortSpan
end
section
-- TailCuts
open Sieve Strata BitMass Diagonals RawMass BitCost BitSquare
open scoped Classical
namespace TailCuts
theorem antitone (p : Nat) [NeZero p] (n : Nat) (U V : List Span.D) (h : U⊆V) :
    F p n V≤F p n U := by sorry
theorem subset (n k : Nat) (w : W) (hw : w∈solutions 2 n)
    (hn : 7≤n) (hk : 3≤k) (le : k≤n) :
    let U := subcuts k w
    Span.family n U ∧ U ⊆ chosen n w ∧ Windows.m n U≤k ∧ U.length≤k^2 ∧
    (k:Int)*k-5*(k:Int)≤2*(Span.L n U:Int) := by sorry
end TailCuts
end
section
-- Repeats
open Lean.Grind Cuts Farey Sieve Strata BitMass BitColour Diagonals Around
open scoped Classical
namespace Repeats
variable {K : Type} [Lean.Grind.Field K]
theorem read (x : Frame K) (v : List K) (i j : Nat) (h : Frieze.diagonal v.length i j) :
    Arcs.flag v (i,j)=edge (visit x v i) (visit x v j) := by sorry
theorem changed (x y u v : Frame K) (a : same x.x y.x) (b : same u.x v.x) :
    edge x u=edge y v := by sorry
theorem forward (n : Nat) (hn : 5≤n) (u : W) (v : List K) (x : Frame K)
    (hu : u∈solutions 2 n) (hv : v.length=n) (i j : Nat) (hi : i<j) (hj : j<n)
    (eq : col u i=col u j) (r : same (visit x v i).x (visit x v j).x) :
    ∃ d∈testList n, Arcs.flag u d=true ∧ Arcs.flag v d=true := by sorry
end Repeats
end
section
-- Capacity
open Lean.Grind Cuts Farey Sieve Strata BitMass BitColour Diagonals Around
open scoped Classical
namespace Capacity
variable {K : Type} [Lean.Grind.Field K]
theorem colours (u : W) (h : solution u) (i : Nat) :
    col u i ∈ [BitColour.red,blue,green] := by sorry
theorem representatives (X : List (Frame K)) (h : Delete.transversal X) (v : Frame K) :
    ∃ y ∈ X, same v.x y.x := by sorry
theorem pairs (l : List K) (nd : l.Nodup) (full : ∀ t, t∈l) (odd : (2:K)≠0)
    (n : Nat) (hn : 5≤n) (u : W) (v : List K) (x : Frame K)
    (hu : u∈solutions 2 n) (hv : v.length=n)
    (irr : ¬∃ d∈testList n, Arcs.flag u d=true ∧ Arcs.flag v d=true) :
    2*(n:Int)≤3*((l.length:Int)^2-1) := by sorry
end Capacity
end
section
-- LengthBound
open Lean.Grind Cuts Farey Sieve Strata BitMass BitColour Diagonals Around
open scoped Classical
namespace LengthBound
variable (p : Nat) [NeZero p] (n : Nat)
theorem original (hp : Residues.prime p) (odd : p%2=1) (hn : 5≤n)
    (w : List (Fin (2*p))) (hw : w∈solutions (2*p) n) (irr : ¬reducible w) :
    2*(n:Int)≤3*((p:Int)^2-1) := by sorry
theorem vanish (hp : Residues.prime p) (odd : p%2=1) (hn : 5≤n)
    (h : 3*((p:Int)^2-1)<2*(n:Int)) : RawMass.O p n=0 := by sorry
end LengthBound
end
section
-- Shape
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
namespace Shape
noncomputable def decay (t : ℝ) := Real.exp (-t)
noncomputable def f (t : ℝ) := decay (2*t/3)-decay t
noncomputable def g (t : ℝ) := 1-decay t
noncomputable def ratio (p n : ℕ) := (n:ℝ)^2/(p:ℝ)
theorem profile (t : ℝ) (ht : 0≤t) : 0≤f t ∧ f t≤g t ∧ 0≤g t ∧ g t≤t := by sorry
theorem probabilities (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 5≤n) : 0≤P p n ∧ P p n≤Q p n ∧
      (p:ℝ)*Q p n≤(testList n).length*(32:ℝ) := by sorry
theorem short (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 5≤n) (hs : n≤6) :
    |P p n-f (ratio p n)|≤80*(n:ℝ)/p ∧ |Q p n-g (ratio p n)|≤80*(n:ℝ)/p := by sorry
end Shape
end
section
-- CompactLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
namespace CompactLaw
noncomputable def budget (c : ℝ) := 1450042*c^3+80*c
theorem decay_error (p x y a : ℝ) (hp : 0<p) (hx : 0≤x) (hy : 0≤y) (h : |x-y|≤a) :
    |Real.exp (-x/p)-decay (y/p)|≤a/p := by sorry
theorem all (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 5≤n) :
    let E := 1450042*(n:ℝ)^3/(p:ℝ)^2+80*(n:ℝ)/p
    |P p n-f (ratio p n)|≤E ∧ |Q p n-g (ratio p n)|≤E := by sorry
theorem scale (p n : ℝ) (hp : 0<p) (hn : 0≤n) (c : ℝ) (h : n≤c*Real.sqrt p) :
    1450042*n^3/p^2+80*n/p ≤ budget c / Real.sqrt p := by sorry
theorem original (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 5≤n) (c : ℝ) (h : (n:ℝ)≤c*Real.sqrt p) :
    |P p n-f (ratio p n)|≤budget c/Real.sqrt p ∧
    |Q p n-g (ratio p n)|≤budget c/Real.sqrt p := by sorry
end CompactLaw
end
section
-- OuterLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
open CompactLaw BitSquare
namespace OuterLaw
theorem upper (x y e : ℝ) (hx : 0≤x) (he : 0≤e) (h : y≤x+e) :
    decay x≤decay y+e := by sorry
theorem rounding (p c k x : ℝ) (hp : 0<p) (hk : 3≤k)
    (le : k≤c*Real.sqrt p) (lt : c*Real.sqrt p<k+1) (hx : k*k-5*k≤2*x) :
    c^2/2≤x/p+4*c/Real.sqrt p := by sorry
theorem error (p c k : ℝ) (hp : 0<p) (hc : 0≤c) (hk : 0≤k) (le : k≤c*Real.sqrt p) :
    725019*k^3/p^2+4*c/Real.sqrt p≤budget c/Real.sqrt p := by sorry
theorem word (p : ℕ) [NeZero p] (n k : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 7≤n) (hk : 3≤k) (hkn : k≤n) (c : ℝ) (hc : 0≤c)
    (le : (k:ℝ)≤c*Real.sqrt p) (lt : c*Real.sqrt p<(k:ℝ)+1)
    (w : W) (hw : w∈solutions 2 n) :
    rate p n (chosen n w)≤decay (c^2/2)+budget c/Real.sqrt p := by sorry
theorem original (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 7≤n) (c : ℝ) (hc : 0≤c)
    (hk : 3≤⌊c*Real.sqrt p⌋₊) (le : ⌊c*Real.sqrt p⌋₊≤n) :
    P p n≤decay (c^2/2)+budget c/Real.sqrt p := by sorry
end OuterLaw
end
section
-- Regimes
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
open CompactLaw
namespace Regimes
theorem root (p : ℕ → ℕ) (h : Tendsto p atTop atTop) :
    Tendsto (fun i => Real.sqrt (p i)) atTop atTop := by sorry
theorem vanishing (p : ℕ → ℕ) (h : Tendsto p atTop atTop) (c : ℝ) :
    Tendsto (fun i => c/Real.sqrt (p i)) atTop (𝓝 0) := by sorry
theorem threshold (p n : ℕ) (hp : 0<p) (c : ℝ) (hc : 0≤c) :
    ratio p n ≤ c^2 ↔ (n:ℝ)≤c*Real.sqrt p := by sorry
theorem lift {X : Type} {l : Filter X} (u v e : X → ℝ) (a : ℝ)
    (hv : Tendsto v l (𝓝 a)) (he : Tendsto e l (𝓝 0)) (b : ∀ᶠ i in l, |u i-v i|≤e i) :
    Tendsto u l (𝓝 a) := by sorry
variable (p n : ℕ → ℕ) [∀ i, NeZero (p i)]
theorem finite (hp : ∀ i, Residues.prime (p i)) (odd : ∀ i, p i%2=1)
    (h : Tendsto p atTop atTop) (hn : ∀ᶠ i in atTop, 5≤n i)
    (t : ℝ) (ht : 0≤t) (r : Tendsto (fun i => ratio (p i) (n i)) atTop (𝓝 t)) :
    Tendsto (fun i => P (p i) (n i)) atTop (𝓝 (f t)) ∧
    Tendsto (fun i => Q (p i) (n i)) atTop (𝓝 (g t)) := by sorry
theorem distant (hp : ∀ i, Residues.prime (p i)) (odd : ∀ i, p i%2=1)
    (h : Tendsto p atTop atTop) (hn : ∀ᶠ i in atTop, 5≤n i)
    (r : Tendsto (fun i => ratio (p i) (n i)) atTop atTop) :
    Tendsto (fun i => P (p i) (n i)) atTop (𝓝 0) := by sorry
end Regimes
end
section
-- PeakShape
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
namespace PeakShape
noncomputable def τ := 3*Real.log (3/2)
noncomputable def z (t : ℝ) := Real.exp (-(t/3))
theorem location : 1≤τ ∧ τ≤2 ∧ z τ=2/3 := by sorry
theorem gap (t : ℝ) :
    decay t=(z t)^3 ∧ 4/27-f t=(z t-2/3)^2*(z t+1/3) := by sorry
theorem peak : f τ=4/27 ∧ g τ=19/27 := by sorry
theorem unique (t : ℝ) :
    f t≤4/27 ∧ (f t=4/27 ↔ t=τ) ∧ |z t-2/3|≤Real.sqrt (3*(4/27-f t)) := by sorry
theorem regular (s t : ℝ) (hs : 0≤s) (ht : 0≤t) : |f s-f t|≤2*|s-t| := by sorry
end PeakShape
end
section
-- Nearest
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
open PeakShape CompactLaw
namespace Nearest
noncomputable def candidate (p : ℕ) := ⌊Real.sqrt (τ*p)+1/2⌋₊
noncomputable def K := budget 4+6
theorem sample (p : ℕ) (h : 100≤p) :
    let j := candidate p
    5≤j ∧ (j:ℝ)≤4*Real.sqrt p ∧ |(j:ℝ)-Real.sqrt (τ*p)|≤1/2 ∧
      |ratio p j-τ|≤3/Real.sqrt p := by sorry
theorem lower (p : ℕ) [NeZero p] (hp : Residues.prime p) (odd : p%2=1) (h : 100≤p) :
    4/27-K/Real.sqrt p≤P p (candidate p) := by sorry
end Nearest
end
section
-- Winner
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
open PeakShape CompactLaw
open Nearest
namespace Winner
def best (p : ℕ) [NeZero p] (n : ℕ) := 5≤n ∧ ∀ j : ℕ, 5≤j → P p j≤P p n
theorem outside (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (h : 100≤p) (hn : 4*Real.sqrt p<(n:ℝ)) :
    P p n≤1/9+budget 4/Real.sqrt p := by sorry
theorem ceiling (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (h : 100≤p) (hn : 5≤n) :
    P p n≤4/27+budget 4/Real.sqrt p := by sorry
theorem maximum (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (h : 100≤p) (w : best p n) :
    |P p n-4/27|≤K/Real.sqrt p := by sorry
theorem cutoff (p n : ℕ → ℕ) [∀ i, NeZero (p i)] (hp : ∀ i, Residues.prime (p i))
    (odd : ∀ i, p i%2=1) (h : Tendsto p atTop atTop)
    (w : ∀ᶠ i in atTop, best (p i) (n i)) :
    ∀ᶠ i in atTop, (n i:ℝ)≤4*Real.sqrt (p i) := by sorry
end Winner
end
section
-- PeakLimit
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
open PeakShape CompactLaw
open Nearest Winner
namespace PeakLimit
theorem inverse (t : ℕ → ℝ) (h : Tendsto (fun i => f (t i)) atTop (𝓝 (4/27))) :
    Tendsto t atTop (𝓝 τ) := by sorry
theorem scale (p n : ℕ) : Real.sqrt (ratio p n)=(n:ℝ)/Real.sqrt p := by sorry
variable (p n : ℕ → ℕ) [∀ i, NeZero (p i)]
theorem original (hp : ∀ i, Residues.prime (p i)) (odd : ∀ i, p i%2=1)
    (h : Tendsto p atTop atTop) (w : ∀ᶠ i in atTop, best (p i) (n i)) :
    Tendsto (fun i => P (p i) (n i)) atTop (𝓝 (4/27)) ∧
    Tendsto (fun i => (n i:ℝ)/Real.sqrt (p i)) atTop (𝓝 (Real.sqrt τ)) ∧
    Tendsto (fun i => Q (p i) (n i)) atTop (𝓝 (19/27)) ∧
    (∀ᶠ i in atTop, 0<(b (n i):ℝ)*(R (p i) (n i):ℝ)) ∧
    Tendsto (fun i => (O (p i) (n i):ℝ)/((b (n i):ℝ)*(R (p i) (n i):ℝ))) atTop (𝓝 (4/19)) := by sorry
end PeakLimit
end
section
-- PeakLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
open PeakShape CompactLaw
open Nearest Winner
namespace PeakLaw
theorem attain (p : ℕ) [NeZero p] (hp : Residues.prime p) (odd : p%2=1) :
    ∃ n, best p n := by sorry
theorem original (p : ℕ) [NeZero p] (hp : Residues.prime p) (odd : p%2=1) :
    (∃ n, best p n) ∧
    (100≤p → ∀ n, best p n → |P p n-4/27|≤K/Real.sqrt p) := by sorry
end PeakLaw
end
