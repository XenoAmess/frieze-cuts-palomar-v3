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
-- RawMass
open Lean.Grind Sieve Strata BitMass BitCost Diagonals
open scoped Classical
namespace RawMass
variable (p : Nat) [NeZero p] (n : Nat)
noncomputable def T : Int := (solutions p n).length
noncomputable def R : Int := ((solutions p n).filter rr).length
noncomputable def O : Int := ((solutions (2*p) n).filter (oc p)).length
noncomputable def F (S : List Span.D) : Int :=
  ((solutions p n).filter (fun w => !S.any (Arcs.flag w))).length
theorem complement : R p n=T p n-F p n (testList n) := by sorry
theorem difference (u : W) :
    total (solutions p n) (fun v => obstruct (testList n) (Arcs.flag u) (Arcs.flag v)) =
    F p n (chosen n u)-F p n (testList n) := by sorry
theorem product (odd : p%2=1) (hn : 5≤n) :
    O p n=total (solutions 2 n) (fun u => F p n (chosen n u)-F p n (testList n)) := by sorry
theorem alphabet (q k : Nat) : Totals.alphabet (List.finRange q) k=words q k := by sorry
def usable (K : Type) [Lean.Grind.Field K] := (2:K)≠0
theorem population (hp : Residues.prime p) (odd : p%2=1) :
    ∃ _inst : Lean.Grind.Field (Fin p), usable (Fin p) ∧
      T p n=Totals.count (List.finRange p) n ∧
      ∀ S, F p n S=Sample.number (List.finRange p) n (Exclude.avoid S) := by sorry
theorem selection (u : W) (hn : 7≤n) :
    Span.family n (chosen n u) ∧ Span.L n (chosen n u)=cost n u := by sorry
theorem limits (S : List Span.D) (h : Span.family n S) (hn : 3≤n) :
    Windows.m n S≤n ∧ S.length≤n^2 := by sorry
end RawMass
end
section
-- PrimeMass
open Strata RawMass BitMass BitCost Diagonals FiniteAvg
open scoped Classical
namespace PrimeMass
variable (p : ℕ) [NeZero p] (n : ℕ)
noncomputable def P := (O p n:ℝ)/((b n:ℝ)*(T p n:ℝ))
noncomputable def Q := (R p n:ℝ)/(T p n:ℝ)
noncomputable def rate (S : List Span.D) := (F p n S:ℝ)/(T p n:ℝ)
theorem size (hp : Residues.prime p) (odd : p%2=1) (hn : 5≤n) :
    0<(T p n:ℝ) ∧ (T p n:ℝ)≤4*(p:ℝ)^(n-3) ∧
      |(p:ℝ)*((T p n:ℝ)-2*(p:ℝ)^(n-3))|≤6*(p:ℝ)^(n-3) := by sorry
theorem point (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n)
    (S : List Span.D) (hs : Span.family n S) :
    |rate p n S-Real.exp (-(Span.L n S:ℝ)/(p:ℝ))|≤
      725019*(Windows.m n S:ℝ)*S.length/(p:ℝ)^2 := by sorry
theorem bound (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n)
    (S : List Span.D) (hs : Span.family n S) :
    |rate p n S-Real.exp (-(Span.L n S:ℝ)/(p:ℝ))|≤725019*(n:ℝ)^3/(p:ℝ)^2 := by sorry
theorem reduced (hp : Residues.prime p) (odd : p%2=1) (hn : 5≤n) :
    Q p n=1-rate p n (testList n) := by sorry
theorem obstruction (odd : p%2=1) (hn : 7≤n) :
    P p n=avg (solutions 2 n) (fun u => rate p n (chosen n u))-rate p n (testList n) := by sorry
end PrimeMass
end
section
-- UniformLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
namespace UniformLaw
theorem compare {X : Type} (J : List X) (hj : 0<J.length) (f g : X → ℝ) (e : ℝ)
    (h : ∀ u∈J, |f u-g u|≤e) : |avg J f-avg J g|≤e := by sorry
variable (p : ℕ) [NeZero p] (n : ℕ)
theorem full (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n) :
    |rate p n (testList n)-Real.exp (-α n/(p:ℝ))|≤725019*(n:ℝ)^3/(p:ℝ)^2 := by sorry
theorem selected (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n) :
    |avg (solutions 2 n) (fun u => rate p n (chosen n u))-
      avg (solutions 2 n) (fun u => Real.exp (-(L n u)/(p:ℝ)))|≤725019*(n:ℝ)^3/(p:ℝ)^2 := by sorry
theorem intermediate (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n) :
    |P p n-(avg (solutions 2 n) (fun u => Real.exp (-(L n u)/(p:ℝ)))-
             Real.exp (-α n/(p:ℝ)))|≤1450038*(n:ℝ)^3/(p:ℝ)^2 := by sorry
theorem original (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n) :
    |Q p n-(1-Real.exp (-α n/(p:ℝ)))|≤725019*(n:ℝ)^3/(p:ℝ)^2 ∧
    |P p n-(Real.exp (-(α n-a n)/(p:ℝ))-Real.exp (-α n/(p:ℝ)))|≤
      1450042*(n:ℝ)^3/(p:ℝ)^2 := by sorry
end UniformLaw
end
section
-- LinearLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
namespace LinearLaw
theorem coefficients (n : ℕ) (hn : 7≤n) :
    0≤α n ∧ α n≤(n:ℝ)^2 ∧ 0≤α n-a n ∧ α n-a n≤(n:ℝ)^2 ∧
    |a n|≤(n:ℝ)^2 ∧ |a n-(n:ℝ)^2/3|≤8*(n:ℝ) := by sorry
theorem quadratic (p x y : ℝ) (hp : 0<p) (hx : 0≤x) (hxy : x≤y) :
    |p*(p*(1-Real.exp (-x/p))-x)|≤y^2 := by sorry
theorem scale (p n q z c : ℝ) (hp : 0<p)
    (h : |q-z|≤c*n^3/p^2) : |p*(p*(q-z))|≤c*n^3 := by sorry
theorem original (p : ℕ) [NeZero p] (n : ℕ)
    (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n) :
    |(p:ℝ)*(p*Q p n-α n)|≤1500000*(n:ℝ)^4 ∧
    |(p:ℝ)*(p*P p n-a n)|≤1500000*(n:ℝ)^4 := by sorry
end LinearLaw
end
section
-- FixedLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
namespace FixedLaw
theorem transfer (p : ℝ) (n : ℕ) (hp : 0<p) (hn : 7≤n) (t q x : ℝ)
    (ht : 0<t) (hu : t≤4*p^(n-3)) (te : |p*(t-2*p^(n-3))|≤6*p^(n-3))
    (hx : |x|≤(n:ℝ)^2) (eq : |p*(p*q-x)|≤1500000*(n:ℝ)^4) :
    |q*t-2*x*p^(n-4)|≤6000006*(n:ℝ)^4*p^(n-5) := by sorry
theorem original (p : ℕ) [NeZero p] (n : ℕ)
    (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n) :
    |(R p n:ℝ)-2*α n*(p:ℝ)^(n-4)|≤6000006*(n:ℝ)^4*(p:ℝ)^(n-5) ∧
    |(O p n:ℝ)-2*(b n:ℝ)*a n*(p:ℝ)^(n-4)|≤6000006*(b n:ℝ)*(n:ℝ)^4*(p:ℝ)^(n-5) := by sorry
end FixedLaw
end
section
-- ScaledLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Filter Topology
namespace ScaledLaw
theorem line (p n q x c : ℝ) (hp : 0<p) (hn : 0<n)
    (h : |p*(p*q-x)|≤1500000*n^4) (hx : |x-c*n^2|≤8*n) :
    |p*q/n^2-c|≤1500000*(n^2/p)+8/n := by sorry
theorem bounds (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 7≤n) :
    |(p:ℝ)*Q p n/(n:ℝ)^2-1|≤1500000*((n:ℝ)^2/p)+8/(n:ℝ) ∧
    |(p:ℝ)*P p n/(n:ℝ)^2-1/3|≤1500000*((n:ℝ)^2/p)+8/(n:ℝ) := by sorry
theorem approach {X : Type} {l : Filter X} (f g : X → ℝ) (a : ℝ)
    (hg : Tendsto g l (𝓝 0)) (hf : ∀ᶠ i in l, |f i-a|≤g i) :
    Tendsto f l (𝓝 a) := by sorry
theorem means (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => a (n i)/α (n i)) atTop (𝓝 (1/3)) := by sorry
end ScaledLaw
end
section
-- SparseLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Filter Topology
namespace SparseLaw
theorem conditional (p : ℕ) [NeZero p] (n : ℕ) (ht : T p n≠0) :
    P p n / Q p n=(O p n:ℝ)/((b n:ℝ)*(R p n:ℝ)) := by sorry
theorem normalize (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 7≤n) :
    ((p:ℝ)*P p n/(n:ℝ)^2)/((p:ℝ)*Q p n/(n:ℝ)^2)=
      (O p n:ℝ)/((b n:ℝ)*(R p n:ℝ)) := by sorry
variable (p n : ℕ → ℕ) [∀ i, NeZero (p i)]
theorem scaled (hp : ∀ i, Residues.prime (p i)) (odd : ∀ i, p i%2=1)
    (hn : Tendsto n atTop atTop)
    (h : Tendsto (fun i => (n i:ℝ)^2/(p i:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (p i:ℝ)*Q (p i) (n i)/(n i:ℝ)^2) atTop (𝓝 1) ∧
    Tendsto (fun i => (p i:ℝ)*P (p i) (n i)/(n i:ℝ)^2) atTop (𝓝 (1/3)) := by sorry
theorem original (hp : ∀ i, Residues.prime (p i)) (odd : ∀ i, p i%2=1)
    (hn : Tendsto n atTop atTop)
    (h : Tendsto (fun i => (n i:ℝ)^2/(p i:ℝ)) atTop (𝓝 0)) :
    (∀ᶠ i in atTop, 0<(b (n i):ℝ)*(R (p i) (n i):ℝ)) ∧
    Tendsto (fun i => (O (p i) (n i):ℝ)/((b (n i):ℝ)*(R (p i) (n i):ℝ))) atTop (𝓝 (1/3)) := by sorry
end SparseLaw
end
