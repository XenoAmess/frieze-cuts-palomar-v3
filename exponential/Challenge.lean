module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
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
end Cuts
end
section
open scoped Classical
namespace Sieve
variable {α β D : Type}
def total (l : List α) (f : α → Int) := @List.sum Int Int.instAdd (Zero.ofOfNat0 (α:=Int)) (l.map f)
def hit (b : Bool) : Int := if b then 1 else 0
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
namespace Frieze
def diagonal (n i j : Nat) : Prop :=
  i + 1 < j ∧ j < n ∧ j + 1 < n + i
end Frieze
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
open Cuts
namespace Arcs
variable {R : Type} [Lean.Grind.CommRing R]
def middle (w : List R) (d : Nat × Nat) := (w.drop (d.1+1)).take (d.2-d.1-1)
noncomputable def flag (w : List R) (d : Nat × Nat) := decide (sign (K (middle w d)))
end Arcs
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
namespace Sizes
def near (d e : Int) := -e ≤ d ∧ d ≤ e
variable {R : Type} [Lean.Grind.Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
end Sizes
end
section
-- ExpBound
namespace ExpBound
theorem tangent (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x^2/2 := by sorry
theorem one_sided (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) :
    Real.exp (-x) - Real.exp (-y) ≤ y - x := by sorry
theorem lipschitz (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x)-Real.exp (-y)| ≤ |x-y| := by sorry
variable {I : Type}
theorem separate (J : List I) (p : I → ℝ) (h : ∀ i ∈ J, 0 ≤ p i ∧ p i ≤ 1) :
    |(J.map (fun i => 1-p i)).prod - Real.exp (-(J.map p).sum)| ≤
      (J.map (fun i => (p i)^2/2)).sum := by sorry
theorem uniform (J : List I) (p : I → ℝ) (q : ℝ) (hq : 0 < q)
    (h : ∀ i ∈ J, 0 ≤ p i ∧ p i ≤ 1 ∧ q*p i ≤ 32) :
    |(J.map (fun i => 1-p i)).prod - Real.exp (-(J.map p).sum)| ≤
      512*J.length/q^2 := by sorry
end ExpBound
end
section
-- RateBridge
namespace RateBridge
variable {I : Type}
noncomputable def rate (T : ℤ) (M : I → ℤ) (i : I) := (M i:ℝ)/(T:ℝ)
theorem add (J : List I) (T : ℤ) (M : I → ℤ) :
    (J.map (rate T M)).sum = ((J.map M).sum : ℝ)/(T:ℝ) := by sorry
theorem mul (J : List I) (T : ℤ) (M : I → ℤ) (ht : 0 < (T:ℝ)) :
    (J.map (fun i => 1-rate T M i)).prod =
      ((J.map (fun i => T-M i)).prod : ℝ)/(T:ℝ)^J.length := by sorry
theorem individual (p T : ℤ) (M : I → ℤ) (i : I) (ht : 0<T)
    (h : 0≤M i ∧ M i≤T ∧ p*M i≤32*T) :
    0≤rate T M i ∧ rate T M i≤1 ∧ (p:ℝ)*rate T M i≤32 := by sorry
theorem from_sum (p T U : ℤ) (s L : ℕ) (hp : 0<p) (ht : 0<T)
    (h : |p*(p*U-L*T)| ≤ 528*(s:ℤ)*T) :
    |(U:ℝ)/T-(L:ℝ)/p| ≤ 528*s/(p:ℝ)^2 := by sorry
theorem from_product (p T N A : ℤ) (j s m : ℕ) (hp : 0<p) (ht : 0<T)
    (h : |p^2*(T*A-T^j*N)| ≤ 722955*(m:ℤ)*s*T^(j+1)) :
    |(N:ℝ)/T-(A:ℝ)/T^j| ≤ 722955*m*s/(p:ℝ)^2 := by sorry
end RateBridge
end
section
-- Probability
namespace Probability
open RateBridge
theorem combine {I : Type} (p T N : ℤ) (s L m : ℕ) (J : List I) (M : I → ℤ)
    (hp : 0<p) (ht : 0<T) (hm : s ≤ m*s) (hj : J.length ≤ 3*s)
    (h : ∀ i ∈ J, 0≤M i ∧ M i≤T ∧ p*M i≤32*T)
    (a : |p*(p*(J.map M).sum-L*T)| ≤ 528*(s:ℤ)*T)
    (b : |p^2*(T*(J.map (fun i => T-M i)).prod-T^J.length*N)| ≤
      722955*(m:ℤ)*s*T^(J.length+1)) :
    |(N:ℝ)/T-Real.exp (-(L:ℝ)/p)| ≤ 725019*(m:ℝ)*s/(p:ℝ)^2 := by sorry
end Probability
end
section
-- AvoidLaw
open Span Sample
namespace AvoidLaw
variable {R : Type} [Lean.Grind.Field R]
theorem recast {a b : ℤ} (h : Sizes.near a b) : |a| ≤ b := by sorry
theorem original (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:ℤ)) (n : ℕ) (hn : 7≤n)
    (S : List D) (f : family n S) :
    |(number l n (Exclude.avoid S) : ℝ)/(Totals.count l n:ℝ) -
      Real.exp (-(L n S:ℝ)/(l.length:ℝ))| ≤
      725019*(Windows.m n S:ℝ)*S.length/(l.length:ℝ)^2 := by sorry
end AvoidLaw
end
