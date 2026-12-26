module
public import Std
@[expose] public section
section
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
end Cuts
end
section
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
open Lean.Grind
namespace Cuts
variable {R : Type} [CommRing R]
def flip (z : R × R) := (-z.1,-z.2)
def same (v w : R × R) := v = w ∨ v = flip w
def agrees (P Q : Mat R) := same (top P) (top Q) ∧ same (bot P) (bot Q)
end Cuts
end
section
namespace Sieve
variable {α β D : Type}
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
variable {N : X → List X} {e d : X → X → Bool} {p : Int}
end Mixing
end
section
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
theorem turn (v : Frame R) (t : R) :
    cross v.x (stepV v t).x = 1 := by sorry
end Farey
end
section
open Lean.Grind Cuts Sieve Farey
open scoped Classical
namespace Totals
variable {R : Type} [Field R]
def mat (v : Frame R) : Mat R := ⟨v.x.1,v.x.2,-v.u.1,-v.u.2⟩
def alphabet (l : List R) : Nat → List (List R)
  | 0 => [[]]
  | n+1 => l.flatMap (fun x => (alphabet l n).map (x :: ·))
noncomputable def count (l : List R) (n : Nat) :=
  total (alphabet l n) (fun w => hit (decide (solution w)))
end Totals
end
section
open Lean.Grind Cuts Farey Sieve Mixing
open scoped Classical
namespace Distance
variable {X : Type}
variable [BEq X]
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R)≠0)
end Distance
end
section
open Lean.Grind Cuts Farey Sieve Totals Distance
open scoped Classical
namespace Splice
variable {R : Type} [Field R]
def run (x : Frame R) : List R → Frame R
  | [] => x
  | t::ts => run (stepV x t) ts
variable (l : List R)
noncomputable def weigh (n : Nat) (f : List R → Int) :=
  total (alphabet l n) (fun w => f w*hit (decide (solution w)))
variable (nd : l.Nodup) (full : ∀ t, t ∈ l)
variable (odd : (2:R)≠0)
end Splice
end
section
open Lean.Grind Cuts Farey Sieve Totals Distance Splice
open scoped Classical
namespace ArcCounts
variable {R : Type} [Field R] (l : List R)
def shift (w : List R) (i : Nat) := w.drop i ++ w.take i
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
end ArcCounts
end
section
open Lean.Grind Cuts Farey Sieve Totals Distance Splice ArcCounts
open scoped Classical
namespace Around
variable {R : Type} [Field R]
def visit (x : Frame R) (w : List R) (i : Nat) := run x ((w++w).take i)
end Around
end
section
open Lean.Grind Cuts Farey Sieve Totals Distance
namespace Sizes
def near (d e : Int) := -e ≤ d ∧ d ≤ e
def main (n : Nat) : Int := if n=4 then 3 else 2
def range (p X a T : Int) :=
  0<X ∧ 0<T ∧ X≤2*T ∧ T≤4*X ∧ near (p*(T-a*X)) (6*X)
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
end Sizes
end
section
open Lean.Grind Cuts Farey Totals Sizes
namespace Errors
def coeff (a b : Nat) : Int := if a=3 ∨ b=3 then 3 else 2
end Errors
end
section
open Lean.Grind Cuts Farey Sieve Totals Distance Splice ArcCounts Around
open scoped Classical
namespace Sample
variable {R : Type} [Field R] (l : List R)
noncomputable def population (n : Nat) := (alphabet l n).filter (fun w => decide (solution w))
noncomputable def number (n : Nat) (f : List R → Bool) : Int := ((population l n).filter f).length
noncomputable def E (x : Frame R) (i a : Nat) (w : List R) : Bool :=
  edge (visit x w i) (visit x w (i+a))
noncomputable def Y (x : Frame R) (i : Nat) (w : List R) : Bool :=
  visit x w (i+2)==visit x w i
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
end Sample
end
section
open Lean.Grind Cuts Farey Sieve Totals Distance Splice Around
open scoped Classical
namespace Segment
variable {R : Type} [Field R] (l : List R)
def stepSum (x : Frame R) (i : Nat) (f : Frame R → Int) :=
  total (alphabet l i) (fun w => f (run x w))
noncomputable def gate (ret : Bool) (x z : Frame R) :=
  if ret then z==x else edge x z
def width (ret : Bool) : Nat := if ret then 0 else 1
noncomputable def factor (ret : Bool) (a : Nat) : Int :=
  if ret then l.length else count l (a+1)
def stable (f : Frame R → Int) := ∀ x y, same x.x y.x → f x=f y
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
end Segment
end
section
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment
open scoped Classical
namespace Transport
variable {R : Type} [Field R]
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
end Transport
end
section
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
namespace Orbit
variable {R : Type} [Field R]
def vertex (x : Frame R) (w : List R) (i : Nat) := visit x w (i%w.length)
noncomputable def link (x : Frame R) (r : Bool) (u v : Nat) (w : List R) :=
  gate r (vertex x w u) (vertex x w v)
noncomputable def ret (x : Frame R) (i : Nat) := link x true i (i+2)
noncomputable def event (x : Frame R) (s : Bool) (u v : Nat) (w : List R) :=
  if s then link x true u v w else
    link x false u v w &&
    !(decide (v=u+3) && (ret x u w || ret x (u+1) w)) &&
    !(decide (u+w.length=v+3) && (ret x v w || ret x (v+1) w))
end Orbit
end
section
open Lean.Grind Cuts
open scoped Classical
namespace Frieze
def diagonal (n i j : Nat) : Prop :=
  i + 1 < j ∧ j < n ∧ j + 1 < n + i
end Frieze
end
section
open Lean.Grind Cuts
open scoped Classical
namespace Arcs
variable {R : Type} [CommRing R]
def middle (w : List R) (d : Nat × Nat) := (w.drop (d.1+1)).take (d.2-d.1-1)
noncomputable def flag (w : List R) (d : Nat × Nat) := decide (sign (K (middle w d)))
end Arcs
end
section
open Lean.Grind Cuts
open scoped Classical
namespace Entries
def valid (n : Nat) (r : Bool) (i a : Nat) :=
  i<n ∧ 2≤a ∧ a+2≤n ∧ (if r then a=2 else i+a<n)
end Entries
end
section
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
namespace Span
abbrev D := Nat × Nat
abbrev Slot := Bool × Nat × Nat
def proper (n : Nat) (e : D) := Frieze.diagonal n e.1 e.2
def family (n : Nat) (S : List D) := S.Nodup ∧ ∀ e ∈ S, proper n e
def d (n i : Nat) : D := if i+3<n then (i,i+3) else (i+3-n,i)
def three (n : Nat) (e : D) := decide (e.2=e.1+3 ∨ e.1+n=e.2+3)
def start (e : D) := if e.2=e.1+3 then e.1 else e.2
def prev (n i : Nat) := if i=0 then n-1 else i-1
def next (n i : Nat) := if i+1<n then i+1 else 0
def pick (n : Nat) (S : List D) (i : Nat) := S.contains (d n i)
def listed (n : Nat) (S : List D) (i : Nat) := pick n S i || pick n S (prev n i)
def entering (n : Nat) (S : List D) (i : Nat) := pick n S i && !pick n S (prev n i)
def r (n : Nat) (S : List D) := ((List.range n).filter (entering n S)).length
def L (n : Nat) (S : List D) := 2*S.length+r n S
def returns (n : Nat) (S : List D) := (List.range n).filter (listed n S)
def cut (e : D) : Slot := (false,e.1,e.2-e.1)
def back (i : Nat) : Slot := (true,i,2)
def bank (n : Nat) (S : List D) := S.map cut ++ (returns n S).map back
def allowed (n : Nat) (t : Slot) := valid n t.1 t.2.1 t.2.2
end Span
end
section
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span
namespace Reading
variable {R : Type} [Field R]
noncomputable def sees (x : Frame R) (t : Slot) (w : List R) :=
  event x t.1 t.2.1 (t.2.1+t.2.2) w
noncomputable def ordinary (x : Frame R) (e : D) := link x false e.1 e.2
end Reading
end
section
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span
namespace Windows
def points (n : Nat) (S : List D) :=
  (List.range n).filter (fun i => S.any (fun e => decide (i=e.1 ∨ i=e.2)))
def m (n : Nat) (S : List D) := (points n S).length
def long (n : Nat) (t : Slot) := decide (t.1=false ∧ 10≤t.2.2 ∧ t.2.2+10≤n)
def close (n i j : Nat) : Prop :=
  (i≤j+4 ∧ j≤i+4) ∨ i+n≤j+4 ∨ j+n≤i+4
noncomputable def near (n : Nat) (t u : Slot) := decide (
  close n t.2.1 u.2.1 ∨ close n t.2.1 (u.2.1+u.2.2) ∨
  close n (t.2.1+t.2.2) u.2.1 ∨ close n (t.2.1+t.2.2) (u.2.1+u.2.2))
def around (n i : Nat) := ((List.range 9).map (fun t => (i+(n-4)+t)%n))
def window (n : Nat) (t : Slot) := around n t.2.1 ++ around n (t.2.1+t.2.2)
end Windows
end
section
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
namespace Exclude
variable {R : Type} [Field R]
noncomputable def noneOf (x : Frame R) (J : List Slot) (w : List R) :=
  !(J.any (fun t => sees x t w))
noncomputable def avoid (S : List D) (w : List R) := !S.any (Arcs.flag w)
noncomputable def both (x : Frame R) (t : Slot) (J : List Slot) (w : List R) :=
  sees x t w && noneOf x J w
variable (l : List R) (n : Nat)
noncomputable def diff (x : Frame R) (t : Slot) (J : List Slot) :=
  (l.length:Int)^2*(count l n*number l n (both x t J)-number l n (sees x t)*number l n (noneOf x J))
end Exclude
end
section
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Exclude
namespace Expense
def price (n : Nat) (S : List D) (C : Int) (t : Slot) :=
  if long n t then C+146016*(m n S:Int) else 12168*(S.length:Int)
def sorted (n : Nat) (J : List Slot) :=
  J.Pairwise (fun t u => long n t=true → long n u=true)
variable {R : Type} [Field R] (l : List R) (n : Nat) (x : Frame R)
def distant (C : Int) :=
  ∀ t J, allowed n t → long n t=true →
    (∀ u ∈ J, allowed n u ∧ long n u=true ∧ Windows.near n t u=false) →
    Sizes.near (diff l n x t J) (C*(count l n)^2)
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
    (hn : 7≤n) (S : List D) (f : family n S)
end Expense
end
section
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Expense
namespace Charges
def schedule (n : Nat) (S : List D) :=
  (bank n S).filter (fun t => !long n t) ++ (bank n S).filter (long n)
end Charges
end
section
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Expense Exclude Charges
namespace Telescope
variable {R : Type} [Field R] (l : List R) (n : Nat) (x : Frame R)
noncomputable def product (J : List Slot) :=
  (J.map (fun t => count l n-number l n (sees x t))).prod
noncomputable def error (J : List Slot) :=
  (l.length:Int)^2*(count l n*product l n x J-(count l n)^J.length*number l n (noneOf x J))
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
    (hn : 7≤n) (S : List D) (f : family n S) (C : Int) (hC : 0≤C) (far : distant l n x C)
end Telescope
end
section
open Lean.Grind Cuts Sieve Farey
open scoped Classical
namespace Vertices
variable {R : Type} [Field R]
noncomputable def reps (V : List (Frame R)) :=
  ∀ x, total V (fun z => hit (z==x))=1
end Vertices
end
section
open Lean.Grind Cuts Sieve Farey
open scoped Classical
namespace Regular
variable {R : Type} [Field R]
noncomputable def A (x y : Frame R) := hit (edge x y)
end Regular
end
section
open Lean.Grind Cuts Sieve Farey
open scoped Classical
namespace Kernel
variable {R : Type} [Field R] (l : List R)
noncomputable def pathsOf (n : Nat) (x y : Frame R) := Mixing.walks (nb l) edge y (n-1) x
def base (x : Frame R) (t : R) : Frame R :=
  ⟨x.x,(stepV x t).x,Farey.turn _ _⟩
end Kernel
end
section
-- History
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
namespace History
variable {R : Type} [Field R]
abbrev H (R : Type) [Field R] := Nat → Frame R
def path (x : Frame R) (w : List R) : H R := fun i => run x (w.take i)
def cons (x : Frame R) (g : H R) : H R
  | 0 => x
  | i+1 => g i
def join (n : Nat) (g h : H R) : H R := fun i => if i<n then g i else h (i-n)
def respect (f : H R → Int) :=
  ∀ g h : H R, (∀ i, same (g i).x (h i).x) → f g=f h
noncomputable def walk (V : List (Frame R)) (x : Frame R) : Nat → (H R → Int) → Int
  | 0, f => f (fun _ => x)
  | n+1, f => total V (fun y => A x y*walk V y n (fun g => f (cons x g)))
theorem at_zero (V : List (Frame R)) (x : Frame R) (n : Nat) (f g : H R → Int)
    (h : ∀ u : H R, u 0=x → f u=g u) : walk V x n f=walk V x n g := by sorry
theorem stable (V : List (Frame R)) (n : Nat) (f g : H R → Int)
    (h : ∀ u v : H R, (∀ i, same (u i).x (v i).x) → f u=g v) (x y : Frame R)
    (r : same x.x y.x) : walk V x n f=walk V y n g := by sorry
theorem split (V : List (Frame R)) (x : Frame R) (a b : Nat) (f : H R → Int) :
    walk V x (a+b) f=walk V x a (fun g => walk V (g a) b (fun h => f (join a g h))) := by sorry
theorem unfold_raw (V : List (Frame R)) (hV : reps V) (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (x : Frame R) (n : Nat) (f : H R → Int) (hf : respect f) :
    total (alphabet l n) (fun w => f (path x w))=walk V x n f := by sorry
end History
end
section
-- FoldWalk
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History
namespace FoldWalk
variable {R : Type} [Field R] (V : List (Frame R))
theorem scale (x : Frame R) (n : Nat) (a : Int) (f : H R → Int) :
    walk V x n (fun g => a*f g)=a*walk V x n f := by sorry
theorem exchange {B : Type} (J : List B) (x : Frame R) (n : Nat) (f : H R → B → Int) :
    walk V x n (fun g => total J (f g))=total J (fun b => walk V x n (fun g => f g b)) := by sorry
theorem linear (x : Frame R) (n : Nat) (a b : Int) (f g : H R → Int) :
    walk V x n (fun u => a*f u-b*g u)=a*walk V x n f-b*walk V x n g := by sorry
theorem mono (x : Frame R) (n : Nat) (f g : H R → Int)
    (h : ∀ u, f u≤g u) : walk V x n f≤walk V x n g := by sorry
variable (hV : reps V) (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include hV nd full odd
theorem endpoint (x : Frame R) (n : Nat) (f : Frame R → Int) :
    walk V x (n+1) (fun g => f (g (n+1)))=total V (fun y => Kernel.pathsOf l (n+1) x y*f y) := by sorry
end FoldWalk
end
section
-- Closing
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History
namespace Closing
variable {R : Type} [Field R]
theorem last (x : Frame R) (w : List R) (n : Nat) (hn : 1≤n) (len : w.length=n) :
    bot (mat (run x w))=(path x w (n-1)).x ∧ edge (path x w n) (path x w (n-1))=true := by sorry
noncomputable def hasEdge (x : Frame R) (t : R) (n : Nat) (f : H R → Int) (g : H R) :=
  f g * hit (g n==x) * hit (stepV x t==g (n-1))
theorem tag (x : Frame R) (t : R) (w : List R) (n : Nat) (hn : 1≤n) (len : w.length=n)
    (f : H R → Int) :
    f (path (Kernel.base x t) w)*hit (decide (solution w)) =
      hasEdge x t n f (path (Kernel.base x t) w) := by sorry
theorem stable (x : Frame R) (t : R) (n : Nat) (f : H R → Int) (hf : History.respect f) :
    History.respect (hasEdge x t n f) := by sorry
variable (V : List (Frame R)) (hV : reps V) (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
include hV nd full
theorem anchored_sum (x : Frame R) (t : R) (n : Nat) (hn : 1≤n)
    (f : H R → Int) (hf : History.respect f) :
    weigh l n (fun w => f (path (Kernel.base x t) w)) =
      total (alphabet l n) (fun w => hasEdge x t n f (path x w)) := by sorry
end Closing
end
section
-- Unpin
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History Closing
namespace Unpin
variable {R : Type} [Field R]
noncomputable def trace (V : List (Frame R)) (n : Nat) (f : H R → Int) :=
  total V (fun x => walk V x n (fun g => f g*hit (g n==x)))
theorem stable (n : Nat) (x : Frame R) (f : H R → Int) (hf : History.respect f) :
    History.respect (fun g => f g*hit (g n==x)) := by sorry
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
include nd full
theorem forget (x : Frame R) (n : Nat) (hn : 1≤n) (w : List R) (len : w.length=n)
    (f : H R → Int) :
    total l (fun t => hasEdge x t n f (path x w))=f (path x w)*hit (path x w n==x) := by sorry
variable (V : List (Frame R)) (hV : reps V)
include hV
theorem original (n : Nat) (hn : 1≤n) (f : H R → Int) (hf : History.respect f)
    (M : Int) (hm : ∀ y : Frame R, weigh l n (fun w => f (path y w))=M) :
    (V.length:Int)*((l.length:Int)*M)=trace V n f := by sorry
end Unpin
end
section
-- OffsetView
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History
namespace OffsetView
def origin (n i : Nat) := if 5≤i then i-5 else i+n-5
def idx (n k u : Nat) := if k≤u then u-k else u+n-k
def left (t : Slot) := t.2.1
def right (t : Slot) := t.2.1+t.2.2
def good (n : Nat) (t : Slot) := allowed n t ∧ long n t=true
def off (n : Nat) (t : Slot) (J : List Slot) :=
    ∀ u ∈ J, good n u ∧ Windows.near n t u=false
def visible (b q : Nat) :=
  (q=0 ∨ 10≤q) ∧ (q≤10+b ∨ 20+b≤q)
theorem place (n k u : Nat) (hk : k<n) (hu : u<n) :
    idx n k u<n ∧ (k+idx n k u=u ∨ k+idx n k u=u+n) := by sorry
theorem data (n : Nat) (t : Slot) (g : good n t) :
    t.1=false ∧ right t<n ∧ left t+10≤right t ∧ right t+10≤left t+n ∧
    origin n (left t)<n ∧ idx n (origin n (left t)) (left t)=5 ∧
    idx n (origin n (left t)) (right t)=5+t.2.2 := by sorry
theorem outside (n : Nat) (t : Slot) (h : good n t) (u : Nat) (hu : u<n)
    (a : ¬close n (left t) u) (c : ¬close n (right t) u) :
    visible (t.2.2-10) (idx n (origin n (left t)) u) := by sorry
theorem ends (n : Nat) (t : Slot) (h : good n t) (J : List Slot) (p : off n t J)
    (u : Slot) (m : u ∈ J) :
    visible (t.2.2-10) (idx n (origin n (left t)) (left u)) ∧
    visible (t.2.2-10) (idx n (origin n (left t)) (right u)) := by sorry
end OffsetView
end
section
-- Expose
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History OffsetView
namespace Expose
variable {R : Type} [Field R]
noncomputable def test (n k : Nat) (u : Slot) (g : H R) :=
  edge (g (idx n k (left u))) (g (idx n k (right u)))
noncomputable def clearOf (n k : Nat) (J : List Slot) (g : H R) :=
  !J.any (fun u => test n k u g)
def fixed (b : Nat) (f : H R → Int) :=
  ∀ g h : H R, (∀ i, visible b i → g i=h i) → f g=f h
theorem ext (n k : Nat) (J : List Slot) (g h : H R)
    (e : ∀ u ∈ J, test n k u g=test n k u h) :
    clearOf n k J g=clearOf n k J h := by sorry
theorem support (n : Nat) (t : Slot) (v : good n t) (J : List Slot) (h : off n t J) :
    fixed (R:=R) (t.2.2-10) (fun g => hit (clearOf n (origin n (left t)) J g)) := by sorry
theorem stable (n k : Nat) (J : List Slot) :
    History.respect (R:=R) (fun g => hit (clearOf n k J g)) := by sorry
theorem view (x : Frame R) (w : List R) (sw : solution w) (n k u : Nat)
    (len : w.length=n) (hk : k<n) (hu : u<n) :
    same (path (visit x w k) (ArcCounts.shift w k) (idx n k u)).x (vertex x w u).x := by sorry
theorem raw (x y : Frame R) (w : List R) (sw : solution w) (n k : Nat)
    (len : w.length=n) (hk : k<n) (u : Slot) (h : good n u) :
    test n k u (path y (ArcCounts.shift w k))=sees x u w := by sorry
end Expose
end
section
-- FrameLaw
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History OffsetView
namespace FrameLaw
variable {R : Type} [Field R]
noncomputable def center (b : Nat) (g : H R) := A (g 5) (g (15+b))
theorem weighted (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (V : List (Frame R)) (hV : reps V)
    (n k : Nat) (hk : k<n) (f : H R → Int) (hf : History.respect f)
    (B : List R → Bool) (e : ∀ y w, w.length=n → solution w →
      f (path y (ArcCounts.shift w k))=hit (B w)) :
    (V.length:Int)*((l.length:Int)*number l n B)=Unpin.trace V n f := by sorry
theorem original (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (V : List (Frame R)) (hV : reps V)
    (x : Frame R) (n : Nat) (t : Slot) (v : good n t) (J : List Slot) (h : off n t J) :
    let f : H R → Int := fun g => hit (Expose.clearOf n (origin n (left t)) J g)
    Expose.fixed (t.2.2-10) f ∧ (∀ g, 0≤f g) ∧
    (V.length:Int)*((l.length:Int)*number l n (Exclude.noneOf x J))=Unpin.trace V n f ∧
    (V.length:Int)*((l.length:Int)*number l n (Exclude.both x t J))=
      Unpin.trace V n (fun g => center (t.2.2-10) g*f g) := by sorry
end FrameLaw
end
section
-- Ten
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History
namespace Ten
variable {R : Type} [Field R]
noncomputable def weight (l : List R) (x y z : Frame R) :=
  Kernel.pathsOf l 5 x z*Kernel.pathsOf l 5 z y
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (V : List (Frame R)) (hV : reps V)
include nd full odd hV
theorem original (x : Frame R) (f : H R → Int) (F : Frame R → Frame R → Int)
    (h : ∀ g : H R, g 0=x → f g=F (g 10) (g 5)) :
    walk V x 10 f=total V (fun y => total V (fun z => weight l x y z*F y z)) := by sorry
theorem mass (x y : Frame R) : total V (weight l x y)=Kernel.pathsOf l 10 x y := by sorry
end Ten
end
section
-- Boundary
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History OffsetView
namespace Boundary
variable {R : Type} [Field R]
def assemble (b : Nat) (g u h w : H R) := join 10 g (join b u (join 10 h w))
def span (b d : Nat) := 10+(b+(10+d))
noncomputable def outside (x : Frame R) (b d : Nat) (f : H R → Int) (u w : H R) :=
  f (assemble b (fun _ => x) u (fun _ => u b) w) * hit (w d==x)
def observation (b : Nat) (F : Frame R → Frame R → Int) (f : H R → Int) (g : H R) :=
  F (g 5) (g (15+b)) * f g
theorem visible_eq (b : Nat) (g u h w : H R) (x : Frame R) (a : g 0=x) (c : h 0=u b)
    (i : Nat) (v : visible b i) :
    assemble b g u h w i=assemble b (fun _ => x) u (fun _ => u b) w i := by sorry
theorem centers (b d : Nat) (g u h w : H R) :
    assemble b g u h w 5=g 5 ∧ assemble b g u h w (15+b)=h 5 ∧
      assemble b g u h w (span b d)=w d := by sorry
theorem reading (b d : Nat) (x : Frame R) (f : H R → Int) (hf : Expose.fixed b f)
    (F : Frame R → Frame R → Int) (g u h w : H R) (a : g 0=x) (c : h 0=u b) :
    observation b F f (assemble b g u h w) * hit (assemble b g u h w (span b d)==x)=
      F (g 5) (h 5)*outside x b d f u w := by sorry
end Boundary
end
section
-- Blocks
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History Boundary
namespace Blocks
variable {R : Type} [Field R] (l : List R) (V : List (Frame R))
noncomputable def endSum (x : Frame R) (b d : Nat) (f : H R → Int) (u : H R) (v : Frame R) :=
  walk V v d (outside x b d f u)
noncomputable def second (x : Frame R) (b d : Nat) (f : H R → Int)
    (F : Frame R → Frame R → Int) (z : Frame R) (u : H R) :=
  total V (fun v => total V (fun w => Ten.weight l (u b) v w*
    (F z w*endSum V x b d f u v)))
noncomputable def splitTrace (b d : Nat) (f : H R → Int) (F : Frame R → Frame R → Int) :=
  total V (fun x => total V (fun y => total V (fun z =>
    Ten.weight l x y z*walk V y b (second l V x b d f F z))))
variable (hV : reps V) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include hV nd full odd
theorem tail (x : Frame R) (b d : Nat) (f : H R → Int) (hf : Expose.fixed b f)
    (F : Frame R → Frame R → Int) (g : H R) (a : g 0=x) (u : H R) :
    walk V (u b) (10+d) (fun h => observation b F f (join 10 g (join b u h)) *
      hit (join 10 g (join b u h) (span b d)==x))=second l V x b d f F (g 5) u := by sorry
theorem original (b d : Nat) (f : H R → Int) (hf : Expose.fixed b f)
    (F : Frame R → Frame R → Int) :
    Unpin.trace V (span b d) (observation b F f)=splitTrace l V b d f F := by sorry
end Blocks
end
section
-- Bridges
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History Boundary Blocks
namespace Bridges
variable {R : Type} [Field R] (l : List R) (V : List (Frame R))
noncomputable def sum (F : Frame R → Frame R → Int) (x y u v : Frame R) :=
  total V (fun z => total V (fun w => (Ten.weight l x y z*Ten.weight l u v w)*F z w))
noncomputable def integrate (b d : Nat) (f : H R → Int)
    (G : Frame R → Frame R → Frame R → Frame R → Int) :=
  total V (fun x => total V (fun y => walk V y b (fun u =>
    total V (fun v => G x y (u b) v*endSum V x b d f u v))))
theorem first (x y : Frame R) (b d : Nat) (f : H R → Int)
    (F : Frame R → Frame R → Int) (u : H R) :
    total V (fun z => Ten.weight l x y z*second l V x b d f F z u) =
      total V (fun v => sum l V F x y (u b) v*endSum V x b d f u v) := by sorry
theorem contracted (b d : Nat) (f : H R → Int) (F : Frame R → Frame R → Int) :
    splitTrace l V b d f F=integrate V b d f (sum l V F) := by sorry
variable (hV : reps V) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include hV nd full odd
theorem original (b d : Nat) (f : H R → Int) (hf : Expose.fixed b f)
    (F : Frame R → Frame R → Int) :
    Unpin.trace V (span b d) (observation b F f)=integrate V b d f (sum l V F) := by sorry
theorem completions (x y u v : Frame R) :
    sum l V (fun _ _ => 1) x y u v=Kernel.pathsOf l 10 x y*Kernel.pathsOf l 10 u v := by sorry
end Bridges
end
section
-- Envelopes
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
namespace Envelopes
def band (a b c : Int) := 0≤a ∧ a≤b ∧ b≤c
theorem mul {a b c d e f : Int} (h : band a b c) (k : band d e f) :
    band (a*d) (b*e) (c*f) := by sorry
theorem add {a b c d e f : Int} (h : band a b c) (k : band d e f) :
    band (a+d) (b+e) (c+f) := by sorry
theorem sum {X : Type} (J : List X) (a b c : Int) (w f : X → Int)
    (h : ∀ z, band (a*w z) (b*f z) (c*w z)) :
    band (a*total J w) (b*total J f) (c*total J w) := by sorry
def lo (p : Int) := (p-2)*p^4
def hi (p : Int) := (p+2)*p^4
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) (V : List (Frame R)) (hV : reps V)
include nd full odd hp hV
theorem five (x y : Frame R) : band (lo l.length) ((V.length:Int)*Kernel.pathsOf l 5 x y) (hi l.length) := by sorry
theorem bridge (x y z : Frame R) :
    band (lo l.length^2) ((V.length:Int)^2*Ten.weight l x y z) (hi l.length^2) := by sorry
theorem all (x y u v : Frame R) (f : Frame R → Frame R → Int) (h : ∀ z w, 0≤f z w) :
    let r := total V (fun z => total V (f z))
    band (lo l.length^4*r) ((V.length:Int)^4*Bridges.sum l V f x y u v) (hi l.length^4*r) := by sorry
end Envelopes
end
section
-- WindowBounds
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open Envelopes
namespace WindowBounds
theorem range (p : Int) (hp : 3≤p) :
    p*(hi p^4-lo p^4)≤1872*lo p^4 ∧ p*(hi p^2-lo p^2)≤72*lo p^2 := by sorry
theorem facts (p v : Int) (h : 3≤p) (e : 2*v=p^2-1) :
    1≤v ∧ p^2≤3*v ∧ p≤v := by sorry
theorem cancel {k a b : Int} (hk : 0<k) (h : Sizes.near (k*a) (k*b)) : Sizes.near a b := by sorry
theorem compare (p v a c d j : Int) (hp : 3≤p) (e : 2*v=p^2-1) (ha : 0≤a)
    (h : p*(c-a)≤1872*a) (db : band (a*(v*v)) d (c*(v*v)))
    (jb : band (a*(p*v)) j (c*(p*v))) : Sizes.near (p*(p*j-2*d)) (5617*d) := by sorry
end WindowBounds
end
section
-- Centers
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open Envelopes WindowBounds
namespace Centers
theorem one (p v a c d j : Int) (hp : 3≤p) (hv : 1≤v)
    (h : p*(c-a)≤72*a) (db : band (a*v) d (c*v)) (jb : band a j c) :
    Sizes.near (p*(v*j-d)) (72*d) := by sorry
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) (V : List (Frame R)) (hV : reps V)
include nd full odd hp hV
theorem single (x y z : Frame R) :
    let p : Int := l.length
    let v : Int := V.length
    let d := Kernel.pathsOf l 10 x y
    0<d ∧ Sizes.near (p*(v*Ten.weight l x y z-d)) (72*d) := by sorry
theorem pair (x y u v : Frame R) :
    let p : Int := l.length
    let d := Bridges.sum l V (fun _ _ => 1) x y u v
    let j := Bridges.sum l V A x y u v
    Sizes.near (p*(p*j-2*d)) (5617*d) := by sorry
end Centers
end
section
-- IntegrateFar
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History Boundary Blocks Bridges
namespace IntegrateFar
variable {R : Type} [Field R] (V : List (Frame R))
theorem end_pos (x : Frame R) (b d : Nat) (f : H R → Int) (h : ∀ g, 0≤f g)
    (u : H R) (v : Frame R) : 0≤endSum V x b d f u v := by sorry
theorem mono (b d : Nat) (f : H R → Int) (h : ∀ g, 0≤f g)
    (F G : Frame R → Frame R → Frame R → Frame R → Int)
    (t : ∀ x y u v, F x y u v≤G x y u v) :
    integrate V b d f F≤integrate V b d f G := by sorry
theorem linear (b d : Nat) (f : H R → Int) (p q : Int)
    (F G : Frame R → Frame R → Frame R → Frame R → Int) :
    integrate V b d f (fun x y u v => p*F x y u v-q*G x y u v)=
      p*integrate V b d f F-q*integrate V b d f G := by sorry
theorem compare (b d : Nat) (f : H R → Int) (h : ∀ g, 0≤f g) (p : Int)
    (F G : Frame R → Frame R → Frame R → Frame R → Int)
    (t : ∀ x y u v, Sizes.near (p*(p*F x y u v-2*G x y u v)) (5617*G x y u v)) :
    Sizes.near (p*(p*integrate V b d f F-2*integrate V b d f G)) (5617*integrate V b d f G) := by sorry
end IntegrateFar
end
section
-- Far
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History Boundary Blocks Bridges OffsetView
namespace Far
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem trace (V : List (Frame R)) (hV : reps V) (b d : Nat) (f : H R → Int)
    (hf : Expose.fixed b f) (pos : ∀ g, 0≤f g) :
    let p : Int := l.length
    let main := Unpin.trace V (span b d) (fun g => FrameLaw.center b g*f g)
    let all := Unpin.trace V (span b d) f
    Sizes.near (p*(p*main-2*all)) (5617*all) := by sorry
theorem average (x : Frame R) (n : Nat) (t : Slot) (v : good n t) (J : List Slot) (h : off n t J) :
    let p : Int := l.length
    let M := number l n (Exclude.both x t J)
    let N := number l n (Exclude.noneOf x J)
    Sizes.near (p*(p*M-2*N)) (5617*N) := by sorry
theorem marginal (x : Frame R) (n : Nat) (t : Slot) (v : good n t) :
    let p : Int := l.length
    Sizes.near (p*(p*number l n (sees x t)-2*count l n)) (120*count l n) := by sorry
end Far
end
section
-- Distant
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open OffsetView Exclude
namespace Distant
theorem subtract (p T M N j : Int) (h : 0≤N ∧ N≤T)
    (a : Sizes.near (p*(p*j-2*N)) (5617*N)) (b : Sizes.near (p*(p*M-2*T)) (120*T)) :
    Sizes.near (p^2*(T*j-M*N)) (5737*T^2) := by sorry
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) (x : Frame R) (n : Nat)
include nd full odd hp
theorem original : Expense.distant l n x 5737 := by sorry
theorem product (hn : 7≤n) (S : List D) (f : family n S) :
    let J := Charges.schedule n S
    let T := count l n
    Sizes.near ((l.length:Int)^2*(T*Telescope.product l n x J-T^J.length*number l n (avoid S)))
      (722955*(m n S:Int)*(S.length:Int)*T^(J.length+1)) := by sorry
end Distant
end
section
-- WindowLaw
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History Boundary Blocks
namespace WindowLaw
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) (V : List (Frame R)) (hV : reps V)
include nd full odd hp hV
theorem fraction (x y u w : Frame R) :
    let p : Int := l.length
    let v : Int := V.length
    let d := Bridges.sum l V (fun _ _ => 1) x y u w
    let j := Bridges.sum l V A x y u w
    0<d ∧ Sizes.near (p^2*(v*j-p*d)) (5618*v*d) := by sorry
theorem original (b d : Nat) (f : H R → Int) (hf : Expose.fixed b f) :
    (∀ F : Frame R → Frame R → Int,
      Unpin.trace V (span b d) (observation b F f) =
        Bridges.integrate V b d f (Bridges.sum l V F)) ∧
    (∀ x y u w : Frame R,
      Bridges.sum l V (fun _ _ => 1) x y u w=Kernel.pathsOf l 10 x y*Kernel.pathsOf l 10 u w) ∧
    (∀ x y z : Frame R, 0<Kernel.pathsOf l 10 x y ∧ Sizes.near
      ((l.length:Int)*((V.length:Int)*Ten.weight l x y z-Kernel.pathsOf l 10 x y))
      (72*Kernel.pathsOf l 10 x y)) ∧
    (∀ x y u w : Frame R,
      let D := Bridges.sum l V (fun _ _ => 1) x y u w
      let M := Bridges.sum l V A x y u w
      0<D ∧ Sizes.near ((l.length:Int)^2*((V.length:Int)*M-(l.length:Int)*D))
        (5618*(V.length:Int)*D)) := by sorry
end WindowLaw
end
