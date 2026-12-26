module
public import Std
@[expose] public section
section
-- Cuts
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
def turn (w : List R) (rev : Bool) (k : Nat) :=
  let u := if rev then w.reverse else w
  u.drop k ++ u.take k
def reducible (w : List R) : Prop :=
  ∃ (rev : Bool) (k : Nat) (a b : List R) (u v x y : R), a ≠ [] ∧ b ≠ [] ∧
    turn w rev k = (u+y) :: (a ++ (v+x) :: b) ∧ solution (x :: (b ++ [y]))
def cut (w : List R) (rev : Bool) (k r : Nat) :=
  1 ≤ r ∧ r+3 ≤ w.length ∧ sign (K ((turn w rev k).drop (w.length-r)))
end Cuts
end
section
-- Projection
open Lean.Grind
namespace Cuts
open scoped Fin.IntCast
variable {p : Nat} [NeZero p]
def red (m : Nat) [NeZero m] (w : List Int) := w.map (fun x => (IntCast.intCast x : Fin m))
def liftMat (m : Nat) [NeZero m] (P : Mat Int) : Mat (Fin m) :=
  ⟨IntCast.intCast P.a, IntCast.intCast P.b, IntCast.intCast P.c, IntCast.intCast P.d⟩
end Cuts
end
section
-- Geometry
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
-- Walk
open Lean.Grind
namespace Cuts
variable {R : Type} [CommRing R]
def flip (z : R × R) := (-z.1,-z.2)
def same (v w : R × R) := v = w ∨ v = flip w
def agrees (P Q : Mat R) := same (top P) (top Q) ∧ same (bot P) (bot Q)
def appendV (P : Mat R) (z : R × R) : Mat R := ⟨z.1,z.2,P.a,P.b⟩
def nextFrame (P : Mat R) (x : R) := mul (step x) P
def walks (P : Mat R) : List (R × R) → Prop
  | [] => True
  | z :: zs => sign (cross (top P) z) ∧ walks (appendV P z) zs
def lastFrame (P : Mat R) : List (R × R) → Mat R
  | [] => P
  | z :: zs => lastFrame (appendV P z) zs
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
-- Sieve
namespace Sieve
variable {α β D : Type}
def total (l : List α) (f : α → Int) := (l.map f).sum
def hit (b : Bool) : Int := if b then 1 else 0
def subsets : List D → List (List D)
  | [] => [[]]
  | x :: t => subsets t ++ (subsets t).map (x :: ·)
def alt (s : List D) : Int := (-1 : Int)^s.length
def obstruct (d : List D) (a b : D → Bool) :=
  hit (d.any b && !(d.any fun x => a x && b x))
end Sieve
end
section
-- Mixing
open Sieve
namespace Mixing
variable {X : Type}
def walks (N : X → List X) (e : X → X → Bool) (y : X) : Nat → X → Int
  | 0 => fun x => hit (e x y)
  | k+1 => fun x => total (N x) (walks N e y k)
structure Laws [BEq X] (N : X → List X) (e d : X → X → Bool) (p : Int) : Prop where
  degree : ∀ x, ((N x).length : Int) = p
  common : ∀ x y, walks N e y 1 x =
    p * hit (x == y) + 2*(1-hit (d x y))
  lines : ∀ x y, total (N x) (fun z => hit (d z y)) = 1-hit (d x y)
  single : ∀ x y, total (N x) (fun z => hit (z == y)) = hit (e x y)
variable {N : X → List X} {e d : X → X → Bool} {p : Int}
variable [BEq X] (h : Laws N e d p)
include h
end Mixing
end
section
-- Farey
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
noncomputable def paths (l : List R) (v : Frame R) (P : Mat R) (n : Nat) :=
  total (alphabet l n) (fun w => hit (decide (agrees (mul (M w) (mat v)) P)))
noncomputable def count (l : List R) (n : Nat) :=
  total (alphabet l n) (fun w => hit (decide (solution w)))
end Totals
end
section
-- Distance
open Lean.Grind Cuts Farey Sieve Mixing
open scoped Classical
namespace Distance
variable {X : Type}
theorem add (l : List X) (f g : X → Int) :
    total l (fun x => f x+g x) = total l f+total l g := by sorry
theorem const (l : List X) (a : Int) : total l (fun _ => a) = a*(l.length:Int) := by sorry
variable [BEq X]
theorem forms {N : X → List X} {e d : X → X → Bool} {p : Int} (h : Laws N e d p) (k : Nat) :
    ∃ a b c r : Int, ∀ x y, Mixing.walks N e y k x =
      a*hit (x==y)+b*hit (e x y)+c*hit (d x y)+r := by sorry
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem invariant (x y x' y' : Frame R) (k : Nat)
    (i : (x==y)=(x'==y')) (a : edge x y=edge x' y') (b : line x y=line x' y') :
    Mixing.walks (nb l) edge y k x=Mixing.walks (nb l) edge y' k x' := by sorry
omit nd full odd in
theorem adjacent (x y : Frame R) (a : sign (cross x.x y.x)) :
    (x==y)=false ∧ edge x y=true ∧ line x y=false := by sorry
theorem at_edge (x y : Frame R) (k : Nat) (a : sign (cross x.x y.x)) :
    Mixing.walks (nb l) edge y k x=Totals.count l (k+2) := by sorry
theorem same_start (x y v : Frame R) (k : Nat) (eq : same x.x y.x) :
    Mixing.walks (nb l) edge v k x=Mixing.walks (nb l) edge v k y := by sorry
end Distance
end
section
-- Splice
open Lean.Grind Cuts Farey Sieve Totals Distance
open scoped Classical
namespace Splice
variable {R : Type} [Field R]
def run (x : Frame R) : List R → Frame R
  | [] => x
  | t::ts => run (stepV x t) ts
theorem matrix (x : Frame R) (w : List R) :
    mat (run x w) = mul (M w) (mat x) := by sorry
theorem congr_total {A : Type} (l : List A) (f g : A → Int)
    (e : ∀ a ∈ l, f a=g a) : total l f=total l g := by sorry
variable (l : List R)
omit [Field R] in
theorem size (k : Nat) (w : List R) (a : w ∈ alphabet l k) : w.length=k := by sorry
omit [Field R] in
theorem split_sum (i j : Nat) (f : List R → Int) :
    total (alphabet l (i+j)) f =
    total (alphabet l i) (fun a => total (alphabet l j) (fun b => f (a++b))) := by sorry
noncomputable def weigh (n : Nat) (f : List R → Int) :=
  total (alphabet l n) (fun w => f w*hit (decide (solution w)))
theorem split (x : Frame R) (i j : Nat) (f : Frame R → Int) :
    weigh l (i+j) (fun w => f (run x (w.take i))) =
    total (alphabet l i) (fun s => f (run x s)*paths l (run x s) (mat x) j) := by sorry
variable (nd : l.Nodup) (full : ∀ t, t ∈ l)
include nd full
theorem ends (x y : Frame R) (k : Nat) :
    total (alphabet l (k+1)) (fun w => hit (run x w==y)) =
      Mixing.walks (nb l) edge y k x := by sorry
variable (odd : (2:R)≠0)
include odd
theorem terminal (u z x : Frame R) (k : Nat) (h : same u.x z.x) :
    paths l u (mat x) (k+2)=paths l z (mat x) (k+2) := by sorry
theorem fixed (x z : Frame R) (a b : Nat) :
    weigh l (a+1+(b+2)) (fun w => hit (run x (w.take (a+1))==z)) =
    Mixing.walks (nb l) edge z a x*paths l z (mat x) (b+2) := by sorry
end Splice
end
section
-- ArcCounts
open Lean.Grind Cuts Farey Sieve Totals Distance Splice
open scoped Classical
namespace ArcCounts
variable {R : Type} [Field R] (l : List R)
def shift (w : List R) (i : Nat) := w.drop i ++ w.take i
theorem rotate (i n : Nat) (hi : i≤n) (f : List R → Int) :
    weigh l n (fun w => f (shift w i))=weigh l n f := by sorry
noncomputable def chord (x : Frame R) (i a : Nat) (w : List R) :=
  hit (edge x (run x ((shift w i).take a)))
noncomputable def back (x : Frame R) (i : Nat) (w : List R) :=
  hit (run x ((shift w i).take 2)==x)
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem first (x : Frame R) (a b : Nat) :
    weigh l (a+1+(b+2)) (fun w => hit (edge x (run x (w.take (a+1))))) =
      count l (a+2)*count l (b+3) := by sorry
theorem diagonal (x : Frame R) (i a b : Nat) (hi : i<a+b) (ha : 2≤a) (hb : 2≤b) :
    weigh l (a+b) (chord x i a)=count l (a+1)*count l (b+1) := by sorry
theorem excursion (x : Frame R) (i n : Nat) (hi : i<n) (hn : 4≤n) :
    weigh l n (back x i)=(l.length:Int)*count l (n-2) := by sorry
end ArcCounts
end
section
-- Around
open Lean.Grind Cuts Farey Sieve Totals Distance Splice ArcCounts
open scoped Classical
namespace Around
variable {R : Type} [Field R]
theorem append (x : Frame R) (u v : List R) :
    run x (u++v)=run (run x u) v := by sorry
theorem entries (x : Frame R) (w : List R) :
    cross x.x (run x w).x= -(M w).b ∧ cross (run x w).x x.u=(M w).a := by sorry
theorem test (x : Frame R) (w : List R) :
    same (run x w).x x.x ↔ (M w).b=0 ∧ sign (M w).a := by sorry
theorem independent (x y : Frame R) (w : List R) :
    edge x (run x w)=edge y (run y w) ∧
    (run x w==x)=(run y w==y) := by sorry
def visit (x : Frame R) (w : List R) (i : Nat) := run x ((w++w).take i)
theorem adjacent (x : Frame R) (w : List R) (i : Nat) (h : i<2*w.length) :
    sign (cross (visit x w i).x (visit x w (i+1)).x) := by sorry
theorem period (x : Frame R) (w : List R) (sol : solution w) (i : Nat) (h : i≤w.length) :
    same (visit x w (w.length+i)).x (visit x w i).x := by sorry
theorem advance (x : Frame R) (w : List R) (i a : Nat) (hi : i≤w.length) (ha : a≤w.length) :
    visit x w (i+a)=run (visit x w i) ((shift w i).take a) := by sorry
theorem interpretation (x : Frame R) (w : List R) (i a : Nat) (hi : i<w.length) (ha : a≤w.length) :
    edge (visit x w i) (visit x w (i+a))=edge x (run x ((shift w i).take a)) ∧
    (visit x w (i+a)==visit x w i)=(run x ((shift w i).take a)==x) := by sorry
theorem forces (x : Frame R) (w : List R) (i : Nat) (hi : i<w.length) (h : 4≤w.length)
    (back : (visit x w (i+3)==visit x w (i+1))=true) :
    edge (visit x w i) (visit x w (i+3))=true ∧
    edge (visit x w (i+1)) (visit x w (i+4))=true := by sorry
end Around
end
section
-- Sizes
open Lean.Grind Cuts Farey Sieve Totals Distance
namespace Sizes
def near (d e : Int) := -e ≤ d ∧ d ≤ e
def main (n : Nat) : Int := if n=4 then 3 else 2
def range (p X a T : Int) :=
  0<X ∧ 0<T ∧ X≤2*T ∧ T≤4*X ∧ near (p*(T-a*X)) (6*X)
theorem long (p X T : Int) (hp : 3≤p) (hx : 0<X)
    (lo : 2*(p-2)*(X*p) ≤ (p^2-1)*T)
    (hi : (p^2-1)*T ≤ 2*(p+2)*(X*p)) : range p X 2 T := by sorry
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem estimate (x : Frame R) (n : Nat) (hn : 3≤n) :
    range (l.length:Int) ((l.length:Int)^(n-3)) (main n) (count l n) := by sorry
end Sizes
end
section
-- Errors
open Lean.Grind Cuts Farey Totals Sizes
namespace Errors
theorem two {p A B T X Y a b : Int} (hp : 3≤p)
    (s : Sizes.range p X a A) (t : Sizes.range p Y b B)
    (u : Sizes.range p (p*(X*Y)) 2 T) (ha : 2≤a) (ka : a≤3) :
    p*(A*B)≤32*T ∧ ∀ c : Int, 0≤c → c≤3 → a*b=2*c →
    near (p*(p*(A*B)-c*T)) (120*T) := by sorry
theorem one {p A T X : Int} (hp : 3≤p) (s : Sizes.range p X 2 A)
    (u : Sizes.range p (X*p^2) 2 T) :
    p*(p*A)≤8*T ∧ near (p*(p*(p*A)-T)) (24*T) := by sorry
def coeff (a b : Nat) : Int := if a=3 ∨ b=3 then 3 else 2
theorem leading (a b : Nat) (le : 7≤a+b) :
    0≤coeff a b ∧ coeff a b≤3 ∧ main (a+1)*main (b+1)=2*coeff a b := by sorry
end Errors
end
section
-- Sample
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
omit [Field R] in
theorem no_repeats (nd : l.Nodup) (n : Nat) : (alphabet l n).Nodup := by sorry
omit [Field R] in
theorem complete (full : ∀ t, t ∈ l) (w : List R) : w ∈ alphabet l w.length := by sorry
theorem sample (nd : l.Nodup) (full : ∀ t, t ∈ l) (n : Nat) :
    (population l n).Nodup ∧ ((population l n).length:Int)=count l n ∧
    ∀ w, w ∈ population l n ↔ w.length=n ∧ solution w := by sorry
theorem measure (n : Nat) (f : List R → Bool) :
    number l n f=weigh l n (fun w => hit (f w)) := by sorry
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem single (x : Frame R) (i a b : Nat) (hi : i<a+b) (ha : 2≤a) (hb : 2≤b) :
    number l (a+b) (E x i a)=count l (a+1)*count l (b+1) := by sorry
theorem returns (x : Frame R) (i n : Nat) (hi : i<n) (hn : 4≤n) :
    number l n (Y x i)=(l.length:Int)*count l (n-2) := by sorry
end Sample
end
section
-- Single
open Lean.Grind Cuts Farey Sieve Totals Splice Around Sample Sizes Errors
namespace Single
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem chord_rate (x : Frame R) (i a b : Nat) (hi : i<a+b) (ha : 2≤a) (hb : 2≤b) :
    let p : Int := l.length
    let t := count l (a+b)
    let u := number l (a+b) (E x i a)
    u=count l (a+1)*count l (b+1) ∧ p*u≤32*t ∧
      (7≤a+b → near (p*(p*u-coeff a b*t)) (120*t)) := by sorry
theorem return_rate (x : Frame R) (i n : Nat) (hi : i<n) (hn : 4≤n) :
    let p : Int := l.length
    let t := count l n
    let u := number l n (Y x i)
    u=p*count l (n-2) ∧ (7≤n → p*u≤8*t ∧ near (p*(p*u-t)) (24*t)) := by sorry
omit hp in
theorem short (x : Frame R) (i : Nat) (hi : i<4) :
    number l 4 (Y x i)=(l.length:Int) ∧ count l 4=3*(l.length:Int)-2 := by sorry
theorem original (x : Frame R) :
    let p : Int := l.length
    (∀ n : Nat, 3≤n → (population l n).Nodup ∧ ((population l n).length:Int)=count l n ∧
      (∀ w, w ∈ population l n ↔ w.length=n ∧ solution w) ∧
      Sizes.range p (p^(n-3)) (main n) (count l n)) ∧
    (∀ i a b : Nat, i<a+b → 2≤a → 2≤b →
      let u := number l (a+b) (E x i a)
      let t := count l (a+b)
      u=count l (a+1)*count l (b+1) ∧ p*u≤32*t ∧
      (7≤a+b → near (p*(p*u-coeff a b*t)) (120*t))) ∧
    (∀ i n : Nat, i<n → 4≤n →
      let u := number l n (Y x i)
      let t := count l n
      u=p*count l (n-2) ∧ (7≤n → p*u≤8*t ∧ near (p*(p*u-t)) (24*t))) ∧
    (∀ i : Nat, i<4 → number l 4 (Y x i)=p ∧ count l 4=3*p-2) ∧
    ∀ w : List R, solution w → 4≤w.length → ∀ i : Nat, i<w.length →
      same (visit x w (w.length+i)).x (visit x w i).x ∧
      (Y x (i+1) w=true → E x i 3 w=true ∧ E x (i+1) 3 w=true) := by sorry
end Single
end
section
-- WalkSample
open Lean.Grind Cuts Farey Sieve Totals Splice Around Sample Sizes Errors
namespace WalkSample
variable {R : Type} [Field R]
theorem positions (x : Frame R) (w : List R) (z : List (R × R))
    (f : follows (mat x) w z) (i : Nat) (hi : i<z.length) :
    same (run x (w.take (i+1))).x z[i] := by sorry
theorem arbitrary (v u : R × R) (e : sign (cross v u)) :
    ∃ x : Frame R, x.x=u ∧ same (bot (mat x)) v := by sorry
theorem original (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (x : Frame R) (n : Nat) :
    (∀ w ∈ population l n, ∃ z, follows (mat x) w z ∧ closed (mat x) z ∧ z.length=n ∧
        ∀ t, follows (mat x) w t ↔ Cuts.equiv z t) ∧
    (∀ z, closed (mat x) z → z.length=n →
        ∃ w ∈ population l n, follows (mat x) w z ∧
          (∀ v, follows (mat x) v z → w=v) ∧
          (∀ i : Nat, ∀ h : i<z.length, same (visit x w (i+1)).x z[i])) ∧
    (∀ u v : R × R, sign (cross u v) → ∃ y : Frame R, y.x=v ∧ same (bot (mat y)) u) ∧
    ∀ y : Frame R, ∀ w ∈ population l n, ∀ i a : Nat, i<n → a≤n →
      E x i a w=E y i a w ∧
      (visit x w (i+a)==visit x w i)=(visit y w (i+a)==visit y w i) := by sorry
theorem upper (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) (k : Nat) (x y : Frame R) :
    0 ≤ Mixing.walks (nb l) edge y (k+2) x ∧
    Mixing.walks (nb l) edge y (k+2) x ≤ 3*(l.length:Int)^(k+1) := by sorry
end WalkSample
end
