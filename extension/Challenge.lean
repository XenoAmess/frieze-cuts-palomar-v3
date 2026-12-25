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
-- Profiles
open Sieve Cuts
namespace Profiles
abbrev D := Bool × Nat × Nat
def tests (n : Nat) : List D :=
  [false,true].flatMap fun b =>
    (List.range (n+1)).flatMap fun k => (List.range (n+1)).map fun r => (b,k,r)
def profile (m : Nat) [NeZero m] (w : List Int) (d : D) : Bool :=
  let v := red m w
  let x := K ((turn v d.1 d.2.1).drop (v.length-d.2.2))
  decide (1 ≤ d.2.2 ∧ d.2.2+3 ≤ v.length ∧ (x = 1 ∨ x = -1))
end Profiles
end
section
-- Frieze
open Lean.Grind
open scoped Classical
namespace Frieze
def diagonal (n i j : Nat) : Prop :=
  i + 1 < j ∧ j < n ∧ j + 1 < n + i
end Frieze
end
section
-- Strata
open Lean.Grind Cuts
open scoped Classical
namespace Strata
open scoped Fin.IntCast
variable {X Y : Type}
def cart (l : List X) (r : List Y) :=
  l.flatMap (fun a => r.map (fun b => (a,b)))
theorem cart_mem (l : List X) (r : List Y) (a : X) (b : Y) : (a,b) ∈ cart l r ↔ a ∈ l ∧ b ∈ r := by sorry
theorem cart_size (l : List X) (r : List Y) : (cart l r).length = l.length * r.length := by sorry
theorem nodup_map (f : X → Y) (l : List X) (nd : l.Nodup) (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by sorry
theorem cart_nd (l : List X) (r : List Y) (hl : l.Nodup) (hr : r.Nodup) : (cart l r).Nodup := by sorry
def words (m : Nat) : Nat → List (List (Fin m))
  | 0 => [[]]
  | n+1 => (cart (List.finRange m) (words m n)).map (fun a => a.1::a.2)
theorem words_nd (m n : Nat) : (words m n).Nodup := by sorry
theorem words_mem (m n : Nat) (w : List (Fin m)) : w ∈ words m n ↔ w.length = n := by sorry
noncomputable def solutions (m n : Nat) [NeZero m] :=
  (words m n).filter (fun w => decide (solution w))
theorem sol_mem (m n : Nat) [NeZero m] (w : List (Fin m)) : w ∈ solutions m n ↔ w.length = n ∧ solution w := by sorry
theorem sol_nd (m n : Nat) [NeZero m] : (solutions m n).Nodup := by sorry
variable {p : Nat} [NeZero p]
def integral (w : List (Fin p)) : List Int := w.map (fun a => (a.val : Int))
theorem cast_nat (m : Nat) [NeZero m] (z : Nat) : (IntCast.intCast (z:Int) : Fin m).val = z % m := by sorry
theorem lift_red (w : List (Fin p)) : red p (integral w) = w := by sorry
def splitWord (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  (red 2 (integral w),red p (integral w))
theorem split_int (odd : p % 2 = 1) (w : List Int) : splitWord p (red (2*p) w) = (red 2 w,red p w) := by sorry
theorem cons_eq {a b : X} {u v : List X} (h : a=b) (g : u=v) : a::u = b::v := by sorry
theorem split_injective (odd : p % 2 = 1) (u v : List (Fin (2*p))) (h : splitWord p u = splitWord p v) : u=v := by sorry
theorem lifts (odd : p % 2 = 1) (a : List (Fin 2)) (b : List (Fin p)) (h : a.length=b.length) : ∃ w, red 2 w = a ∧ red p w = b := by sorry
theorem crt_perm (odd : p % 2 = 1) (n : Nat) : ((solutions (2*p) n).map (splitWord p)).Perm (cart (solutions 2 n) (solutions p n)) := by sorry
noncomputable def rr (w : List (Fin p)) := decide (reducible w)
noncomputable def oc (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  rr (splitWord p w).1 && rr (splitWord p w).2 && !rr w
theorem cuts_down (odd : p % 2 = 1) (w : List (Fin (2*p))) (h : rr w) : rr (splitWord p w).2 := by sorry
theorem count_cart (l : List X) (r : List Y) (f : Y → Bool) : ((cart l r).filter (fun z => f z.2)).length = l.length*(r.filter f).length := by sorry
theorem split_count (l : List X) (f : X → Bool) : (l.filter f).length + (l.filter (fun x => !f x)).length = l.length := by sorry
theorem projected (odd : p % 2 = 1) (n : Nat) (f : List (Fin p) → Bool) : ((solutions (2*p) n).filter (fun w => f (splitWord p w).2)).length = (solutions 2 n).length * ((solutions p n).filter f).length := by sorry
theorem reduced_partition (odd : p % 2 = 1) (l : List (List (Fin (2*p)))) (hl : ∀ w ∈ l, 5 ≤ w.length) : (l.filter rr).length + (l.filter (oc p)).length = (l.filter (fun w => rr (splitWord p w).2)).length := by sorry
theorem strata (odd : p % 2 = 1) (n : Nat) (hn : 5 ≤ n) :
    let W := solutions (2*p) n
    let b := (solutions 2 n).length
    let T := (solutions p n).length
    let R := ((solutions p n).filter rr).length
    let O := (W.filter (oc p)).length
    W.length = b*T ∧
    (W.filter (fun w => !rr w && !rr (splitWord p w).2)).length = b*(T-R) ∧
    (W.filter (fun w => !rr w && rr (splitWord p w).2)).length = O ∧
    (W.filter rr).length = b*R-O := by sorry
theorem four :
    let w : List Int := [4,2,4,2]
    solution (red 6 w) ∧ ¬reducible (red 2 w) ∧
    reducible (red 3 w) ∧ ¬reducible (red 6 w) ∧
    Sieve.obstruct (Profiles.tests w.length) (Profiles.profile 2 w)
      (Profiles.profile 3 w) = 1 := by sorry
end Strata
end
section
-- Binary
open Lean.Grind Cuts Strata
open scoped Classical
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
theorem next_paths (n : Nat) (P : B) : paths (n+1) P = paths n (mul J P) + paths n (mul K P) := by sorry
theorem initial (P : B) : paths 0 P = if P = I then 1 else 0 := by sorry
theorem transitions (n : Nat) : paths (n+1) I = paths n J + paths n K ∧ paths (n+1) J = paths n I + paths n Q ∧ paths (n+1) K = paths n L + paths n W ∧ paths (n+1) L = paths n K + paths n J ∧ paths (n+1) Q = paths n W + paths n L ∧ paths (n+1) W = paths n Q + paths n I := by sorry
theorem invariant (k : Nat) : paths (k+1) I = paths (k+1) L ∧ paths (k+1) J = paths (k+1) W ∧ paths (k+1) K = paths (k+1) Q ∧ paths (k+1) I + paths (k+1) J + paths (k+1) K = 2^k ∧ 6*paths (k+1) I = 2^(k+1)+2*(-1)^(k+1) := by sorry
theorem binary_count (n : Nat) (hn : 1 ≤ n) : 6*((solutions 2 n).length : Int) = 2^n+2*(-1)^n := by sorry
end Binary
end
section
-- Diagonals
open Strata Frieze Sieve
namespace Diagonals
def gaps : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => gaps n ++ (List.range (n-1)).map (fun i => (i,n))
def testList (n : Nat) :=
  gaps (n-1) ++ (List.range (n-3)).map (fun i => (i+1,n-1))
theorem gaps_mem (n i j : Nat) : (i,j) ∈ gaps n ↔ i+1<j ∧ j<n := by sorry
theorem gaps_nd (n : Nat) : (gaps n).Nodup := by sorry
theorem exact_tests (n i j : Nat) : (i,j) ∈ testList n ↔ diagonal n i j := by sorry
theorem no_repetition (n : Nat) : (testList n).Nodup := by sorry
theorem gaps_size (n : Nat) : 2*(gaps (n+1)).length = n*n-n := by sorry
theorem size (n : Nat) (h : 3≤n) : (testList n).length = n*(n-3)/2 := by sorry
theorem power_size {X : Type} (l : List X) : (subsets l).length = 2^l.length := by sorry
theorem subset_spec {X : Type} (l s : List X) : s ∈ subsets l ↔ s.Sublist l := by sorry
theorem subsets_nd {X : Type} (l : List X) (d : l.Nodup) : (subsets l).Nodup := by sorry
def checks (n : Nat) := (subsets (testList n)).erase []
theorem checks_size (n : Nat) (h : 3≤n) : (checks n).length = 2^(n*(n-3)/2)-1 := by sorry
theorem short_checks : (checks 5).length = 31 ∧ (checks 6).length = 511 ∧ (checks 7).length = 16383 := by sorry
end Diagonals
end
section
-- Totals
open Lean.Grind Cuts Sieve Farey
open scoped Classical
namespace Totals
variable {R : Type} [Field R]
def mat (v : Frame R) : Mat R := ⟨v.x.1,v.x.2,-v.u.1,-v.u.2⟩
theorem ok (v : Frame R) : oriented (mat v) := by sorry
theorem step_mat (v : Frame R) (x : R) : mat (stepV v x) = nextFrame (mat v) x := by sorry
def alphabet (l : List R) : Nat → List (List R)
  | 0 => [[]]
  | n+1 => l.flatMap (fun x => (alphabet l n).map (x :: ·))
omit [Field R] in
theorem expand (l : List R) (n : Nat) (f : List R → Int) : total (alphabet l (n+1)) f = total l (fun t => total (alphabet l n) (fun w => f (t::w))) := by sorry
noncomputable def paths (l : List R) (v : Frame R) (P : Mat R) (n : Nat) :=
  total (alphabet l n) (fun w => hit (decide (agrees (mul (M w) (mat v)) P)))
theorem paths_succ (l : List R) (v : Frame R) (P : Mat R) (n : Nat) : paths l v P (n+1) = total l (fun t => paths l (stepV v t) P n) := by sorry
theorem paths_zero (l : List R) (v : Frame R) (P : Mat R) : paths l v P 0 = hit (decide (agrees (mat v) P)) := by sorry
theorem last_step (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (v : Frame R) (P : Mat R) (hp : oriented P) : paths l v P 1 = hit (decide (same v.x (bot P))) := by sorry
theorem words_walks (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (v w : Frame R) (P : Mat R) (hp : oriented P) (hw : w.x = bot P) (k : Nat) : paths l v P (k+2) = Mixing.walks (nb l) edge w k v := by sorry
noncomputable def count (l : List R) (n : Nat) :=
  total (alphabet l n) (fun w => hit (decide (solution w)))
theorem anchored (l : List R) (n : Nat) (v : Frame R) : count l n = paths l v (mat v) n := by sorry
theorem odd_counts (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : (2:R) ≠ 0) :
    let p : Int := l.length
    count l 3 = 2 ∧ count l 4 = 3*p-2 ∧ count l 5 = 2*p^2+2 ∧
    count l 6 = 2*p^3+p^2-2 ∧ count l 7 = 2*p^4+2*p^2+2 := by sorry
end Totals
end
